#!/usr/bin/env python3
"""Independent standard-library checker for the codegree-four certificate table.

This program does not import or trust the CP-SAT finder.  It independently:

* constructs the literal WKE set on all 2^21 labelled seven-vertex graphs;
* verifies that every connected non-WKE seven-vertex graph has at least
  three vertices of degree at least four;
* enumerates all 64 four-core masks and all 512 side masks;
* applies the literal connected/non-WKE side condition;
* forms all degree-compatible side pairs and quotients them under common-core
  automorphisms, either exclusive swap, and hub swap;
* proves the JSON table has exactly one record for each canonical orbit;
* parses each explicit (S,X) and checks all three Puleo conditions by direct
  graph-edge incidence, under all 16 possible omitted A--B cross-edge sets.

Exact integers and bitsets only.  Passing verifies the finite local lemma and
the seven-link bridge, not the ambient minimal-counterexample theorem or T1.
"""

from collections import Counter
from itertools import combinations, permutations
import json
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
CERT_PATH = HERE.parent / "data" / "B_codegree4_certificates.json"


def require(condition, label):
    if not condition:
        raise AssertionError(label)
    print(f"PASS {label}")


# ---------------------------------------------------------------------------
# Literal WKE universe on seven labelled vertices

N7 = 7
V7 = tuple(range(N7))
E7 = tuple(combinations(V7, 2))
E7_INDEX = {e: i for i, e in enumerate(E7)}
ALL7 = 1 << len(E7)
INCIDENT7 = tuple(
    sum(1 << i for i, e in enumerate(E7) if v in e) for v in V7
)


def e7_bit(x, y):
    return 1 << E7_INDEX[tuple(sorted((x, y)))]


def seven_matchings():
    answer = []
    for size in range(4):
        for chosen in combinations(range(len(E7)), size):
            vertices = 0
            mask = 0
            valid = True
            for i in chosen:
                x, y = E7[i]
                endpoints = (1 << x) | (1 << y)
                if vertices & endpoints:
                    valid = False
                    break
                vertices |= endpoints
                mask |= 1 << i
            if valid:
                answer.append(mask)
    return tuple(answer)


MATCHINGS7 = seven_matchings()


def incident_with_vertex_set(qmask):
    answer = 0
    for v in V7:
        if qmask >> v & 1:
            answer |= INCIDENT7[v]
    return answer


Q_INCIDENT7 = tuple(incident_with_vertex_set(q) for q in range(1 << N7))


def enumerate_wke_flags():
    """Mark exactly H with a literal WKE witness (M,Q).

    For fixed matching M and |Q|<=|M|, the admitted graphs are precisely
    M union Y for Y subseteq Inc(Q)-M.  Enumerating these intervals is a
    logically complete enumeration of the definition, not a heuristic.
    """
    flags = bytearray(ALL7)
    witness_pairs = 0
    for matching in MATCHINGS7:
        msize = matching.bit_count()
        for q in range(1 << N7):
            if q.bit_count() > msize:
                continue
            witness_pairs += 1
            free = Q_INCIDENT7[q] & ~matching
            sub = free
            while True:
                flags[matching | sub] = 1
                if sub == 0:
                    break
                sub = (sub - 1) & free
    return flags, witness_pairs


def seven_degrees_neighbours(graph):
    degrees = [0] * N7
    neighbours = [0] * N7
    bits = graph
    while bits:
        low = bits & -bits
        i = low.bit_length() - 1
        x, y = E7[i]
        degrees[x] += 1
        degrees[y] += 1
        neighbours[x] |= 1 << y
        neighbours[y] |= 1 << x
        bits ^= low
    return degrees, neighbours


def seven_connected(neighbours):
    reached = 1
    frontier = 1
    while frontier:
        expanded = 0
        bits = frontier
        while bits:
            low = bits & -bits
            v = low.bit_length() - 1
            expanded |= neighbours[v]
            bits ^= low
        frontier = expanded & ~reached
        reached |= frontier
    return reached == (1 << N7) - 1


def check_global_link_bridge(wke):
    non_wke = 0
    connected_non_wke = 0
    connected_exactly_three_high = 0
    disconnected_below_three_high = 0
    min_high_degree_vertices = N7
    minimum_degree = N7
    for graph in range(ALL7):
        if wke[graph]:
            continue
        non_wke += 1
        degrees, neighbours = seven_degrees_neighbours(graph)
        high = sum(d >= 4 for d in degrees)
        if not seven_connected(neighbours):
            if high < 3:
                disconnected_below_three_high += 1
            continue
        connected_non_wke += 1
        if high == 3:
            connected_exactly_three_high += 1
        min_high_degree_vertices = min(min_high_degree_vertices, high)
        minimum_degree = min(minimum_degree, min(degrees))
        if high < 3:
            raise AssertionError(("fewer than three degree>=4 vertices", graph))
    return (
        non_wke,
        connected_non_wke,
        connected_exactly_three_high,
        disconnected_below_three_high,
        min_high_degree_vertices,
        minimum_degree,
    )


# ---------------------------------------------------------------------------
# Four-core and side model

C4 = tuple(range(4))
CORE_EDGES = tuple(combinations(C4, 2))
CORE_INDEX = {e: i for i, e in enumerate(CORE_EDGES)}
SIDE_EDGES = tuple((c, 4) for c in C4) + tuple((c, 5) for c in C4) + ((4, 5),)
S4 = tuple(permutations(C4))

CANONICAL_CORES = (0, 1, 3, 7, 11, 12, 13, 15, 30, 31, 63)

# NOTE ON THE THREE TABLES BELOW.  They are hard-coded expectations, not
# derived quantities.  The program derives the corresponding tables from
# scratch (see classify_local_universe) and asserts equality with these
# literals, so a mismatch is a hard failure; but the literals themselves
# were transcribed from an earlier run of the same derivation.  They are
# therefore a consistency check against silent drift, not a blind
# re-derivation.  What is derived without any hard-coded per-core input is
# the total orbit count (the assertion O_total_1144_canonical_orbits takes
# the union of the derived per-core orbit sets) and the exact certificate
# coverage (C_exact_canonical_orbit_coverage compares the JSON keys against
# the derived orbit set).  See evidence/REPRODUCTION.md.
EXPECTED_LINK_ROWS = {
    0: (0, 0, None),
    1: (0, 0, None),
    3: (45, 18, 6),
    7: (73, 15, 5),
    11: (60, 12, 6),
    12: (21, 4, 6),
    13: (76, 25, 5),
    15: (102, 32, 5),
    30: (128, 21, 4),
    31: (142, 35, 4),
    63: (160, 17, 4),
}
EXPECTED_RAW_PAIR_ORBITS = {
    0: 0, 1: 0, 3: 192, 7: 187, 11: 124, 12: 17,
    13: 430, 15: 738, 30: 410, 31: 891, 63: 297,
}
EXPECTED_COMPATIBLE_PAIR_ORBITS = {
    0: 0, 1: 0, 3: 150, 7: 113, 11: 25, 12: 17,
    13: 273, 15: 179, 30: 227, 31: 139, 63: 21,
}


def core_edges(mask):
    return frozenset(e for i, e in enumerate(CORE_EDGES) if mask >> i & 1)


def permute_core(mask, perm):
    answer = 0
    for x, y in core_edges(mask):
        e = tuple(sorted((perm[x], perm[y])))
        answer |= 1 << CORE_INDEX[e]
    return answer


def canonical_core(mask):
    return min(permute_core(mask, p) for p in S4)


def core_automorphisms(core):
    return tuple(p for p in S4 if permute_core(core, p) == core)


def side_edges(mask):
    return frozenset(e for i, e in enumerate(SIDE_EDGES) if mask >> i & 1)


def transform_side(mask, core_perm, swap_exclusives):
    answer = 0
    for i, (x, y) in enumerate(SIDE_EDGES):
        if not (mask >> i & 1):
            continue
        if x < 4:
            core_vertex = core_perm[x]
            exclusive = y
            if swap_exclusives:
                exclusive = 9 - exclusive  # 4<->5
            e = (core_vertex, exclusive)
        else:
            e = (4, 5)
        answer |= 1 << SIDE_EDGES.index(e)
    return answer


def link_mask(core, side):
    # Seven-link labels: common 0..3, opposite hub 4, exclusives 5,6.
    answer = 0
    for x, y in core_edges(core):
        answer |= e7_bit(x, y)
    for c in C4:
        answer |= e7_bit(c, 4)
    for i, (x, y) in enumerate(SIDE_EDGES):
        if not (side >> i & 1):
            continue
        if x < 4:
            # local side exclusives 4,5 become link vertices 5,6
            answer |= e7_bit(x, y + 1)
        else:
            answer |= e7_bit(5, 6)
    return answer


def allowed_sides(core, wke):
    answer = []
    for side in range(1 << len(SIDE_EDGES)):
        graph = link_mask(core, side)
        degrees, neighbours = seven_degrees_neighbours(graph)
        if seven_connected(neighbours) and not wke[graph]:
            answer.append(side)
    return tuple(answer)


def canonical_side(core, side):
    return min(
        transform_side(side, perm, swap)
        for perm in core_automorphisms(core)
        for swap in (False, True)
    )


def canonical_pair(core, left, right):
    candidates = []
    for perm in core_automorphisms(core):
        for swap_left in (False, True):
            transformed_left = transform_side(left, perm, swap_left)
            for swap_right in (False, True):
                transformed_right = transform_side(right, perm, swap_right)
                candidates.append((core, transformed_left, transformed_right))
                candidates.append((core, transformed_right, transformed_left))
    return min(candidates)


def core_degree(core, c):
    return sum(c in e for e in core_edges(core))


def side_attachment_degree(side, c):
    return sum((side >> (4 * exclusive + c)) & 1 for exclusive in range(2))


def degree_compatible(core, left, right):
    return all(
        core_degree(core, c)
        + side_attachment_degree(left, c)
        + side_attachment_degree(right, c)
        <= 5
        for c in C4
    )


def classify_local_universe(wke):
    sides_by_core = {}
    derived_rows = {}
    raw_pair_reps = {}
    compatible_pair_reps = {}

    for core in CANONICAL_CORES:
        sides = allowed_sides(core, wke)
        sides_by_core[core] = sides
        side_orbits = {canonical_side(core, side) for side in sides}
        minimum_bits = min((side.bit_count() for side in sides), default=None)
        derived_rows[core] = (len(sides), len(side_orbits), minimum_bits)

        raw = set()
        compatible = set()
        for left in sides:
            for right in sides:
                representative = canonical_pair(core, left, right)
                raw.add(representative)
                if degree_compatible(core, left, right):
                    compatible.add(representative)
        raw_pair_reps[core] = raw
        compatible_pair_reps[core] = compatible

    return (
        sides_by_core,
        derived_rows,
        raw_pair_reps,
        compatible_pair_reps,
    )


def check_all_labelled_core_side_masks(wke, canonical_sides):
    """Explicitly scan all 64*512 core/side masks and transport to the table rows."""
    total_allowed = 0
    for core in range(64):
        sides = set(allowed_sides(core, wke))
        total_allowed += len(sides)
        representative = canonical_core(core)
        transporting = next(p for p in S4 if permute_core(core, p) == representative)
        transported = {transform_side(side, transporting, False) for side in sides}
        if transported != set(canonical_sides[representative]):
            raise AssertionError(("labelled side transport mismatch", core, representative))
    return total_allowed


# ---------------------------------------------------------------------------
# Certificate parsing and direct incidence checking

U, V = 0, 1
COMMON = (2, 3, 4, 5)
LEFT = (6, 7)
RIGHT = (8, 9)
VERTICES10 = tuple(range(10))
CORE_TO_GLOBAL = {c: c + 2 for c in C4}
CROSS_EDGES = tuple((a, b) for a in LEFT for b in RIGHT)


def normalize_edge(raw):
    if not isinstance(raw, list) or len(raw) != 2:
        raise ValueError("edge is not a two-element list")
    x, y = raw
    if type(x) is not int or type(y) is not int or not (0 <= x < y < 10):
        raise ValueError("edge endpoints must be strictly sorted integers in [0,10)")
    return (x, y)


def normalize_triangle(raw):
    if not isinstance(raw, list) or len(raw) != 3:
        raise ValueError("triangle is not a three-element list")
    if any(type(x) is not int for x in raw) or not (0 <= raw[0] < raw[1] < raw[2] < 10):
        raise ValueError("triangle vertices must be strictly sorted integers in [0,10)")
    return tuple(raw)


def triangle_edges(triangle):
    return frozenset(combinations(triangle, 2))


def guaranteed_graph(core, left, right, cross_mask=0):
    edges = {(U, V)}
    edges.update((U, c) for c in COMMON)
    edges.update((V, c) for c in COMMON)
    edges.update((U, a) for a in LEFT)
    edges.update((V, b) for b in RIGHT)
    for x, y in core_edges(core):
        edges.add((CORE_TO_GLOBAL[x], CORE_TO_GLOBAL[y]))
    for i, (c, exclusive) in enumerate(SIDE_EDGES):
        if left >> i & 1:
            if c < 4:
                edges.add(tuple(sorted((CORE_TO_GLOBAL[c], LEFT[exclusive - 4]))))
            else:
                edges.add(tuple(sorted(LEFT)))
        if right >> i & 1:
            if c < 4:
                edges.add(tuple(sorted((CORE_TO_GLOBAL[c], RIGHT[exclusive - 4]))))
            else:
                edges.add(tuple(sorted(RIGHT)))
    for i, edge in enumerate(CROSS_EDGES):
        if cross_mask >> i & 1:
            edges.add(edge)
    return frozenset(edges)


def graph_triangles(edges):
    return tuple(
        triple for triple in combinations(VERTICES10, 3)
        if triangle_edges(triple) <= edges
    )


def parse_record(record):
    if not isinstance(record, dict) or set(record) != {
        "core_mask", "left_side_mask", "right_side_mask", "packing", "cover"
    }:
        raise ValueError("record has wrong fields")
    core = record["core_mask"]
    left = record["left_side_mask"]
    right = record["right_side_mask"]
    if any(type(x) is not int for x in (core, left, right)):
        raise ValueError("masks must be integers")
    if not (0 <= core < 64 and 0 <= left < 512 and 0 <= right < 512):
        raise ValueError("mask out of range")
    packing = tuple(normalize_triangle(t) for t in record["packing"])
    cover = frozenset(normalize_edge(e) for e in record["cover"])
    if len(set(packing)) != len(packing):
        raise ValueError("duplicate packing triangle")
    if len(cover) != len(record["cover"]):
        raise ValueError("duplicate cover edge")
    return core, left, right, packing, cover


def literal_reduction(core, left, right, packing, cover, cross_mask):
    edges = guaranteed_graph(core, left, right, cross_mask)
    if not cover <= edges:
        return False
    used = set()
    for triangle in packing:
        te = triangle_edges(triangle)
        if not te <= edges or used & te:
            return False
        used.update(te)
    if len(cover) > 2 * len(packing):
        return False
    for triangle in graph_triangles(edges):
        if (U in triangle or V in triangle) and not (triangle_edges(triangle) & cover):
            return False
    for triangle in packing:
        for edge in triangle_edges(triangle):
            if U not in edge and V not in edge and edge not in cover:
                return False
    return True


def load_certificate():
    with CERT_PATH.open("r", encoding="utf-8") as handle:
        document = json.load(handle)
    expected_top = {
        "format", "vertex_labels", "core_bit_order", "side_bit_order",
        "expected_link_rows", "expected_compatible_pair_orbits", "records",
    }
    if not isinstance(document, dict) or set(document) != expected_top:
        raise ValueError("certificate document has wrong fields")
    if document["format"] != "tuza-codegree4-puleo-witnesses-v1":
        raise ValueError("wrong format tag")
    expected_labels = {
        "u": 0, "v": 1, "common": [2, 3, 4, 5],
        "left_exclusive": [6, 7], "right_exclusive": [8, 9],
    }
    if document["vertex_labels"] != expected_labels:
        raise ValueError("wrong vertex labels")
    if document["core_bit_order"] != [list(e) for e in CORE_EDGES]:
        raise ValueError("wrong core bit order")
    if document["side_bit_order"] != [list(e) for e in SIDE_EDGES]:
        raise ValueError("wrong side bit order")
    return document


def main():
    require(len(E7) == 21 and ALL7 == 2**21, "G_bridge_universe_2^21")
    require(len(MATCHINGS7) == 232, "G_all_232_K7_matchings")
    wke, witness_pairs = enumerate_wke_flags()
    require(witness_pairs == 9934, "G_all_9934_literal_matching_Q_pairs")
    (
        non_wke_count,
        bridge_count,
        bridge_exactly_three,
        disconnected_below_three,
        bridge_min_high,
        bridge_min_degree,
    ) = check_global_link_bridge(wke)
    require(non_wke_count == 167871, "G_non_WKE_count_167871")
    require(bridge_count == 166793, "G_connected_non_WKE_count_166793")
    require(bridge_min_high == 3, "G_every_connected_non_WKE_has_three_degree_ge_4")
    require(bridge_exactly_three == 4620, "G_exactly_4620_attain_three_high_degree_vertices")
    require(
        disconnected_below_three == 315,
        "G_exactly_315_disconnected_counterexamples_without_connectivity",
    )
    print(
        f"COUNT connected_non_WKE={bridge_count} "
        f"minimum_high_degree_vertices={bridge_min_high} minimum_degree={bridge_min_degree}"
    )

    require(
        {canonical_core(mask) for mask in range(64)} == set(CANONICAL_CORES),
        "L_all_64_cores_in_11_isomorphism_classes",
    )
    (
        sides_by_core,
        derived_rows,
        raw_pair_reps,
        compatible_pair_reps,
    ) = classify_local_universe(wke)
    require(derived_rows == EXPECTED_LINK_ROWS, "L_exact_connected_non_WKE_side_rows")
    total_labelled_sides = check_all_labelled_core_side_masks(wke, sides_by_core)
    require(total_labelled_sides == 4667, "L_all_32768_masks_exactly_4667_allowed_sides")
    print(f"COUNT labelled_connected_non_WKE_sides={total_labelled_sides}")
    require(
        {core: len(reps) for core, reps in raw_pair_reps.items()} == EXPECTED_RAW_PAIR_ORBITS,
        "O_exact_3286_raw_pair_orbits",
    )
    require(
        {core: len(reps) for core, reps in compatible_pair_reps.items()}
        == EXPECTED_COMPATIBLE_PAIR_ORBITS,
        "O_exact_1144_degree_compatible_pair_orbits",
    )
    all_compatible = set().union(*compatible_pair_reps.values())
    require(len(all_compatible) == 1144, "O_total_1144_canonical_orbits")

    document = load_certificate()
    derived_header_rows = {
        str(core): [row[0], row[1], row[2]] for core, row in EXPECTED_LINK_ROWS.items()
    }
    derived_header_pairs = {
        str(core): count for core, count in EXPECTED_COMPATIBLE_PAIR_ORBITS.items()
    }
    require(document["expected_link_rows"] == derived_header_rows, "C_header_link_rows_match_derivation")
    require(
        document["expected_compatible_pair_orbits"] == derived_header_pairs,
        "C_header_pair_rows_match_derivation",
    )

    records = document["records"]
    if not isinstance(records, list):
        raise ValueError("records is not a list")
    parsed = [parse_record(record) for record in records]
    keys = [(core, left, right) for core, left, right, _, _ in parsed]
    require(len(keys) == len(set(keys)), "C_no_duplicate_certificate_keys")
    require(set(keys) == all_compatible, "C_exact_canonical_orbit_coverage")

    packing_histogram = Counter(len(packing) for _, _, _, packing, _ in parsed)
    tight_count = sum(len(cover) == 2 * len(packing) for _, _, _, packing, cover in parsed)
    hub_avoiding_count = sum(
        any(U not in triangle and V not in triangle for triangle in packing)
        for _, _, _, packing, _ in parsed
    )
    core_only_count = sum(
        any(set(triangle) <= set(COMMON) for triangle in packing)
        for _, _, _, packing, _ in parsed
    )
    triangle_core_orbit_count = sum(
        any(
            set(combinations(triangle, 2)) <= core_edges(core)
            for triangle in combinations(C4, 3)
        )
        for core, _, _, _, _ in parsed
    )
    require(
        packing_histogram == Counter({4: 35, 5: 803, 6: 276, 7: 27, 8: 3}),
        "C_exact_packing_size_histogram",
    )
    require(tight_count == 1144, "C_all_1144_stored_certificates_tight")
    require(hub_avoiding_count == 217, "C_exact_217_hub_avoiding_packings")
    require(core_only_count == 22, "C_exact_22_core_only_packings")
    require(
        triangle_core_orbit_count == 364,
        "C_exact_364_triangle_containing_core_orbits",
    )

    # The manuscript displays a second valid witness for orbit (63,271,271),
    # not the finder-selected record stored in the JSON.  Guard both the
    # distinction and the literal validity of the displayed witness.
    displayed_packing = (
        (0, 1, 2), (0, 3, 5), (0, 4, 6),
        (1, 4, 5), (1, 8, 9), (2, 3, 4),
    )
    displayed_cover = frozenset({
        (0, 1), (0, 5), (0, 6), (1, 5), (1, 8),
        (2, 3), (2, 4), (3, 4), (3, 5), (4, 5), (4, 6), (8, 9),
    })
    stored = next(item for item in parsed if item[:3] == (63, 271, 271))
    require(
        len(stored[3]) == 7 and len(stored[4]) == 14
        and (stored[3], stored[4]) != (displayed_packing, displayed_cover),
        "C_displayed_witness_distinct_from_stored_63_271_271",
    )
    require(
        all(
            literal_reduction(
                63, 271, 271, displayed_packing, displayed_cover, cross_mask
            )
            for cross_mask in range(16)
        ),
        "C_displayed_witness_valid_all_16_cross_extensions",
    )

    cross_extensions_checked = 0
    for core, left, right, packing, cover in parsed:
        if canonical_pair(core, left, right) != (core, left, right):
            raise AssertionError(("noncanonical table key", core, left, right))
        if left not in sides_by_core[core] or right not in sides_by_core[core]:
            raise AssertionError(("table key has inadmissible side", core, left, right))
        if not degree_compatible(core, left, right):
            raise AssertionError(("table key violates degree budget", core, left, right))
        for cross_mask in range(16):
            if not literal_reduction(core, left, right, packing, cover, cross_mask):
                raise AssertionError(("invalid Puleo witness", core, left, right, cross_mask))
            cross_extensions_checked += 1
    require(cross_extensions_checked == 1144 * 16, "R_all_18304_cross_edge_extensions_checked")
    print(f"COUNT certificate_orbits={len(parsed)} cross_extensions={cross_extensions_checked}")
    print("ALL CODEGREE-FOUR CHECKS PASSED")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (AssertionError, OSError, ValueError, json.JSONDecodeError) as error:
        print(f"FAIL {error}")
        sys.exit(1)
