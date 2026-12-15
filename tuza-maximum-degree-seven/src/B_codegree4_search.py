#!/usr/bin/env python3
"""Exact critic for the codegree-four two-hub lane.

The script uses literal finite definitions.  It first classifies, up to the
automorphisms of a four-vertex common-neighbour core and exchange of the two
exclusive vertices, all connected non-WKE seven-vertex links of the form

    r complete to C, r anticomplete to A, |C|=4, |A|=2.

It can also ask CP-SAT for a Puleo witness on a pair of such links.  CP-SAT is
used only for reconnaissance; any promoted witness is checked again directly.
"""

from __future__ import annotations

from collections import Counter, defaultdict
from itertools import combinations, permutations
import argparse
import json
from pathlib import Path


C = tuple(range(4))
A = (4, 5)
R = 6
PAIRS7 = tuple(combinations(range(7), 2))


def edge(a: int, b: int) -> tuple[int, int]:
    return (a, b) if a < b else (b, a)


def is_connected(edges: frozenset[tuple[int, int]]) -> bool:
    seen = {0}
    todo = [0]
    while todo:
        x = todo.pop()
        for a, b in edges:
            if a == x and b not in seen:
                seen.add(b)
                todo.append(b)
            elif b == x and a not in seen:
                seen.add(a)
                todo.append(a)
    return len(seen) == 7


def is_matching(chosen: tuple[tuple[int, int], ...]) -> bool:
    vertices: set[int] = set()
    for a, b in chosen:
        if a in vertices or b in vertices:
            return False
        vertices.update((a, b))
    return True


MATCHINGS7 = tuple(
    frozenset(chosen)
    for size in range(4)
    for chosen in combinations(PAIRS7, size)
    if is_matching(chosen)
)
Q_BY_SIZE = {
    size: tuple(frozenset(q) for r in range(size + 1) for q in combinations(range(7), r))
    for size in range(4)
}


def is_wke(edges: frozenset[tuple[int, int]]) -> bool:
    """Literal WKE: M matching, |Q|<=|M|, Q covers E(H)-M."""
    for matching in MATCHINGS7:
        if not matching <= edges:
            continue
        for qset in Q_BY_SIZE[len(matching)]:
            if all(e in matching or not qset.isdisjoint(e) for e in edges):
                return True
    return False


CORE_PAIRS = tuple(combinations(C, 2))
SIDE_PAIRS = tuple(edge(a, c) for a in A for c in C) + ((4, 5),)


def core_edges(mask: int) -> frozenset[tuple[int, int]]:
    return frozenset(CORE_PAIRS[i] for i in range(6) if mask >> i & 1)


def side_edges(mask: int) -> frozenset[tuple[int, int]]:
    return frozenset(SIDE_PAIRS[i] for i in range(9) if mask >> i & 1)


def link_edges(core_mask: int, side_mask: int) -> frozenset[tuple[int, int]]:
    return (
        core_edges(core_mask)
        | side_edges(side_mask)
        | frozenset((c, R) for c in C)
    )


def permute_mask(mask: int, pairs: tuple[tuple[int, int], ...], mapping: dict[int, int]) -> int:
    image = {edge(mapping[a], mapping[b]) for i, (a, b) in enumerate(pairs) if mask >> i & 1}
    index = {e: i for i, e in enumerate(pairs)}
    return sum(1 << index[e] for e in image)


def canonical_core(mask: int) -> int:
    return min(
        permute_mask(mask, CORE_PAIRS, dict(zip(C, p)))
        for p in permutations(C)
    )


CORE_REPS = tuple(sorted({canonical_core(mask) for mask in range(64)}))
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
EXPECTED_COMPATIBLE_PAIR_ORBITS = {
    0: 0, 1: 0, 3: 150, 7: 113, 11: 25, 12: 17,
    13: 273, 15: 179, 30: 227, 31: 139, 63: 21,
}


def core_automorphisms(core_mask: int) -> tuple[dict[int, int], ...]:
    answer = []
    for p in permutations(C):
        mapping = dict(zip(C, p))
        if permute_mask(core_mask, CORE_PAIRS, mapping) == core_mask:
            answer.append(mapping)
    return tuple(answer)


def transform_side(side_mask: int, core_mapping: dict[int, int], swap: bool) -> int:
    mapping = {**core_mapping, 4: 5 if swap else 4, 5: 4 if swap else 5}
    return permute_mask(side_mask, SIDE_PAIRS, mapping)


def canonical_side(core_mask: int, side_mask: int) -> int:
    return min(
        transform_side(side_mask, automorphism, swap)
        for automorphism in core_automorphisms(core_mask)
        for swap in (False, True)
    )


def core_degree_sequence(mask: int) -> tuple[int, ...]:
    edges = core_edges(mask)
    return tuple(sorted((sum(v in e for e in edges) for v in C), reverse=True))


def classify_links():
    rows = {}
    for core in CORE_REPS:
        valid = []
        for side in range(512):
            graph = link_edges(core, side)
            if is_connected(graph) and not is_wke(graph):
                valid.append(side)
        reps = sorted({canonical_side(core, side) for side in valid})
        orbit_sizes = Counter(canonical_side(core, side) for side in valid)
        minimum = min((side.bit_count() for side in valid), default=None)
        assert (len(valid), len(reps), minimum) == EXPECTED_LINK_ROWS[core]
        rows[core] = (tuple(valid), tuple(reps), orbit_sizes)
        print(
            "CORE",
            f"mask={core:02d}",
            f"edges={len(core_edges(core))}",
            f"degrees={core_degree_sequence(core)}",
            f"labelled_nonWKE={len(valid)}",
            f"orbits={len(reps)}",
            f"min_side_edges={minimum if minimum is not None else '-'}",
        )
    print("TOTAL labelled_nonWKE", sum(len(row[0]) for row in rows.values()))
    print("TOTAL orbit_nonWKE", sum(len(row[1]) for row in rows.values()))
    return rows


def canonical_pair(core_mask: int, left: int, right: int) -> tuple[int, int]:
    images = []
    for automorphism in core_automorphisms(core_mask):
        for swap_left in (False, True):
            for swap_right in (False, True):
                a = transform_side(left, automorphism, swap_left)
                b = transform_side(right, automorphism, swap_right)
                images.extend(((a, b), (b, a)))
    return min(images)


def degree_compatible_pair(core_mask: int, left: int, right: int) -> bool:
    """Necessary and sufficient local degree budget at every common vertex."""
    k_edges = core_edges(core_mask)
    left_edges = side_edges(left)
    right_edges = side_edges(right)
    for c in C:
        core_degree = sum(c in e for e in k_edges)
        left_degree = sum(c in e and (4 in e or 5 in e) for e in left_edges)
        right_degree = sum(c in e and (4 in e or 5 in e) for e in right_edges)
        # Two further neighbours are the hubs u and v.  G is 7-regular.
        if core_degree + left_degree + right_degree > 5:
            return False
    return True


def global_graph(core_mask: int, left: int, right: int) -> frozenset[tuple[int, int]]:
    """Guaranteed two-hub graph, deliberately omitting all A--B edges."""
    u, v = 0, 1
    common = (2, 3, 4, 5)
    left_exclusive = (6, 7)
    right_exclusive = (8, 9)
    answer = {edge(u, v)}
    answer.update(edge(u, c) for c in common)
    answer.update(edge(v, c) for c in common)
    answer.update(edge(u, a) for a in left_exclusive)
    answer.update(edge(v, b) for b in right_exclusive)
    answer.update(edge(a + 2, b + 2) for a, b in core_edges(core_mask))

    def transport_side(mask: int, exclusive: tuple[int, int]):
        mapping = {0: 2, 1: 3, 2: 4, 3: 5, 4: exclusive[0], 5: exclusive[1]}
        return {edge(mapping[a], mapping[b]) for a, b in side_edges(mask)}

    answer.update(transport_side(left, left_exclusive))
    answer.update(transport_side(right, right_exclusive))
    return frozenset(answer)


def triangles_of(edges: frozenset[tuple[int, int]]) -> tuple[tuple[int, int, int], ...]:
    return tuple(
        triple
        for triple in combinations(range(10), 3)
        if all(edge(a, b) in edges for a, b in combinations(triple, 2))
    )


def triangle_edge_set(triangle: tuple[int, int, int]) -> frozenset[tuple[int, int]]:
    return frozenset(edge(a, b) for a, b in combinations(triangle, 2))


def direct_witness_check(
    graph: frozenset[tuple[int, int]],
    packing: tuple[tuple[int, int, int], ...],
    xset: frozenset[tuple[int, int]],
) -> bool:
    hubs = frozenset((0, 1))
    used = set()
    for triangle in packing:
        triangle_edges = triangle_edge_set(triangle)
        if not triangle_edges <= graph or used.intersection(triangle_edges):
            return False
        used.update(triangle_edges)
    if len(xset) > 2 * len(packing) or not xset <= graph:
        return False
    for triangle in triangles_of(graph):
        triangle_edges = triangle_edge_set(triangle)
        if hubs.intersection(triangle) and not triangle_edges.intersection(xset):
            return False
    return all(
        e in xset
        for triangle in packing
        for e in triangle_edge_set(triangle)
        if hubs.isdisjoint(e)
    )


def solve_reduction(
    core_mask: int,
    left: int,
    right: int,
    force_exclusive_spokes: bool = False,
    require_common_triangle: bool = False,
):
    """Return an exact integer CP witness, or None if the local model is UNSAT."""
    from ortools.sat.python import cp_model

    graph = global_graph(core_mask, left, right)
    triangles = triangles_of(graph)
    hub_triangles = tuple(t for t in triangles if 0 in t or 1 in t)
    model = cp_model.CpModel()
    s = tuple(model.new_bool_var(f"s_{i}") for i in range(len(triangles)))
    x = {e: model.new_bool_var(f"x_{a}_{b}") for e in graph for a, b in (tuple(e),)}

    for e in graph:
        model.add(sum(s[i] for i, t in enumerate(triangles) if e in triangle_edge_set(t)) <= 1)
    for t in hub_triangles:
        model.add(sum(x[e] for e in triangle_edge_set(t)) >= 1)
    for i, t in enumerate(triangles):
        for e in triangle_edge_set(t):
            if 0 not in e and 1 not in e:
                model.add(x[e] >= s[i])
    if force_exclusive_spokes:
        for e in (edge(0, 6), edge(0, 7), edge(1, 8), edge(1, 9)):
            model.add(x[e] == 1)
    if require_common_triangle:
        common_triangle_indices = [
            i for i, t in enumerate(triangles) if set(t) <= {2, 3, 4, 5}
        ]
        if not common_triangle_indices:
            return None
        model.add(sum(s[i] for i in common_triangle_indices) >= 1)
    model.add(sum(x.values()) <= 2 * sum(s))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.random_seed = 0
    solver.parameters.cp_model_presolve = True
    status = solver.solve(model)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None
    packing = tuple(t for i, t in enumerate(triangles) if solver.value(s[i]))
    xset = frozenset(e for e in graph if solver.value(x[e]))
    assert direct_witness_check(graph, packing, xset)
    return packing, xset


def classify_pairs(rows, limit: int | None = None, minimal_only: bool = False):
    total_orbits = 0
    total_feasible = 0
    obstructions = []
    witnesses = {}
    records = []
    for core in CORE_REPS:
        valid = rows[core][0]
        if minimal_only:
            valid_set = set(valid)
            valid = tuple(
                side for side in valid
                if not any(other != side and other & side == other for other in valid_set)
            )
        raw_pair_reps = {canonical_pair(core, a, b) for a in valid for b in valid}
        pair_reps = sorted(
            pair for pair in raw_pair_reps
            if degree_compatible_pair(core, pair[0], pair[1])
        )
        print(
            "PAIR_CORE", core,
            "raw_orbits", len(raw_pair_reps),
            "degree_compatible_orbits", len(pair_reps),
            flush=True,
        )
        if not minimal_only:
            assert len(pair_reps) == EXPECTED_COMPATIBLE_PAIR_ORBITS[core]
        total_orbits += len(pair_reps)
        for number, (left, right) in enumerate(pair_reps):
            if limit is not None and total_feasible + len(obstructions) >= limit:
                break
            witness = solve_reduction(core, left, right, force_exclusive_spokes=minimal_only)
            if witness is None:
                obstructions.append((core, left, right))
                print("OBSTRUCTION", core, left, right, flush=True)
            else:
                total_feasible += 1
                witnesses.setdefault(core, (left, right, witness))
                packing, xset = witness
                records.append(
                    {
                        "core_mask": core,
                        "left_side_mask": left,
                        "right_side_mask": right,
                        "packing": [list(t) for t in packing],
                        "cover": [list(e) for e in sorted(xset)],
                    }
                )
        if limit is not None and total_feasible + len(obstructions) >= limit:
            break
    print("PAIR_TOTAL_ORBITS", total_orbits)
    print("PAIR_FEASIBLE_CHECKED", total_feasible)
    print("PAIR_OBSTRUCTIONS", len(obstructions))
    print("PAIR_OBSTRUCTION_LIST", obstructions)
    if not minimal_only:
        assert total_orbits == 1144
        assert total_feasible == 1144
        assert not obstructions
    return obstructions, witnesses, records


def write_certificate(path: str, records) -> None:
    """Write deterministic concrete witnesses; no solver claims enter the file."""
    assert len(records) == 1144
    keys = [
        (r["core_mask"], r["left_side_mask"], r["right_side_mask"])
        for r in records
    ]
    assert keys == sorted(keys) and len(keys) == len(set(keys))
    payload = {
        "format": "tuza-codegree4-puleo-witnesses-v1",
        "vertex_labels": {
            "u": 0,
            "v": 1,
            "common": [2, 3, 4, 5],
            "left_exclusive": [6, 7],
            "right_exclusive": [8, 9],
        },
        "core_bit_order": [list(e) for e in CORE_PAIRS],
        "side_bit_order": [list(e) for e in SIDE_PAIRS],
        "expected_link_rows": {
            str(k): list(v) for k, v in EXPECTED_LINK_ROWS.items()
        },
        "expected_compatible_pair_orbits": {
            str(k): v for k, v in EXPECTED_COMPATIBLE_PAIR_ORBITS.items()
        },
        "records": records,
    }
    target = Path(path)
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    print("CERTIFICATE_WRITTEN", target)
    print("CERTIFICATE_RECORDS", len(records))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--pairs", action="store_true")
    parser.add_argument("--minimal-pairs", action="store_true")
    parser.add_argument("--write-certificate")
    parser.add_argument("--limit", type=int)
    args = parser.parse_args()
    classified = classify_links()
    if args.write_certificate:
        _, _, records = classify_pairs(classified, args.limit)
        write_certificate(args.write_certificate, records)
    elif args.pairs:
        classify_pairs(classified, args.limit)
    if args.minimal_pairs:
        classify_pairs(classified, args.limit, minimal_only=True)
