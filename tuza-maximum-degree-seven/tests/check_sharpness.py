#!/usr/bin/env python3
"""Exact reference values of nu and tau for the graphs named in the paper.

This script is a reference check, not part of the proof.  It recomputes, with
exact integer arithmetic and complete search, the values quoted in the paper:

  * the sharpness examples: K_4 = (1,2), K_5 = (2,4), K_4 + K_5 = (3,6), a
    three-block K_4-block graph = (3,6) with maximum degree 6, and pendant-edge
    variants with maximum degree exactly 7;
  * the trivial anchors: a triangle-free graph = (0,0) and K_3 = (1,1);
  * two dense reference anchors: K_7 = (7,9) and K_8 = (8,12).
    K_8 is 7-regular, so the main theorem applies to it and is not tight there.

nu(G) is the maximum number of pairwise EDGE-disjoint triangles (shared
vertices are allowed).  tau(G) is the minimum number of EDGES whose deletion
destroys every triangle.  Both are computed by complete search:

  * nu by depth-first search over triangles with an edge-budget bound;
  * tau by iterative deepening on the standard 3-way branching rule (pick any
    triangle not yet hit and branch on its three edges), which is exhaustive:
    every hitting set must contain one of those three edges.

Standard library only; no floating point anywhere.
"""

from itertools import combinations
import sys


def make_graph(edges):
    return frozenset(tuple(sorted(e)) for e in edges)


def complete(vertices):
    return make_graph(combinations(sorted(vertices), 2))


def disjoint_union(graphs):
    edges = set()
    shift = 0
    for graph in graphs:
        vertices = {x for e in graph for x in e}
        for a, b in graph:
            edges.add(tuple(sorted((a + shift, b + shift))))
        shift += max(vertices) + 1
    return make_graph(edges)


def degrees(graph):
    counts = {}
    for a, b in graph:
        counts[a] = counts.get(a, 0) + 1
        counts[b] = counts.get(b, 0) + 1
    return counts


def triangles(graph):
    vertices = sorted({x for e in graph for x in e})
    answer = []
    for t in combinations(vertices, 3):
        if all(tuple(sorted(e)) in graph for e in combinations(t, 2)):
            answer.append(t)
    return tuple(answer)


def triangle_edges(t):
    return frozenset(tuple(sorted(e)) for e in combinations(t, 2))


def packing_number(graph):
    """Maximum number of pairwise edge-disjoint triangles (complete search)."""
    tris = triangles(graph)
    sets = [triangle_edges(t) for t in tris]
    best = 0

    def search(index, used, size):
        nonlocal best
        if size + (len(sets) - index) <= best:
            return
        if index == len(sets):
            best = max(best, size)
            return
        if not (used & sets[index]):
            search(index + 1, used | sets[index], size + 1)
        search(index + 1, used, size)

    search(0, frozenset(), 0)
    return best


def has_cover_of_size(tris, budget):
    """True iff some set of at most `budget` edges meets every triangle."""
    sets = [triangle_edges(t) for t in tris]

    def search(deleted, budget_left):
        remaining = [s for s in sets if not (s & deleted)]
        if not remaining:
            return True
        if budget_left == 0:
            return False
        for edge in sorted(remaining[0]):
            if search(deleted | {edge}, budget_left - 1):
                return True
        return False

    return search(frozenset(), budget)


def cover_number(graph):
    """Minimum number of edges meeting every triangle (exhaustive)."""
    tris = triangles(graph)
    budget = 0
    while True:
        if has_cover_of_size(tris, budget):
            return budget
        budget += 1


def k4_block_chain(blocks):
    """A graph whose blocks are `blocks` copies of K_4, glued in a path.

    Every vertex lies in at most two blocks, so the maximum degree is 6.
    """
    edges = set()
    hub = 0
    fresh = 1
    for _ in range(blocks):
        members = [hub, fresh, fresh + 1, fresh + 2]
        edges.update(tuple(sorted(e)) for e in combinations(members, 2))
        hub = fresh + 2
        fresh += 3
    return make_graph(edges)


def add_pendant_edges(graph, vertex, count):
    """Attach `count` leaves at `vertex`."""
    edges = set(graph)
    vertices = {x for edge in graph for x in edge}
    fresh = max(vertices) + 1
    edges.update((vertex, fresh + i) for i in range(count))
    return make_graph(edges)


CASES = (
    ("C_5 (triangle-free)", make_graph([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]), 0, 0),
    ("K_3", complete(range(3)), 1, 1),
    ("K_4", complete(range(4)), 1, 2),
    ("K_5", complete(range(5)), 2, 4),
    ("K_4 + K_5 (disjoint union)", disjoint_union([complete(range(4)), complete(range(5))]), 3, 6),
    ("K_4-block chain, 3 blocks", k4_block_chain(3), 3, 6),
    ("K_4 with four pendant edges", add_pendant_edges(complete(range(4)), 0, 4), 1, 2),
    ("K_4-block chain with pendant edge", add_pendant_edges(k4_block_chain(3), 3, 1), 3, 6),
    ("K_7", complete(range(7)), 7, 9),
    ("K_8 (7-regular)", complete(range(8)), 8, 12),
)


def main():
    failures = 0
    for name, graph, expected_nu, expected_tau in CASES:
        deg = degrees(graph)
        delta = max(deg.values()) if deg else 0
        nu = packing_number(graph)
        tau = cover_number(graph)
        status = "PASS" if (nu, tau) == (expected_nu, expected_tau) else "FAIL"
        if status == "FAIL":
            failures += 1
        tight = "tau=2nu" if tau == 2 * nu else f"tau<2nu (2nu={2 * nu})"
        print(f"{status} {name}: nu={nu} tau={tau} Delta={delta} [{tight}]")
        if delta > 7:
            print(f"NOTE {name} has maximum degree {delta} > 7 (outside the main theorem)")

    # The paper's sharpness claim, restated as a machine check: each named
    # witness must have maximum degree at most 7 and attain tau = 2 nu.
    sharp = (
        "K_4",
        "K_5",
        "K_4 + K_5 (disjoint union)",
        "K_4-block chain, 3 blocks",
        "K_4 with four pendant edges",
        "K_4-block chain with pendant edge",
    )
    exact_degree_seven = {
        "K_4 with four pendant edges",
        "K_4-block chain with pendant edge",
    }
    for name, graph, _, _ in CASES:
        if name not in sharp:
            continue
        nu, tau = packing_number(graph), cover_number(graph)
        delta = max(degrees(graph).values())
        wrong_degree = delta > 7 or (name in exact_degree_seven and delta != 7)
        if wrong_degree or tau != 2 * nu:
            print(f"FAIL sharpness witness {name}: Delta={delta} nu={nu} tau={tau}")
            failures += 1
        else:
            degree_claim = "= 7" if name in exact_degree_seven else "<= 7"
            print(f"PASS sharpness witness {name}: Delta={delta} {degree_claim} and tau=2nu={tau}")

    if failures:
        print(f"FAIL {failures} reference value(s) disagree")
        return 1
    print("ALL SHARPNESS AND ANCHOR CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
