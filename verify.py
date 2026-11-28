"""Verify the distances and enumerate all spanning trees of the graph.
Copyright 2026 Ronak Patel (Avon Labs). SPDX-License-Identifier: Apache-2.0
"""

from collections import Counter
from itertools import combinations
from math import comb


PATHS = (
    (3, 2, 5, 4), (3, 6, 14, 4), (3, 7, 8, 4),
    (2, 0, 12, 4), (6, 9, 13, 4), (8, 11, 1, 10, 4),
)
ORDER = 15


def circle_data(edges):
    dist = [[0 if i == j else ORDER for j in range(ORDER)] for i in range(ORDER)]
    for x, y in edges:
        dist[x][y] = dist[y][x] = 1
    for k in range(ORDER):
        for i in range(ORDER):
            for j in range(ORDER):
                dist[i][j] = min(dist[i][j], dist[i][k] + dist[k][j])
    ecc = [max(row) for row in dist]
    radius = min(ecc)
    return radius, {v: tuple(i for i, d in enumerate(dist[v]) if d == radius)
                    for v in range(ORDER) if ecc[v] == radius}


def tree_leaf_count(edges):
    parent = list(range(ORDER))
    degree = [0] * ORDER

    def root(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for x, y in edges:
        a, b = root(x), root(y)
        if a == b:
            return None
        parent[a] = b
        degree[x] += 1
        degree[y] += 1
    # A forest on 15 vertices with 14 edges is connected.
    return degree.count(1)


def main():
    edges = sorted({tuple(sorted((x, y))) for path in PATHS for x, y in zip(path, path[1:])})
    assert len(edges) == 19
    radius, circles = circle_data(edges)
    sizes = {v: len(circle) for v, circle in circles.items()}
    assert radius == 3 and sizes == {4: 1, 5: 5, 7: 8, 8: 4, 12: 6, 13: 6, 14: 5}

    counts = Counter()
    examined = 0
    for candidate in combinations(edges, ORDER - 1):
        examined += 1
        leaves = tree_leaf_count(candidate)
        if leaves is not None:
            counts[leaves] += 1
    assert examined == comb(19, 14) == 11628
    assert counts == {3: 32, 4: 250, 5: 665, 6: 752, 7: 386, 8: 60}
    assert sum(counts.values()) == 2145
    assert max(counts) * min(sizes.values()) < 1 + max(sizes.values())
    print('Radius:', radius)
    print('Circle sizes by center:', sizes)
    print('Edge sets examined:', examined, 'spanning trees:', sum(counts.values()))
    print('Spanning trees by number of leaves:', dict(sorted(counts.items())))


if __name__ == '__main__':
    main()
