# A fifteen-vertex counterexample to Graffiti.pc Conjecture 154

Ronak Patel (Avon Labs) · Apache-2.0

The graph has radius three. Its largest central radial circle has eight vertices and its smallest has one. The conjecture therefore requires a spanning tree with nine leaves. Every spanning tree has at most eight leaves, and sixty spanning trees attain eight.

The manuscript gives the six paths defining the graph and a short proof of the leaf bound. Of three internally disjoint paths between the same two vertices, a tree can retain at most one. A tree with nine leaves would have to retain at least two.

## Formal statement

`RadialExample.not_conjecture154` refutes the conjecture for finite connected simple graphs of order at least two. The formalization takes the maximum and minimum over the actual set of radial-circle orders. It multiplies the inequality by the minimum, which is positive in this domain. The distance matrix is certified by adjacent-vertex inequalities and explicit decreasing paths. The spanning-tree upper bound uses the degree sum and uniqueness of paths in a tree. Both entry modules contain the complete proof and import only Mathlib.

## Reproduction

Use the pinned Lean toolchain and Python 3. From the project root run

```sh
sha256sum -c SHA256SUMS.txt
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Acyclic
lake build
lake env leanchecker -v Solution Challenge
lake env lake comparator
python3 -B verify.py
```

The separate Python program reconstructs the graph from the six paths, computes all-pairs distances by Floyd–Warshall and tests all 11,628 fourteen-edge subsets for acyclicity. It finds 2,145 spanning trees and the leaf distribution reported in the manuscript.

## Provenance

Ermelinda DeLaViña announced entry 154 in 2005. It concerns central radial circles and the maximum leaf number of a spanning tree. The computational project p0010 reduced the question to a conjectured lemma about centers with a unique farthest vertex. Its follow-up work documented the limits of several proposed constructions. This graph refutes both entry 154 and the proposed lemma. The related entry 155 asks about the number of distinct radial-circle orders. For this graph there are five such orders, so its eight leaves satisfy the bound in entry 155. [Original catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf) · [Computational study](https://github.com/takumayellow/math-autoresearch/tree/c24c95c4e0f706f5e236ad6b5bd68ca9a851710c/papers/p0010_wowii_ls_lower_bounds) · [Follow-up work](https://github.com/takumayellow/math-autoresearch/issues/4)

An AI assistant helped construct the example, develop the proof, implement the checks and prepare the manuscript.
