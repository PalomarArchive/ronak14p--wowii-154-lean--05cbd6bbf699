-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import CoreExchange

@[expose] public section
noncomputable section
namespace RadialCircles
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V]

/-- An inward neighbor is an admissible parent in a breadth-first tree. -/
def inward (G : SimpleGraph V) (u y z : V) : Prop :=
  G.Adj y z ∧ G.dist z u + 1 = G.dist y u

omit [Fintype V] in
theorem inward_exists (G : SimpleGraph V) (hg : G.Connected) {u y : V} (hne : y ≠ u) :
    ∃ z, inward G u y z := by
  obtain ⟨p,hp⟩ := hg.exists_walk_length_eq_dist y u
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ z _ e q =>
    have low := G.dist_le q
    have high : G.dist y u ≤ G.dist y z + G.dist z u := hg.dist_triangle
    rw [dist_eq_one_iff_adj.mpr e] at high
    simp only [Walk.length_cons] at hp
    exact ⟨z,e,by omega⟩

omit [Fintype V] in
/-- Choosing all parents in K makes K connected. -/
private theorem inward_reach (G : SimpleGraph V) (u : V) (K : Finset V) (hu : u ∈ K)
    (parents : ∀ y ≠ u, ∃ z ∈ K, inward G u y z)
    (x : (K : Set V)) : (G.induce (K : Set V)).Reachable x ⟨u,hu⟩ := by
  by_cases h : x.val = u
  · have eq : x = ⟨u,hu⟩ := Subtype.ext h
    exact eq ▸ .refl _
  obtain ⟨z,hz,edge,depth⟩ := parents x h
  have e : (G.induce (K : Set V)).Adj x ⟨z,hz⟩ := edge
  exact e.reachable.trans (inward_reach G u K hu parents ⟨z,hz⟩)
termination_by G.dist x.val u
decreasing_by omega

/-- If every nonroot vertex can choose a parent other than an interior x,
then x and the entire outer sphere can be leaves of a single spanning tree. -/
theorem avoid_inward_parent [Nontrivial V] (G : SimpleGraph V) (hg : G.Connected)
    {u x : V} (xu : x ≠ u) (inner : x ∉ circle G u)
    (avoid : ∀ y ≠ u, ∃ z, inward G u y z ∧ z ≠ x) :
    ∃ T ≤ G, T.IsTree ∧ (circle G u).card + 1 ≤ leaves T := by
  let K := univ.filter (fun v => v ∉ circle G u ∧ v ≠ x)
  have pos : 0 < eccentricity G u :=
    lt_of_lt_of_le (hg.pos_dist_of_ne xu) (dist_bound G u x)
  have hu : u ∈ K := by
    refine mem_filter.mpr ⟨mem_univ _,?_,xu.symm⟩
    simpa [circle] using pos.ne
  have parents (y : V) (hy : y ≠ u) : ∃ z ∈ K, inward G u y z := by
    obtain ⟨z,h,ne⟩ := avoid y hy
    have ly := dist_bound G u y
    have eq := h.2
    have nz : z ∉ circle G u := fun hz => by
      have top := (mem_filter.mp hz).2
      omega
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,nz,ne⟩,h⟩
  have hc : (G.induce (K : Set V)).Connected := by
    let : Nonempty (K : Set V) := ⟨⟨u,hu⟩⟩
    refine {preconnected := ?_}
    intro a b
    exact (inward_reach G u K hu parents a).trans (inward_reach G u K hu parents b).symm
  have dom (y : V) (hy : y ∉ K) : ∃ z ∈ K, G.Adj y z := by
    obtain ⟨z,hz,h⟩ := parents y (fun he => hy (he ▸ hu))
    exact ⟨z,hz,h.1⟩
  obtain ⟨T,ht,tree,leaf⟩ := dominating_leaves G K hc dom
  have sub : insert x (circle G u) ⊆ univ.filter (fun v => T.degree v = 1) := by
    intro v h
    refine mem_filter.mpr ⟨mem_univ _,leaf v ?_⟩
    intro inK
    obtain ⟨outside,diff⟩ := (mem_filter.mp inK).2
    exact (mem_insert.mp h).elim diff outside
  refine ⟨T,ht,tree,?_⟩
  simpa only [card_insert_of_notMem inner,leaves] using card_le_card sub

/-- At equality every interior nonroot vertex is the unique available BFS
parent of some vertex in the next layer. -/
theorem private_child [Nontrivial V] (G : SimpleGraph V) (hg : G.Connected)
    {u x : V} (xu : x ≠ u) (inner : x ∉ circle G u)
    (tight : ∀ T ≤ G, T.IsTree → leaves T ≤ (circle G u).card) :
    ∃ y, inward G u y x ∧ ∀ z, inward G u y z → z = x := by
  by_contra! missing
  have avoid (y : V) (hy : y ≠ u) : ∃ z, inward G u y z ∧ z ≠ x := by
    obtain ⟨z,hz⟩ := inward_exists G hg hy
    by_cases e : z = x
    · subst z
      exact missing y hz
    · exact ⟨z,hz,e⟩
  obtain ⟨T,ht,tree,extra⟩ := avoid_inward_parent G hg xu inner avoid
  have small := tight T ht tree
  omega

#print axioms private_child
end RadialCircles
