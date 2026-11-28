-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section
namespace RadialExample
open SimpleGraph Finset
variable {V : Type*} [Fintype V]

/-- The orders of the radial circles, taken over all vertices of minimum eccentricity. -/
noncomputable def circleSizes (G : SimpleGraph V) : Finset ℕ := by
  classical
  let e := fun u => univ.sup (fun v => G.dist v u)
  let centers := univ.filter fun u => ∀ v, e u ≤ e v
  exact centers.image fun u => (univ.filter fun v => G.dist v u = e u).card

noncomputable def leaves (T : SimpleGraph V) : ℕ := by
  classical
  exact (univ.filter fun v => T.degree v = 1).card

/-- Entry 154, on nontrivial finite connected simple graphs. Multiplication by
the positive minimum circle size expresses the original real inequality. -/
def Conjecture154 : Prop := ∀ (W : Type) [Fintype W] [Nontrivial W] (G : SimpleGraph W),
  G.Connected → ∀ h : (circleSizes G).Nonempty, ∃ T ≤ G, T.IsTree ∧
    1 + (circleSizes G).max' h ≤ leaves T * (circleSizes G).min' h

abbrev Vertex := Fin 15
def neighbors : Array (List Vertex) := #[
  [2, 12],
  [10, 11],
  [0, 3, 5],
  [2, 6, 7],
  [5, 8, 10, 12, 13, 14],
  [2, 4],
  [3, 9, 14],
  [3, 8],
  [4, 7, 11],
  [6, 13],
  [1, 4],
  [1, 8],
  [0, 4],
  [4, 9],
  [4, 6]]
def distances : Array (Array ℕ) := #[
  #[0, 4, 1, 2, 2, 2, 3, 3, 3, 4, 3, 4, 1, 3, 3],
  #[4, 0, 4, 4, 2, 3, 4, 3, 2, 4, 1, 1, 3, 3, 3],
  #[1, 4, 0, 1, 2, 1, 2, 2, 3, 3, 3, 4, 2, 3, 3],
  #[2, 4, 1, 0, 3, 2, 1, 1, 2, 2, 4, 3, 3, 3, 2],
  #[2, 2, 2, 3, 0, 1, 2, 2, 1, 2, 1, 2, 1, 1, 1],
  #[2, 3, 1, 2, 1, 0, 3, 3, 2, 3, 2, 3, 2, 2, 2],
  #[3, 4, 2, 1, 2, 3, 0, 2, 3, 1, 3, 4, 3, 2, 1],
  #[3, 3, 2, 1, 2, 3, 2, 0, 1, 3, 3, 2, 3, 3, 3],
  #[3, 2, 3, 2, 1, 2, 3, 1, 0, 3, 2, 1, 2, 2, 2],
  #[4, 4, 3, 2, 2, 3, 1, 3, 3, 0, 3, 4, 3, 1, 2],
  #[3, 1, 3, 4, 1, 2, 3, 3, 2, 3, 0, 2, 2, 2, 2],
  #[4, 1, 4, 3, 2, 3, 4, 2, 1, 4, 2, 0, 3, 3, 3],
  #[1, 3, 2, 3, 1, 2, 3, 3, 2, 3, 2, 3, 0, 2, 2],
  #[3, 3, 3, 3, 1, 2, 2, 3, 2, 1, 2, 3, 2, 0, 2],
  #[3, 3, 3, 2, 1, 2, 1, 3, 2, 2, 2, 3, 2, 2, 0]]
def parents : Array (Array Vertex) := #[
  #[0, 10, 0, 2, 12, 2, 3, 3, 4, 6, 4, 8, 0, 4, 4],
  #[12, 1, 5, 7, 10, 4, 14, 8, 11, 13, 1, 1, 4, 4, 4],
  #[2, 10, 2, 2, 5, 2, 3, 3, 4, 6, 4, 8, 0, 4, 4],
  #[2, 11, 3, 3, 5, 2, 3, 3, 7, 6, 4, 8, 0, 9, 6],
  #[12, 10, 5, 2, 4, 4, 14, 8, 4, 13, 4, 8, 4, 4, 4],
  #[2, 10, 5, 2, 5, 5, 3, 3, 4, 13, 4, 8, 4, 4, 4],
  #[2, 10, 3, 6, 14, 2, 6, 3, 4, 6, 4, 8, 4, 9, 6],
  #[2, 11, 3, 7, 8, 2, 3, 7, 7, 6, 4, 8, 4, 4, 4],
  #[12, 11, 3, 7, 8, 4, 3, 8, 8, 13, 4, 8, 4, 4, 4],
  #[2, 10, 3, 6, 13, 4, 9, 3, 4, 9, 4, 8, 4, 9, 6],
  #[12, 10, 5, 2, 10, 4, 14, 8, 4, 13, 10, 1, 4, 4, 4],
  #[12, 11, 3, 7, 8, 4, 3, 8, 11, 13, 1, 11, 4, 4, 4],
  #[12, 10, 0, 2, 12, 4, 14, 8, 4, 13, 4, 8, 12, 4, 4],
  #[12, 10, 5, 6, 13, 4, 9, 8, 4, 13, 4, 8, 4, 13, 4],
  #[12, 10, 3, 6, 14, 4, 14, 3, 4, 6, 4, 8, 4, 4, 14]]

def relation (x y : Vertex) := y ∈ neighbors[x.val]!
instance (x y : Vertex) : Decidable (relation x y) := inferInstanceAs (Decidable (_ ∈ _))
def graph : SimpleGraph Vertex where
  Adj := relation
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel graph.Adj := fun x y => inferInstanceAs (Decidable (relation x y))

def depth (r x : Vertex) := distances[r.val]![x.val]!
def parent (r x : Vertex) := parents[r.val]![x.val]!
private theorem root_depth : ∀ r, depth r r = 0 := by decide +kernel
private theorem down : ∀ r x, x ≠ r → graph.Adj x (parent r x) ∧
    depth r (parent r x) + 1 = depth r x := by decide +kernel
private theorem lip : ∀ r x y, graph.Adj x y → depth r x ≤ depth r y + 1 := by decide +kernel

private theorem realize (r x : Vertex) : ∃ p : graph.Walk x r, p.length = depth r x := by
  by_cases h : x = r
  · subst x; exact ⟨.nil,(root_depth _).symm⟩
  obtain ⟨a,step⟩ := down r x h
  obtain ⟨p,hp⟩ := realize r (parent r x)
  exact ⟨.cons a p,by rw [Walk.length_cons,hp,step]⟩
termination_by depth r x
decreasing_by omega

theorem connected : graph.Connected :=
  {preconnected := fun x y => (realize y x).choose.reachable}

private theorem lower {x y : Vertex} (r : Vertex) (p : graph.Walk x y) :
    depth r x ≤ p.length + depth r y := by
  induction p with
  | nil => simp
  | cons e q ih =>
    have hh := lip r _ _ e
    simp only [Walk.length_cons]
    omega

theorem distance_eq (r x : Vertex) : graph.dist x r = depth r x := by
  obtain ⟨p,h⟩ := realize r x
  obtain ⟨q,hq⟩ := connected.exists_walk_length_eq_dist x r
  exact le_antisymm (h ▸ graph.dist_le p) (by simpa [hq,root_depth] using lower r q)

def tableSizes : Finset ℕ :=
  let e := fun u => univ.sup (fun v => depth u v)
  (univ.filter fun u => ∀ v, e u ≤ e v).image fun u =>
    (univ.filter fun v => depth u v = e u).card

theorem sizes : circleSizes graph = {1,4,5,6,8} := by
  have table : tableSizes = {1,4,5,6,8} := by decide +kernel
  convert table using 1
  unfold circleSizes tableSizes
  simp only [distance_eq]

private theorem degree_bound {T : SimpleGraph Vertex} [DecidableRel T.Adj] (h : T ≤ graph)
    (v : Vertex) : T.degree v ≤ graph.degree v := degree_le_of_le (v := v) h

private theorem saturated {T : SimpleGraph Vertex} [DecidableRel T.Adj] (h : T ≤ graph)
    {v w : Vertex} (sat : T.degree v = graph.degree v) (edge : graph.Adj v w) : T.Adj v w := by
  have sub : T.neighborFinset v ⊆ graph.neighborFinset v := by
    intro z hz
    have e : T.Adj v z := by simpa using hz
    simpa using h e
  have eq := eq_of_subset_of_card_le sub (by simpa only [card_neighborFinset_eq_degree] using sat.ge)
  have hw : w ∈ graph.neighborFinset v := by simpa using edge
  rw [← eq] at hw
  simpa using hw

/-- A tree cannot contain two simple three-edge routes with different first steps. -/
private theorem no_parallel {T : SimpleGraph Vertex} (ht : T.IsTree)
    {s a b c d t : Vertex} (pnd : [s,a,b,t].Nodup) (qnd : [s,c,d,t].Nodup) (different : a ≠ c)
    (sa : T.Adj s a) (ab : T.Adj a b) (bt : T.Adj b t)
    (sc : T.Adj s c) (cd : T.Adj c d) (dt : T.Adj d t) : False := by
  let p : T.Walk s t := .cons sa (.cons ab (.cons bt .nil))
  let q : T.Walk s t := .cons sc (.cons cd (.cons dt .nil))
  have hp : p.IsPath := by simpa [Walk.isPath_def,p] using pnd
  have hq : q.IsPath := by simpa [Walk.isPath_def,q] using qnd
  have eq := (ht.isAcyclic.subsingleton_path s t).elim (⟨p,hp⟩ : T.Path s t) ⟨q,hq⟩
  have hs := congrArg (fun w : T.Path s t => w.val.support) eq
  exact different (show a = c ∧ b = d by simpa [p,q] using hs).1

open scoped Classical in
private theorem tree_balance {T : SimpleGraph Vertex} (ht : T.IsTree) :
    leaves T = 2 + ∑ v, (T.degree v - 2) := by
  have localEq (v : Vertex) : T.degree v + (if T.degree v = 1 then 1 else 0) =
      2 + (T.degree v - 2) := by
    have hp := ht.connected.preconnected.degree_pos_of_nontrivial v
    split_ifs <;> omega
  have hs := sum_congr (s₁ := (univ : Finset Vertex)) rfl (fun v _ => localEq v)
  simp only [sum_add_distrib, sum_boole, Nat.cast_id, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, T.sum_degrees_eq_twice_card_edges] at hs
  have he := ht.card_edgeFinset
  simp only [Fintype.card_fin] at he
  have edge_count : T.edgeFinset.card = 14 := by omega
  rw [edge_count] at hs
  have h : (univ.filter fun v => T.degree v = 1).card = 2 + ∑ v, (T.degree v - 2) := by omega
  exact h

/-- With seven units of excess, the edge constraints force two intact routes. -/
private theorem excess_budget {a b c d h : ℕ} {p q : Prop}
    (ba : a ≤ 1) (bb : b ≤ 1) (bc : c ≤ 1) (bd : d ≤ 1) (bh : h ≤ 4)
    (pa : ¬p → h ≤ 3) (pb : ¬q → h ≤ 3) (pq : ¬p → ¬q → h ≤ 2)
    (ab : a = 1 → p → b = 1 → q → False)
    (ac : a = 1 → p → c = 1 → d = 1 → False)
    (bc' : b = 1 → q → c = 1 → d = 1 → False) : a+c+h+b+d ≤ 6 := by
  by_contra! big
  by_cases hp : p <;> by_cases hq : q
  · by_cases x : a = 1 <;> by_cases y : b = 1
    · exact ab x hp y hq
    · exact ac x hp (by omega) (by omega)
    · exact bc' y hq (by omega) (by omega)
    · omega
  · have low := pb hq
    exact ac (by omega) hp (by omega) (by omega)
  · have low := pa hp
    exact bc' (by omega) hq (by omega) (by omega)
  · have low := pq hp hq
    omega

/-- The three short routes from 3 to 4 force a loss of two units of degree
excess from the five branch vertices. -/
theorem leaf_bound {T : SimpleGraph Vertex} (sub : T ≤ graph) (ht : T.IsTree) :
    leaves T ≤ 8 := by
  classical
  let hubs : Finset Vertex := {2,3,4,6,8}
  have low : ∀ v ∉ hubs, graph.degree v ≤ 2 := by decide +kernel
  have restrictSum : (∑ v ∈ hubs, (T.degree v - 2)) = ∑ v, (T.degree v - 2) := by
    apply sum_subset (subset_univ _)
    intro v _ outside
    exact Nat.sub_eq_zero_of_le ((degree_bound sub v).trans (low v outside))
  have sumEq := tree_balance ht
  rw [← restrictSum] at sumEq
  simp [hubs] at sumEq
  have d2 : graph.degree 2 = 3 := by decide +kernel
  have d3 : graph.degree 3 = 3 := by decide +kernel
  have d4 : graph.degree 4 = 6 := by decide +kernel
  have d6 : graph.degree 6 = 3 := by decide +kernel
  have d8 : graph.degree 8 = 3 := by decide +kernel
  have b2 := (degree_bound sub 2).trans d2.le
  have b3 := (degree_bound sub 3).trans d3.le
  have b4 := (degree_bound sub 4).trans d4.le
  have b6 := (degree_bound sub 6).trans d6.le
  have b8 := (degree_bound sub 8).trans d8.le
  have routeA (full : T.degree 2 = 3) (endEdge : T.Adj 4 5) :
      T.Adj 3 2 ∧ T.Adj 2 5 ∧ T.Adj 5 4 :=
    ⟨(saturated sub (full.trans d2.symm) (by decide : graph.Adj 2 3)).symm,
      saturated sub (full.trans d2.symm) (by decide),endEdge.symm⟩
  have routeB (full : T.degree 6 = 3) (endEdge : T.Adj 4 14) :
      T.Adj 3 6 ∧ T.Adj 6 14 ∧ T.Adj 14 4 :=
    ⟨(saturated sub (full.trans d6.symm) (by decide : graph.Adj 6 3)).symm,
      saturated sub (full.trans d6.symm) (by decide),endEdge.symm⟩
  have routeC (first : T.degree 3 = 3) (last : T.degree 8 = 3) :
      T.Adj 3 7 ∧ T.Adj 7 8 ∧ T.Adj 8 4 :=
    ⟨saturated sub (first.trans d3.symm) (by decide),
      (saturated sub (last.trans d8.symm) (by decide : graph.Adj 8 7)).symm,
      saturated sub (last.trans d8.symm) (by decide)⟩
  have singleMissing (missA : ¬T.Adj 4 5) (missB : ¬T.Adj 4 14) : T.degree 4 ≤ 4 := by
    let allowed := ((graph.neighborFinset 4).erase 5).erase 14
    have count : allowed.card = 4 := by decide +kernel
    have inc : T.neighborFinset 4 ⊆ allowed := by
      intro v hv
      have e : T.Adj 4 v := by simpa using hv
      refine mem_erase.mpr ⟨fun eq => missB (eq ▸ e), mem_erase.mpr ⟨fun eq => missA (eq ▸ e),?_⟩⟩
      simpa using sub e
    simpa only [card_neighborFinset_eq_degree,count] using card_le_card inc
  have lossA (h : ¬T.Adj 4 5) : T.degree 4 ≤ 5 := by
    by_contra! high
    exact h (saturated sub (by omega) (by decide))
  have lossB (h : ¬T.Adj 4 14) : T.degree 4 ≤ 5 := by
    by_contra! high
    exact h (saturated sub (by omega) (by decide))
  have ab (a : T.Adj 3 2 ∧ T.Adj 2 5 ∧ T.Adj 5 4) (b : T.Adj 3 6 ∧ T.Adj 6 14 ∧ T.Adj 14 4) :=
    no_parallel ht (by decide) (by decide) (by decide) a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2
  have ac (a : T.Adj 3 2 ∧ T.Adj 2 5 ∧ T.Adj 5 4) (c : T.Adj 3 7 ∧ T.Adj 7 8 ∧ T.Adj 8 4) :=
    no_parallel ht (by decide) (by decide) (by decide) a.1 a.2.1 a.2.2 c.1 c.2.1 c.2.2
  have bc (b : T.Adj 3 6 ∧ T.Adj 6 14 ∧ T.Adj 14 4) (c : T.Adj 3 7 ∧ T.Adj 7 8 ∧ T.Adj 8 4) :=
    no_parallel ht (by decide) (by decide) (by decide) b.1 b.2.1 b.2.2 c.1 c.2.1 c.2.2
  have outer {x : ℕ} (h : x - 2 = 1) : x = 3 := by omega
  have budget := excess_budget (a := T.degree 2 - 2) (b := T.degree 6 - 2)
    (c := T.degree 3 - 2) (d := T.degree 8 - 2) (h := T.degree 4 - 2)
    (p := T.Adj 4 5) (q := T.Adj 4 14)
    (Nat.sub_le_sub_right b2 2) (Nat.sub_le_sub_right b6 2)
    (Nat.sub_le_sub_right b3 2) (Nat.sub_le_sub_right b8 2) (Nat.sub_le_sub_right b4 2)
    (fun x => Nat.sub_le_sub_right (lossA x) 2)
    (fun x => Nat.sub_le_sub_right (lossB x) 2)
    (fun x y => Nat.sub_le_sub_right (singleMissing x y) 2)
    (fun a x b y => ab (routeA (outer a) x) (routeB (outer b) y))
    (fun a x c d => ac (routeA (outer a) x) (routeC (outer c) (outer d)))
    (fun b y c d => bc (routeB (outer b) y) (routeC (outer c) (outer d)))
  rw [sumEq]
  simpa only [Nat.add_assoc] using Nat.add_le_add_left budget 2

/-- The nontrivial graph violates Entry 154. -/
theorem not_conjecture154 : ¬ Conjecture154 := by
  intro bound
  have someSize : (circleSizes graph).Nonempty := by rw [sizes]; decide
  obtain ⟨T,sub,tree,h⟩ := bound Vertex graph connected someSize
  have hm : (circleSizes graph).max' someSize = 8 := by
    simp only [sizes]; rfl
  have hn : (circleSizes graph).min' someSize = 1 := by
    simp only [sizes]; rfl
  rw [hm,hn,mul_one] at h
  have cap := leaf_bound sub tree
  omega

#print axioms not_conjecture154
end RadialExample
