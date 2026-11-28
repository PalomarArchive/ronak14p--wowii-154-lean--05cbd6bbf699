-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import Solution

@[expose] public section
noncomputable section
namespace RadialCircles
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V]

/-- A connected dominating set can be extended to a spanning tree in which every
vertex outside the set is a leaf. -/
theorem dominating_leaves [Nontrivial V] (G : SimpleGraph V) (K : Finset V)
    (hc : (G.induce (K : Set V)).Connected)
    (dom : ∀ x ∉ K, ∃ y ∈ K, G.Adj x y) :
    ∃ T ≤ G, T.IsTree ∧ ∀ x ∉ K, T.degree x = 1 := by
  let p (x : V) := if h : x ∈ K then x else (dom x h).choose
  have parent_ok (x : V) (hx : x ∉ K) : p x ∈ K ∧ G.Adj x (p x) := by
    simpa only [p,hx,↓reduceDIte] using (dom x hx).choose_spec
  let H : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ (x ∉ K → y = p x) ∧ (y ∉ K → x = p y)
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let lift : G.induce (K : Set V) →g H := {
    toFun := fun x => x.val
    map_rel' := fun {x y} e => ⟨e, fun h => (h x.property).elim, fun h => (h y.property).elim⟩ }
  have inside (x y : V) (hx : x ∈ K) (hy : y ∈ K) : H.Reachable x y :=
    (hc ⟨x,hx⟩ ⟨y,hy⟩).map lift
  have join (x : V) : ∃ q ∈ K, H.Reachable x q := by
    by_cases h : x ∈ K
    · exact ⟨x,h,.refl _⟩
    · obtain ⟨hq,e⟩ := parent_ok x h
      exact ⟨p x,hq,Adj.reachable (show H.Adj x (p x) from
        ⟨e,fun _ => rfl,fun hn => (hn hq).elim⟩)⟩
  have hconn : H.Connected := by
    refine {preconnected := ?_}
    intro x y
    obtain ⟨a,ha,xa⟩ := join x
    obtain ⟨b,hb,yb⟩ := join y
    exact xa.trans ((inside a b ha hb).trans yb.symm)
  obtain ⟨T,th,ht⟩ := hconn.exists_isTree_le
  refine ⟨T,th.trans (fun _ _ h => h.1),ht,?_⟩
  intro x hx
  have inc : T.neighborFinset x ⊆ {p x} := by
    intro q hq
    exact mem_singleton.mpr ((th (show T.Adj x q by simpa using hq)).2.1 hx)
  have up : T.degree x ≤ 1 := by simpa using card_le_card inc
  have pos := ht.connected.preconnected.degree_pos_of_nontrivial x
  omega

/-- A nonempty connected core containing at most one circle vertex certifies
an extra leaf when it omits two distinct interior vertices and dominates G. -/
theorem one_circle_exchange [Nontrivial V] (G : SimpleGraph V) {u a x y : V}
    (ha : a ∈ circle G u) (hx : x ∉ circle G u) (hy : y ∉ circle G u) (hne : x ≠ y)
    (K : Finset V) (meets : ∀ v ∈ circle G u, v ≠ a → v ∉ K)
    (xout : x ∉ K) (yout : y ∉ K)
    (hc : (G.induce (K : Set V)).Connected)
    (dom : ∀ v ∉ K, ∃ w ∈ K, G.Adj v w) :
    ∃ T ≤ G, T.IsTree ∧ (circle G u).card + 1 ≤ leaves T := by
  obtain ⟨T,hs,ht,leaf⟩ := dominating_leaves G K hc dom
  let base := (circle G u).erase a
  have xx : x ∉ base := fun h => hx (mem_of_mem_erase h)
  have yy : y ∉ insert x base := by simp [base,hne.symm,hy]
  have inc : insert y (insert x base) ⊆ univ.filter (fun v => T.degree v = 1) := by
    intro v h
    refine mem_filter.mpr ⟨mem_univ _,leaf v ?_⟩
    simp only [mem_insert,base,mem_erase] at h
    rcases h with rfl | rfl | ⟨different,mem⟩
    · exact yout
    · exact xout
    · exact meets v mem different
  have cmp := card_le_card inc
  rw [card_insert_of_notMem yy,card_insert_of_notMem xx] at cmp
  have eq : base.card + 1 = (circle G u).card := card_erase_add_one ha
  exact ⟨T,hs,ht,by unfold leaves; omega⟩

#print axioms one_circle_exchange
end RadialCircles
