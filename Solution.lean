-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section
noncomputable section
namespace RadialCircles
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V]
def eccentricity (G : SimpleGraph V) (x : V) := univ.sup fun v => G.dist v x
def circle (G : SimpleGraph V) (x : V) := univ.filter fun v => G.dist v x = eccentricity G x
def centers (G : SimpleGraph V) := univ.filter fun x => ∀ v, eccentricity G x ≤ eccentricity G v
def leaves (T : SimpleGraph V) := (univ.filter fun v => T.degree v = 1).card

theorem dist_bound (G : SimpleGraph V) (x y : V) : G.dist y x ≤ eccentricity G x :=
  le_sup (f := fun v => G.dist v x) (mem_univ y)

omit [Fintype V] in
private theorem step (G : SimpleGraph V) (hg : G.Connected) {v r : V} (hn : v ≠ r) :
    ∃ u, G.Adj v u ∧ G.dist u r + 1 = G.dist v r := by
  obtain ⟨p,hp⟩ := hg.exists_walk_length_eq_dist v r
  cases p with
  | nil => exact (hn rfl).elim
  | @cons _ u _ e q =>
    have hq := G.dist_le q
    have ht : G.dist v r ≤ G.dist v u + G.dist u r := hg.dist_triangle
    rw [dist_eq_one_iff_adj.mpr e] at ht
    simp only [Walk.length_cons] at hp
    exact ⟨u,e,by omega⟩

omit [Fintype V] in
private def parent (G : SimpleGraph V) (hg : G.Connected) (r v : V) : V :=
  if h : v = r then r else (step G hg h).choose

omit [Fintype V] in
private theorem parent_step (G : SimpleGraph V) (hg : G.Connected) {r v : V} (h : v ≠ r) :
    G.Adj v (parent G hg r v) ∧ G.dist (parent G hg r v) r + 1 = G.dist v r := by
  simp only [parent,h,↓reduceDIte]
  exact (step G hg h).choose_spec

/-- Vertices with no neighbor farther from the specified root. -/
def peaks (G : SimpleGraph V) (r : V) := univ.filter fun v =>
  ∀ z, G.Adj v z → G.dist z r ≤ G.dist v r

theorem circle_subset_peaks (G : SimpleGraph V) (r : V) : circle G r ⊆ peaks G r := by
  intro v hv
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro z _
  simpa [(mem_filter.mp hv).2] using dist_bound G r z

/-- Choose one inward edge at the local peaks, preserving all interior edges. -/
private def layerGraph (G : SimpleGraph V) (hg : G.Connected) (r : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ peaks G r → y = parent G hg r x) ∧
    (y ∈ peaks G r → x = parent G hg r y)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem layer_reach (G : SimpleGraph V) (hg : G.Connected) (r x : V) :
    (layerGraph G hg r).Reachable x r := by
  by_cases h : x = r
  · subst x; exact .refl _
  let y := parent G hg r x
  obtain ⟨e,down⟩ := parent_step G hg h
  have notOuter : y ∉ peaks G r := by
    intro hy
    have hh := (mem_filter.mp hy).2 x e.symm
    dsimp [y] at hh
    omega
  have edge : (layerGraph G hg r).Adj x y := ⟨e,fun _ => rfl,fun h => (notOuter h).elim⟩
  exact edge.reachable.trans (layer_reach G hg r y)
termination_by G.dist x r
decreasing_by omega

/-- All local peaks can be leaves simultaneously. -/
theorem peak_leaves [Nontrivial V] (G : SimpleGraph V) (hg : G.Connected) (r : V) :
    ∃ T ≤ G, T.IsTree ∧ ∀ v ∈ peaks G r, T.degree v = 1 := by
  have hc : (layerGraph G hg r).Connected :=
    {preconnected := fun x y => (layer_reach G hg r x).trans (layer_reach G hg r y).symm}
  obtain ⟨T,hT,ht⟩ := hc.exists_isTree_le
  refine ⟨T,hT.trans (fun _ _ h => h.1),ht,?_⟩
  intro v hv
  have inc : T.neighborFinset v ⊆ {parent G hg r v} := by
    intro w hw
    have e : T.Adj v w := by simpa using hw
    simpa using (hT e).2.1 hv
  have bound : T.degree v ≤ 1 := by simpa using card_le_card inc
  have pos := ht.connected.preconnected.degree_pos_of_nontrivial v
  omega

theorem circle_leaves [Nontrivial V] (G : SimpleGraph V) (hg : G.Connected) (r : V) :
    ∃ T ≤ G, T.IsTree ∧ ∀ v ∈ circle G r, T.degree v = 1 := by
  obtain ⟨T,h,ht,leaf⟩ := peak_leaves G hg r
  exact ⟨T,h,ht,fun v hv => leaf v (circle_subset_peaks G r hv)⟩

theorem sphere_bound [Nontrivial V] (G : SimpleGraph V) (hg : G.Connected) (r : V) :
    ∃ T ≤ G, T.IsTree ∧ (circle G r).card ≤ leaves T := by
  obtain ⟨T,hs,ht,hle⟩ := circle_leaves G hg r
  exact ⟨T,hs,ht,card_le_card (fun x hx => mem_filter.mpr ⟨mem_univ _,hle x hx⟩)⟩

/-- The known reduction of WOWII 154 in the case that all radial circles have size at least two. -/
theorem min_circle_two [Nontrivial V] (G : SimpleGraph V) (hg : G.Connected) (a b : V)
    (hb : 2 ≤ (circle G b).card) : ∃ T ≤ G, T.IsTree ∧
      (circle G a).card+1 ≤ leaves T * (circle G b).card := by
  obtain ⟨T,hs,ht,hle⟩ := sphere_bound G hg a
  have non : (circle G a).Nonempty := by
    obtain ⟨v,hv,hmax⟩ := (univ : Finset V).exists_max_image (fun v => G.dist v a) univ_nonempty
    exact ⟨v,mem_filter.mpr ⟨hv,le_antisymm (dist_bound G a v) (Finset.sup_le (fun y hy => hmax y hy))⟩⟩
  have pos := non.card_pos
  refine ⟨T,hs,ht,?_⟩
  have bound := Nat.mul_le_mul_left (leaves T) hb
  omega
omit [Fintype V] in
private theorem separates_walk {G : SimpleGraph V} {S : Set V} {u x y : V}
    (closed : ∀ a ∈ S, ∀ b, G.Adj a b → b = u ∨ b ∈ S)
    (p : G.Walk x y) (hx : x ∈ S) (hy : y ∉ S) : u ∈ p.support := by
  induction p with
  | nil => contradiction
  | @cons a b c e p ih =>
    rcases closed a hx b e with h | h
    · subst b
      exact List.mem_cons_of_mem _ p.start_mem_support
    · exact List.mem_cons_of_mem _ (ih h hy)

omit [Fintype V] in
private theorem through_cut {G : SimpleGraph V} (hg : G.Connected) {S : Finset V} {u a b : V}
    (split : ∀ x ∈ S, ∀ y, G.Adj x y → y = u ∨ y ∈ S)
    (ha : a ∈ S) (hb : b ∉ S) : G.dist a u + G.dist u b ≤ G.dist a b := by
  obtain ⟨p,hp⟩ := hg.exists_walk_length_eq_dist a b
  have hit := separates_walk (S := (S : Set V)) split p ha hb
  have h₁ := G.dist_le (p.takeUntil u hit)
  have h₂ := G.dist_le (p.dropUntil u hit)
  have eq := congrArg SimpleGraph.Walk.length (p.take_spec hit)
  simp only [Walk.length_append] at eq
  omega

/-- If deleting a center separates a nonempty set from another center, that set
contributes a leaf in addition to the entire radial circle of the first center. -/
theorem separated_centers [Nontrivial V] (G : SimpleGraph V) (hg : G.Connected) {u b : V}
    (hb : b ∈ centers G) (different : u ≠ b) {S : Finset V} (has : S.Nonempty) (outside : b ∉ S)
    (split : ∀ x ∈ S, ∀ y, G.Adj x y → y = u ∨ y ∈ S) :
    ∃ T ≤ G, T.IsTree ∧ (circle G u).card + 1 ≤ leaves T := by
  obtain ⟨w,hw,top⟩ := S.exists_max_image (fun x => G.dist x u) has
  have peak : w ∈ peaks G u := by
    refine mem_filter.mpr ⟨mem_univ _,fun y e => ?_⟩
    rcases split w hw y e with rfl | h
    · simp
    · exact top y h
  have pos := hg.pos_dist_of_ne different
  have far := through_cut hg split hw outside
  have low := dist_bound G b w
  have minE := (mem_filter.mp hb).2 u
  have internal : w ∉ circle G u := by
    intro h
    have eq := (mem_filter.mp h).2
    omega
  obtain ⟨T,hT,ht,hle⟩ := peak_leaves G hg u
  have inc : insert w (circle G u) ⊆ univ.filter (fun v => T.degree v = 1) := by
    intro v hv
    rw [mem_insert] at hv
    rcases hv with rfl | h
    · exact mem_filter.mpr ⟨mem_univ _,hle _ peak⟩
    · exact mem_filter.mpr ⟨mem_univ _,hle v (circle_subset_peaks G u h)⟩
  exact ⟨T,hT,ht,by simpa only [card_insert_of_notMem internal,leaves] using card_le_card inc⟩

omit [Fintype V] in
/-- A walk leaving a region meets a vertex on its prescribed boundary. -/
private theorem walk_exit {G : SimpleGraph V} {S D : Set V} {x y : V}
    (boundary : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S ∨ b ∈ D)
    (p : G.Walk x y) (hx : x ∈ S) (hy : y ∉ S) : ∃ z ∈ D, z ∈ p.support := by
  induction p with
  | nil => contradiction
  | @cons a b c e p ih =>
    rcases boundary a hx b e with h | h
    · obtain ⟨z,hz,hp⟩ := ih h hy
      exact ⟨z,hz,List.mem_cons_of_mem _ hp⟩
    · exact ⟨b,h,List.mem_cons_of_mem _ p.start_mem_support⟩

omit [Fintype V] in
private theorem geodesic_via {G : SimpleGraph V} {x y z : V}
    (p : G.Walk x y) (hp : p.length = G.dist x y) (hz : z ∈ p.support) :
    G.dist x z + G.dist z y ≤ G.dist x y := by
  have hl := G.dist_le (p.takeUntil z hz)
  have hr := G.dist_le (p.dropUntil z hz)
  have eq := congrArg SimpleGraph.Walk.length (p.take_spec hz)
  simp only [Walk.length_append] at eq
  omega

/-- In a component separated from b by the root and its outer sphere, the layer
at complementary depth consists of farthest vertices for the center b. -/
theorem complementary_layer (G : SimpleGraph V) (hg : G.Connected) {u b : V}
    (hb : b ∈ centers G) {S : Set V} (outside : b ∉ S)
    (barrier : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S ∨ y = u ∨ y ∈ circle G u)
    {x : V} (inside : x ∈ S) (level : G.dist x u + G.dist u b = eccentricity G u) :
    x ∈ circle G b := by
  obtain ⟨p,hp⟩ := hg.exists_walk_length_eq_dist x b
  obtain ⟨z,hz,hit⟩ := walk_exit (D := {v | v = u ∨ v ∈ circle G u}) barrier p inside outside
  have via := geodesic_via p hp hit
  have ub := (mem_filter.mp hb).2 u
  have xb := dist_bound G b x
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases hz with rfl | hz
  · omega
  · have az := (mem_filter.mp hz).2
    have left : G.dist z u ≤ G.dist z x + G.dist x u := hg.dist_triangle
    have right : G.dist z u ≤ G.dist z b + G.dist b u := hg.dist_triangle
    rw [G.dist_comm (u := z) (v := x)] at left
    rw [G.dist_comm (u := b) (v := u)] at right
    omega

/-- If the farthest vertex of b is unique, so is any vertex at the complementary
depth on the other side of this separation. -/
theorem unique_complementary_layer (G : SimpleGraph V) (hg : G.Connected) {u b : V}
    (hb : b ∈ centers G) (one : (circle G b).card = 1) {S : Finset V} (outside : b ∉ S)
    (barrier : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S ∨ y = u ∨ y ∈ circle G u) :
    (S.filter (fun x => G.dist x u + G.dist u b = eccentricity G u)).card ≤ 1 := by
  rw [← one]
  exact card_le_card fun x hx => complementary_layer G hg hb (S := (S : Set V))
    outside barrier (mem_filter.mp hx).1 (mem_filter.mp hx).2

/-- At the next depth, a vertex which is not farthest from b forces a farthest
vertex of u reachable from both x and b along geodesics directed away from u. -/
theorem next_layer_connector (G : SimpleGraph V) (hg : G.Connected) {u b : V}
    (hb : b ∈ centers G) {S : Set V} (outside : b ∉ S)
    (barrier : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S ∨ y = u ∨ y ∈ circle G u)
    {x : V} (inside : x ∈ S) (level : G.dist x u + G.dist u b = eccentricity G u + 1)
    (notFar : x ∉ circle G b) :
    ∃ a ∈ circle G u, G.dist x a + G.dist x u = eccentricity G u ∧
      G.dist b a + G.dist b u = eccentricity G u := by
  obtain ⟨p,hp⟩ := hg.exists_walk_length_eq_dist x b
  obtain ⟨a,ha,hit⟩ := walk_exit (D := {v | v = u ∨ v ∈ circle G u}) barrier p inside outside
  have via := geodesic_via p hp hit
  have ub := (mem_filter.mp hb).2 u
  have xb := dist_bound G b x
  have strict : G.dist x b < eccentricity G b := lt_of_le_of_ne xb (fun h =>
    notFar (mem_filter.mpr ⟨mem_univ _,h⟩))
  rcases ha with rfl | ha
  · omega
  · refine ⟨a,ha,?_⟩
    have au := (mem_filter.mp ha).2
    have left : G.dist a u ≤ G.dist a x + G.dist x u := hg.dist_triangle
    have right : G.dist a u ≤ G.dist a b + G.dist b u := hg.dist_triangle
    rw [G.dist_comm (u := a) (v := x)] at left
    rw [G.dist_comm (u := a) (v := b)] at via right
    rw [G.dist_comm (u := u) (v := b)] at level
    omega

#print axioms unique_complementary_layer
#print axioms next_layer_connector
#print axioms separated_centers
#print axioms min_circle_two
end RadialCircles
