/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Approximation.Christofides
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

/-!
# Tests for Christofides' algorithm

Three complete runs of Christofides' algorithm, each built by hand with its minimality proofs:

* five points of the plane with the Manhattan distance, `(0, 0)`, `(1, 0)`, `(2, 0)`, `(0, 1)`
  and `(0, -1)`. The minimum spanning tree has vertices of degree `3`, `2` and `1`, so the
  vertex of degree `2` is not matched; the Euler circuit returns to the centre in its middle, and
  shortcutting skips that visit. The returned tour costs `8`, while some tours, such as
  `0, 2, 3, 1, 4`, cost more;
* two points: the tree edge and the matching pair join the same two points, and `T ⊎ M` keeps
  them as two parallel edges;
* one point `v` with `d(v, v) = 1`: the circuit is empty, the tour is `(v)` and costs `1`.

Each run instantiates `ChristofidesRun.three_halves_approx`. Minimality is checked with two
general facts proved here: a rooted spanning tree whose edges all have the least cost `c` of
an edge is a minimum spanning tree, and when `d(x, y) = w(x) + w(y)` on a set `O`, every perfect
matching on `O` has weight `∑_{x ∈ O} w(x)`.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MetricTSP

open SimpleGraph EdgeIndexedMultigraph IndexedWalk

/-! ### Minimality criteria -/

/-- A rooted tree with `k` edges, each of cost at least `c`, weighs at least `k * c`. -/
private theorem length_mul_le_weight {α : Type*} {d : α → α → ℕ} {c : ℕ}
    (hd : ∀ x y, x ≠ y → c ≤ d x y) {p : α} {F : Forest α} (h : (p :: F.preorder).Nodup) :
    F.preorder.length * c ≤ F.weight d p := by
  induction F generalizing p with
  | nil => simp [Forest.preorder, Forest.weight]
  | cons v ch sib ihc ihs =>
    simp only [Forest.preorder] at h
    have hpv : c ≤ d p v := hd p v fun hpv => (List.nodup_cons.1 h).1 (by simp [hpv])
    have h1 := ihc (p := v) (h.sublist ((List.sublist_append_left _ _).cons p))
    have h2 := ihs (p := p)
      (h.sublist ((List.sublist_append_right (v :: ch.preorder) _).cons_cons p))
    simp only [Forest.preorder, Forest.weight, List.cons_append, List.length_cons,
      List.length_append]
    nlinarith

/-- A rooted spanning tree whose edges all have the least cost `c` is a minimum spanning tree. -/
private theorem isMinSpanning_of_weight_eq {α : Type*} {d : α → α → ℕ} {c : ℕ}
    (hd : ∀ x y, x ≠ y → c ≤ d x y) {V : List α} {r : α} {F : Forest α} (hT : IsSpanning V r F)
    (hw : F.weight d r = F.preorder.length * c) : IsMinSpanning d V r F := by
  refine ⟨hT, fun r' F' hT' => ?_⟩
  have hlen : F.preorder.length = F'.preorder.length := by
    have h1 := hT.2.length_eq
    have h2 := hT'.2.length_eq
    simp only [List.length_cons] at h1 h2
    omega
  rw [hw, hlen]
  exact length_mul_le_weight hd (hT'.2.nodup_iff.2 hT'.1)

/-- When `d(x, y) = w(x) + w(y)` for distinct `x, y ∈ O`, every perfect matching on `O` weighs
`∑_{x ∈ O} w(x)`. -/
private theorem weight_eq_sum {α : Type*} [DecidableEq α] {O : Finset α} {d : α → α → ℕ}
    {w : α → ℕ} (hd : ∀ x ∈ O, ∀ y ∈ O, x ≠ y → d x y = w x + w y) (M : PerfectMatchingOn O) :
    M.weight d = ∑ x ∈ O, w x := by
  have hpair : ∀ a : M.firsts, d a (M.pairing a) = w a + w (M.pairing a) := fun a =>
    hd _ (M.firsts_subset a.2) _ (Finset.mem_sdiff.1 (M.pairing a).2).1
      fun h => (Finset.mem_sdiff.1 (M.pairing a).2).2 (h ▸ a.2)
  rw [PerfectMatchingOn.weight, Finset.sum_congr rfl fun a _ => hpair a, Finset.sum_add_distrib,
    Fintype.sum_equiv M.pairing (fun a => w (M.pairing a)) (fun b => w b) fun _ => rfl,
    Finset.sum_coe_sort M.firsts w, Finset.sum_coe_sort (O \ M.firsts) w, add_comm,
    Finset.sum_sdiff M.firsts_subset]

/-- The perfect matching on `O` with first entries `A` that pairs each `a ∈ A` with `f a`, with
inverse `g`. -/
private def mkMatching {α : Type*} [DecidableEq α] {O : Finset α} (A : Finset α) (hA : A ⊆ O)
    (f g : α → α) (hf : ∀ a ∈ A, f a ∈ O \ A) (hg : ∀ b ∈ O \ A, g b ∈ A)
    (hgf : ∀ a ∈ A, g (f a) = a) (hfg : ∀ b ∈ O \ A, f (g b) = b) : PerfectMatchingOn O where
  firsts := A
  firsts_subset := hA
  pairing :=
    { toFun := fun a => ⟨f a, hf a a.2⟩
      invFun := fun b => ⟨g b, hg b b.2⟩
      left_inv := fun a => Subtype.ext (hgf a a.2)
      right_inv := fun b => Subtype.ext (hfg b b.2) }

/-! ### Five points of the plane -/

/-- The points `(0, 0)`, `(1, 0)`, `(2, 0)`, `(0, 1)` and `(0, -1)`. -/
private def pt : Fin 5 → ℤ × ℤ := ![(0, 0), (1, 0), (2, 0), (0, 1), (0, -1)]

/-- The Manhattan distance between the points. -/
private def cost (i j : Fin 5) : ℕ := ((pt i).1 - (pt j).1).natAbs + ((pt i).2 - (pt j).2).natAbs

private theorem cost_symm : ∀ x y, cost x y = cost y x := by decide

private theorem cost_triangle : ∀ x y z, cost x z ≤ cost x y + cost y z := by decide

open Forest in
/-- The minimum spanning tree: root `0` with children `1`, `3` and `4`, and `2` below `1`. -/
private def plus : Forest (Fin 5) := cons 1 (cons 2 nil nil) (cons 3 nil (cons 4 nil nil))

example : plus.edges 0 = [s(0, 1), s(1, 2), s(0, 3), s(0, 4)] := rfl

private theorem plus_isMinSpanning : IsMinSpanning cost (List.finRange 5) 0 plus :=
  isMinSpanning_of_weight_eq (c := 1) (by decide) (by unfold IsSpanning; decide) (by decide)

-- The degrees are `3, 2, 1, 1, 1`: the vertex `1` of degree `2` is not matched.
private theorem plus_odd :
    oddDegreeVertices 0 plus plus_isMinSpanning.nodup = {0, 2, 3, 4} := by
  ext v
  simp only [oddDegreeVertices, Finset.mem_filter, List.mem_toFinset]
  rw [← @filter_inc_card _ _ (treeMultigraph 0 plus plus_isMinSpanning.nodup) _ v
    fun i => Sym2.Mem.decidable v ((plus.edges 0).get i)]
  revert v
  decide

example : Even (oddDegreeVertices 0 plus plus_isMinSpanning.nodup).card :=
  even_card_oddDegreeVertices 0 plus _

/-- The perfect matching `{0, 2}`, `{3, 4}` on the vertices of odd degree. -/
private noncomputable def plusMatching :
    PerfectMatchingOn (oddDegreeVertices 0 plus plus_isMinSpanning.nodup) :=
  mkMatching {0, 3} (by rw [plus_odd]; decide) (fun a => if a = 0 then 2 else 4)
    (fun b => if b = 2 then 0 else 3) (by rw [plus_odd]; decide) (by rw [plus_odd]; decide)
    (by decide) (by rw [plus_odd]; decide)

-- Every perfect matching on `{0, 2, 3, 4}` costs `4`, since `d(x, y) = w(x) + w(y)` there.
private theorem plusMatching_le
    (M' : PerfectMatchingOn (oddDegreeVertices 0 plus plus_isMinSpanning.nodup)) :
    plusMatching.weight cost ≤ M'.weight cost := by
  have hd : ∀ x ∈ oddDegreeVertices 0 plus plus_isMinSpanning.nodup,
      ∀ y ∈ oddDegreeVertices 0 plus plus_isMinSpanning.nodup,
      x ≠ y → cost x y = ![0, 0, 2, 1, 1] x + ![0, 0, 2, 1, 1] y := by
    rw [plus_odd]
    decide
  rw [weight_eq_sum hd, weight_eq_sum hd]

example : plusMatching.weight cost = 4 := by
  rw [weight_eq_sum (w := ![0, 0, 2, 1, 1]) (by rw [plus_odd]; decide), plus_odd]
  decide

-- The matching pair `{3, 4}` is an edge of `T ⊎ M`.
example : (christofidesMultigraph 0 plus _ plusMatching).ends (Sum.inr ⟨3, by decide⟩) =
    s(3, 4) := rfl

/-- The Euler circuit `0, 1, 2, 0, 3, 4, 0` of `T ⊎ M`; it goes from `2` to `0` along the matching
pair `{0, 2}` and from `3` to `4` along the pair `{3, 4}`. -/
private def plusCircuit :
    (christofidesMultigraph 0 plus plus_isMinSpanning.nodup plusMatching).IndexedWalk 0 0 :=
  cons (v := 1) (Sum.inl ⟨0, by decide⟩) rfl <|
  cons (v := 2) (Sum.inl ⟨1, by decide⟩) rfl <|
  cons (v := 0) (Sum.inr ⟨0, by decide⟩) Sym2.eq_swap <|
  cons (v := 3) (Sum.inl ⟨2, by decide⟩) rfl <|
  cons (v := 4) (Sum.inr ⟨3, by decide⟩) rfl <|
  cons (v := 0) (Sum.inl ⟨3, by decide⟩) Sym2.eq_swap <|
  nil 0

private theorem plusCircuit_isEulerian : plusCircuit.IsEulerian :=
  ⟨by unfold IsTrail; decide, by decide⟩

/-- The run of Christofides' algorithm on the five points. -/
private noncomputable def plusRun : ChristofidesRun cost (List.finRange 5) where
  root := 0
  forest := plus
  isMinSpanning := plus_isMinSpanning
  matching := plusMatching
  matching_le := plusMatching_le
  start := 0
  start_mem := by decide
  circuit := plusCircuit
  isEulerian := plusCircuit_isEulerian

-- Shortcutting skips the second visit of `0`.
example : plusRun.circuit.support = [0, 1, 2, 0, 3, 4, 0] := rfl

example : plusRun.tour = [0, 1, 2, 3, 4] := by decide

example : tourCost cost plusRun.tour = 8 := by decide

-- Tours of the five points cost different amounts: `0, 3, 2, 1, 4` costs `8`, and
-- `0, 2, 3, 1, 4` costs `10`.
example : tourCost cost [0, 3, 2, 1, 4] = 8 ∧ tourCost cost [0, 2, 3, 1, 4] = 10 := by decide

example : IsTour (List.finRange 5) plusRun.tour :=
  (ChristofidesRun.three_halves_approx cost_symm cost_triangle plusRun).1

example : 2 • tourCost cost plusRun.tour ≤ 3 • tourCost cost [0, 2, 3, 1, 4] :=
  (ChristofidesRun.three_halves_approx cost_symm cost_triangle plusRun).2 _ (by
    unfold IsTour
    decide)

/-! ### Two points: parallel edges -/

/-- Two points at distance `3`. -/
private def cost₂ (x y : Fin 2) : ℕ := if x = y then 0 else 3

private theorem cost₂_symm : ∀ x y, cost₂ x y = cost₂ y x := by decide

private theorem cost₂_triangle : ∀ x y z, cost₂ x z ≤ cost₂ x y + cost₂ y z := by decide

private theorem edge_isMinSpanning :
    IsMinSpanning cost₂ [0, 1] 0 (.cons 1 .nil .nil) :=
  isMinSpanning_of_weight_eq (c := 3) (by decide) (by unfold IsSpanning; decide) (by decide)

private theorem edge_odd :
    oddDegreeVertices 0 (.cons 1 .nil .nil) edge_isMinSpanning.nodup = {0, 1} := by
  ext v
  simp only [oddDegreeVertices, Finset.mem_filter, List.mem_toFinset]
  rw [← @filter_inc_card _ _ (treeMultigraph 0 (.cons 1 .nil .nil) edge_isMinSpanning.nodup) _ v
    fun i => Sym2.Mem.decidable v (((Forest.cons 1 .nil .nil).edges 0).get i)]
  revert v
  decide

/-- The perfect matching `{0, 1}`. -/
private noncomputable def edgeMatching :
    PerfectMatchingOn (oddDegreeVertices 0 (.cons 1 .nil .nil) edge_isMinSpanning.nodup) :=
  mkMatching {0} (by rw [edge_odd]; decide) (fun _ => 1) (fun _ => 0) (by rw [edge_odd]; decide)
    (by rw [edge_odd]; decide) (by decide) (by rw [edge_odd]; decide)

-- The tree edge and the matching pair are two parallel edges of `T ⊎ M`.
example :
    (christofidesMultigraph 0 _ _ edgeMatching).ends (Sum.inl ⟨0, by decide⟩) =
      (christofidesMultigraph 0 _ _ edgeMatching).ends (Sum.inr ⟨0, by decide⟩) := rfl

/-- The run on two points: the circuit goes from `0` to `1` along the tree edge and back along
the matching pair. -/
private noncomputable def edgeRun : ChristofidesRun cost₂ [0, 1] where
  root := 0
  forest := .cons 1 .nil .nil
  isMinSpanning := edge_isMinSpanning
  matching := edgeMatching
  matching_le M' := by
    have hd : ∀ x ∈ oddDegreeVertices 0 (.cons 1 .nil .nil) edge_isMinSpanning.nodup,
        ∀ y ∈ oddDegreeVertices 0 (.cons 1 .nil .nil) edge_isMinSpanning.nodup,
        x ≠ y → cost₂ x y = ![1, 2] x + ![1, 2] y := by
      rw [edge_odd]
      decide
    rw [weight_eq_sum hd, weight_eq_sum hd]
  start := 0
  start_mem := by decide
  circuit :=
    cons (v := 1) (Sum.inl ⟨0, by decide⟩) rfl <|
    cons (v := 0) (Sum.inr ⟨0, by decide⟩) Sym2.eq_swap <|
    nil 0
  isEulerian := ⟨by unfold IsTrail; decide, by decide⟩

example : edgeRun.tour = [0, 1] := by decide

example : tourCost cost₂ edgeRun.tour = 6 := by decide

example : 2 • tourCost cost₂ edgeRun.tour ≤ 3 • tourCost cost₂ [1, 0] :=
  (ChristofidesRun.three_halves_approx cost₂_symm cost₂_triangle edgeRun).2 _ (by
    unfold IsTour
    decide)

/-! ### One point -/

/-- One point `v` with `d(v, v) = 1`: symmetric, and the triangle inequality holds. -/
private def cost₁ (_ _ : Fin 1) : ℕ := 1

private theorem point_isMinSpanning : IsMinSpanning cost₁ [0] 0 .nil :=
  isMinSpanning_of_weight_eq (c := 1) (by decide) (by unfold IsSpanning; decide) rfl

private theorem point_odd : oddDegreeVertices 0 .nil point_isMinSpanning.nodup = ∅ := by
  ext v
  simp only [oddDegreeVertices, Finset.mem_filter, List.mem_toFinset]
  rw [← @filter_inc_card _ _ (treeMultigraph 0 .nil point_isMinSpanning.nodup) _ v
    fun i => Sym2.Mem.decidable v (((Forest.nil : Forest (Fin 1)).edges 0).get i)]
  revert v
  decide

/-- The run on one point: no edges, and the circuit is the empty walk at the point. -/
private noncomputable def pointRun : ChristofidesRun cost₁ [0] where
  root := 0
  forest := .nil
  isMinSpanning := point_isMinSpanning
  matching := mkMatching ∅ (Finset.empty_subset _) id id (by simp) (by rw [point_odd]; simp)
    (by simp) (by rw [point_odd]; simp)
  matching_le M' := by
    have hd : ∀ x ∈ oddDegreeVertices 0 .nil point_isMinSpanning.nodup,
        ∀ y ∈ oddDegreeVertices 0 .nil point_isMinSpanning.nodup,
        x ≠ y → cost₁ x y = 0 + 0 := by
      rw [point_odd]
      simp
    rw [weight_eq_sum (w := fun _ => 0) hd, weight_eq_sum (w := fun _ => 0) hd]
  start := 0
  start_mem := by decide
  circuit := nil 0
  isEulerian := ⟨by unfold IsTrail; decide, by decide⟩

example : pointRun.tour = [0] := by decide

-- The tour `(v)` costs `d(v, v) = 1`, and so does the only tour of `[v]`: `2 ≤ 3`.
example : 2 • tourCost cost₁ pointRun.tour ≤ 3 • tourCost cost₁ [0] :=
  (ChristofidesRun.three_halves_approx (by decide) (by decide) pointRun).2 _ (by
    unfold IsTour
    decide)

end Cslib.Algorithms.Lean.MetricTSP
