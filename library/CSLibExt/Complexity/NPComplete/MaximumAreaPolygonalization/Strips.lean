/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Pairs
import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.Fan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two sides of a chain of quadrilaterals

An oriented pair consists of one point on each side of the chain. Each
successive pair must lie strictly to the left of its predecessor's axis,
with the predecessor to the right of its axis. The two new edges then
stay apart, and a common axis separates consecutive quadrilaterals.
For nonadjacent links we require a separate disjointness condition.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Boundary

local notation "V" => ℝ × ℝ
local notation "D" => (ℝ × ℝ) × (ℝ × ℝ)

variable {p q r e f : D} {ps : List (D)} {a b x y : V}

/-- The two points of `q` lie strictly to the left of the directed line
through `p`. -/
def Ahead (p q : D) := 0 < turn p.1 p.2 q.1 ∧ 0 < turn p.1 p.2 q.2

/-- Successive pairs with both points of each pair strictly on the required
side of the other pair's axis. -/
def Link (p q : D) := Ahead p q ∧ Ahead q.swap p

/-- The two edges of the strip joining `p` to `q`, both in boundary order. -/
def sides (p q : D) := [(p.1, q.1), (q.2, p.2)]

/-- Two edges have disjoint closed segments. -/
def Apart (e f : D) := Disjoint (segment ℝ e.1 e.2) (segment ℝ f.1 f.2)

/-- Both sides of a link are disjoint from every edge of the later
path, starting at `r` and ending at its mate on the way back. -/
def Remote (p q r : D) (ps : List (D)) :=
  ∀ e ∈ sides p q, ∀ f ∈ path r.1 (rails ps) r.2, Apart e f

/-- Successive pairs satisfy the two strict side tests, and each link
avoids the part of the remaining path beyond the next link. -/
def Strips (p : D) : List (D) → Prop
  | [] => True
  | q :: qs => Link p q ∧ Strips q qs ∧
    ∀ r rs, qs = r :: rs → Remote p q r rs

private theorem flip_side (x y z : V) : turn y x z = -turn x y z :=
  MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung.ori'_swap x y z

private theorem flat (x y : V) : turn x y x = 0 ∧ turn x y y = 0 :=
  ⟨turn_on_segment (left_mem_segment ℝ x y), turn_on_segment (right_mem_segment ℝ x y)⟩

private theorem link_signs (h : Link p q) :
    turn p.1 q.1 p.2 < 0 ∧ turn q.1 q.2 p.2 < 0 ∧
      turn p.1 q.2 p.2 < 0 ∧ turn p.1 q.1 q.2 < 0 := by
  rcases h with ⟨⟨h₁, h₂⟩, h₃, h₄⟩
  simp only [Prod.fst_swap, Prod.snd_swap, flip_side q.1 q.2] at h₃ h₄
  rw [turn_swap p.1 q.1 p.2, turn_swap p.1 q.2 p.2, turn_cycle p.1 q.1 q.2]
  exact ⟨neg_neg_of_pos h₁, by linarith, neg_neg_of_pos h₂, by linarith⟩

private theorem opposite (h : Link p q) : Apart (p.1, q.1) (q.2, p.2) := by
  obtain ⟨h₁, _, _, h₂⟩ := link_signs h
  apply Set.disjoint_left.mpr
  rintro z hz ⟨u, v, hu, hv, huv, rfl⟩
  have he := turn_on_segment hz
  rw [turn_mix huv] at he
  rcases eq_or_lt_of_le hu with h' | h'
  · rw [← h', zero_add] at huv
    simp only [← h', zero_mul, zero_add, huv, one_mul] at he
    exact h₁.ne he
  exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h' h₂)
    (mul_nonpos_of_nonneg_of_nonpos hv h₁.le)).ne he

private theorem apart_fits (h : Apart e f) : Fits e f :=
  Or.inr (Or.inr (fun _ he hf => (Set.disjoint_left.mp h he hf).elim))

private theorem at_axis {z : V} (ha : turn x y a = 0) (hb : 0 < turn x y b)
    (hz : z ∈ segment ℝ a b) : z = a ∨ 0 < turn x y z := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
  rcases eq_or_lt_of_le hv with h | h
  · rw [← h, add_zero] at huv
    left
    simp [huv, ← h]
  right
  rw [turn_mix huv, ha, mul_zero, zero_add]
  exact mul_pos h hb

private theorem side_meet (h : Link p q) (he : e ∈ sides p q)
    {z : V} (hz : z ∈ segment ℝ e.1 e.2) :
    ((z = e.1 ∨ z = e.2) ∧ (z = p.1 ∨ z = p.2)) ∨ 0 < turn p.1 p.2 z := by
  simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact (at_axis (flat p.1 p.2).1 h.1.1 hz).imp_left fun h' => ⟨Or.inl h', Or.inl h'⟩
  · rw [segment_symm] at hz
    exact (at_axis (flat p.1 p.2).2 h.1.2 hz).imp_left fun h' => ⟨Or.inr h', Or.inr h'⟩

private theorem end_meet (h : Link p q) (he : e ∈ sides p q)
    {z : V} (hz : z ∈ segment ℝ e.1 e.2) :
    ((z = e.1 ∨ z = e.2) ∧ (z = q.1 ∨ z = q.2)) ∨ turn q.1 q.2 z < 0 := by
  have h' : Link q.swap p.swap := ⟨⟨h.2.2, h.2.1⟩, h.1.2, h.1.1⟩
  have he' : e ∈ sides q.swap p.swap := by simpa [sides, or_comm] using he
  have hr := side_meet h' he' hz
  simp only [Prod.fst_swap, Prod.snd_swap, flip_side q.1 q.2, neg_pos] at hr
  exact hr.imp_left fun hx => ⟨hx.1, hx.2.symm⟩

private theorem touch (h : Link p q) (he : e ∈ sides p q) : Fits e q := by
  right; right
  intro z hz hz'
  exact (end_meet h he hz).resolve_right (not_lt_of_ge (turn_on_segment hz').ge)

private theorem consecutive (h : Link p q) (h' : Link q r)
    (he : e ∈ sides p q) (hf : f ∈ sides q r) : Fits e f := by
  right; right
  intro z hz hz'
  rcases end_meet h he hz with ⟨he', hq⟩ | hn
  · have h₀ : turn q.1 q.2 z = 0 := hq.elim (fun h => h.symm ▸ (flat q.1 q.2).1)
      (fun h => h.symm ▸ (flat q.1 q.2).2)
    exact ⟨he', ((side_meet h' hf hz').resolve_right (not_lt_of_ge h₀.le)).1⟩
  rcases side_meet h' hf hz' with ⟨_, hq⟩ | hp
  · rcases hq with rfl | rfl <;> simp [(flat q.1 q.2).1, (flat q.1 q.2).2] at hn
  exact (hn.not_ge hp.le).elim

private theorem extend_path (p q : D) (ps : List (D)) :
    path p.1 (rails (q :: ps)) p.2 =
      (p.1, q.1) :: (path q.1 (rails ps) q.2 ++ [(q.2, p.2)]) := by
  rw [rails_cons, path, path_split, path]

private theorem fit_rest (h : Strips p (q :: ps)) (he : e ∈ sides p q)
    (hf : f ∈ path q.1 (rails ps) q.2) : Fits e f := by
  rw [Strips] at h
  cases ps with
  | nil =>
    have hh : f = q := List.mem_singleton.mp hf
    rw [hh]
    exact touch h.1 he
  | cons r rs =>
    rw [extend_path] at hf
    have h' := h.2.1
    rw [Strips] at h'
    by_cases hf' : f ∈ sides q r
    · exact consecutive h.1 h'.1 he hf'
    apply apart_fits
    apply h.2.2 r rs rfl e he f
    simp only [sides, List.mem_cons, List.mem_append, List.not_mem_nil] at hf' hf
    tauto

/-- The two rails of a strip chain together with the final pair edge form
a clear path between the initial endpoints. -/
theorem Strips.clear (h : Strips p ps) : Clear (path p.1 (rails ps) p.2) := by
  induction ps generalizing p with
  | nil =>
    intro e he f hf
    have he' : e = p := List.mem_singleton.mp he
    have hf' : f = p := List.mem_singleton.mp hf
    exact Or.inl (he'.trans hf'.symm)
  | cons q qs ih =>
    rw [extend_path]
    have h' := h
    rw [Strips] at h'
    have h₁ : Clear ((q.2, p.2) :: path q.1 (rails qs) q.2) :=
      (ih h'.2.1).cons (fun _ hf => fit_rest h (by simp [sides]) hf)
    have h₂ : Clear ((p.1, q.1) :: (q.2, p.2) :: path q.1 (rails qs) q.2) := by
      apply h₁.cons
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf'
      · exact apart_fits (opposite h'.1)
      exact fit_rest h (by simp [sides]) hf'
    apply h₂.subset
    intro f hf
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil] at hf ⊢
    tauto

/-- For a link the minimum cost equals the negated sum of the signed
twice areas of the two triangles split along the diagonal from `q.1` to `p.2`. -/
theorem Link.toll_eq (h : Link p q) :
    toll p q = -turn p.1 q.1 p.2 - turn q.1 q.2 p.2 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := link_signs h
  rw [toll, abs_of_neg h₁, abs_of_neg h₂, abs_of_neg h₃, abs_of_neg h₄, sub_eq_add_neg]
  apply min_eq_left
  simp only [turn_eq, term]
  exact le_of_eq (by ring)

/-- Closing a strip chain at its initial pair gives signed twice area
exactly the negative of the sum of link costs. -/
theorem Strips.area (h : Strips p ps) :
    total (edges (p.2 :: p.1 :: rails ps)) = -cost p ps := by
  induction ps generalizing p with
  | nil =>
    simp [rails, edges_cons, path, total, term, cost]
    ring
  | cons q qs ih =>
    rw [Strips] at h
    have hh := ih h.2.1
    rw [edges_cons, path, extend_path, cost, h.1.toll_eq]
    rw [edges_cons, path] at hh
    simp only [total, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
      List.map_nil, List.sum_nil] at hh ⊢
    simp only [turn_eq, term] at *
    linarith only [hh]

open FlipDistancePointSetTriangulation.Internal.Geometry (segment_eq_segment) in
private theorem one_side {a b : V} (he : Ahead (a, b) e) {z : V}
    (hz : z ∈ segment ℝ e.1 e.2) : 0 < turn a b z := by
  rw [← segment_eq_segment] at hz
  exact SimpleGraph.PlanarGrid.side hz he.1 he.2

/-- A line placing the two endpoint pairs strictly on opposite sides
separates their closed segments. -/
theorem separated_segments (he : Ahead p e) (hf : Ahead p.swap f) : Apart e f := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have h := one_side (a := p.1) (b := p.2) he hz
  have h' := one_side (a := p.2) (b := p.1) hf hz'
  rw [flip_side] at h'
  linarith

/-- The two rails use exactly the endpoints of the listed pairs, with multiplicity. -/
theorem rails_perm (ps : List (D)) :
    (rails ps).Perm (ps.flatMap fun p => [p.1, p.2]) := by
  induction ps with
  | nil => exact List.Perm.refl _
  | cons p ps ih =>
    rw [rails_cons, List.flatMap_cons]
    exact .cons _ (List.perm_middle.trans (.cons _ (by simpa using ih)))

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Boundary
