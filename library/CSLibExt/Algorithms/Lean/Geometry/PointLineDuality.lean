/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.LineArrangement
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Point–line duality

A point `(a, b)` represents the line `y = a*x - b`. Conversely the line `y = s*x + t`
represents the point `(s, -t)`. The two planes have the same coordinates, but a point and
its dual have different types: a dual line is an affine subspace, not a pair of coefficients.
Vertical lines are excluded; horizontal lines are not.

## Reference

Dan Halperin and Micha Sharir, *Arrangements*, §28.7, “Example: Minimum Area Triangle”,
p. 746 of the July 28, 2017 preliminary version for the third edition of the *Handbook of
Discrete and Computational Geometry*. The incidence, order, and intersection statements below
are consequences of the transform given there.

[D. M. Mount, *CMSC 754: Computational Geometry* (Lecture 6, “Properties of Point-Line
Duality”, p. 42)][mount2020cmsc754] uses the same transform and lists the order-reversing,
intersection-preserving and collinearity properties that
`reversesOrder_and_preservesIncidence` states.
-/

public section

namespace Cslib.Algorithms.Lean.Geometry

/-- An affine line is nonvertical when it contains two points with different abscissae. -/
abbrev NonverticalLine :=
  {L : AffineLine // ∃ p ∈ L.val, ∃ q ∈ L.val, p.1 ≠ q.1}

namespace NonverticalLine

private theorem finrank_line {p q : ℝ × ℝ} (h : p ≠ q) :
    Module.finrank ℝ line[ℝ, p, q].direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair_rev]
  exact finrank_span_singleton (vsub_ne_zero.mpr h.symm)

/-- The affine graph of `x ↦ s*x + t`, spanned by its points at abscissae zero and one. -/
noncomputable def graph (s t : ℝ) : NonverticalLine :=
  let p : ℝ × ℝ := (0, t)
  let q : ℝ × ℝ := (1, s + t)
  have hx : p.1 ≠ q.1 := zero_ne_one
  have hp := left_mem_affineSpan_pair ℝ p q
  have hq := right_mem_affineSpan_pair ℝ p q
  ⟨⟨line[ℝ, p, q], ⟨p, hp⟩, finrank_line (fun h ↦ hx (congrArg Prod.fst h))⟩,
    p, hp, q, hq, hx⟩

/-- Membership in the affine graph is exactly the slope–intercept equation. -/
@[simp] theorem mem_graph (s t : ℝ) (p : ℝ × ℝ) :
    p ∈ (graph s t).val.val ↔ p.2 = s * p.1 + t := by
  change p ∈ line[ℝ, ((0, t) : ℝ × ℝ), (1, s + t)] ↔ _
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  have eval (r : ℝ) : AffineMap.lineMap ((0, t) : ℝ × ℝ) (1, s + t) r = (r, s * r + t) := by
    ext <;> simp [AffineMap.lineMap_apply_module', mul_comm]
  simp_rw [eval]
  exact ⟨fun ⟨_, eq⟩ ↦ eq ▸ rfl, fun h ↦ ⟨p.1, Prod.ext rfl h.symm⟩⟩

private theorem span_eq_line {L : AffineLine} {p q : ℝ × ℝ}
    (hp : p ∈ L.val) (hq : q ∈ L.val) (hne : p ≠ q) : line[ℝ, p, q] = L.val := by
  have hle := affineSpan_pair_le_of_mem_of_mem hp hq (k := ℝ)
  let : FiniteDimensional ℝ L.val.direction := .of_finrank_eq_succ L.property.2
  apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le _
    ⟨p, left_mem_affineSpan_pair ℝ p q⟩ hle
  exact Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    ((finrank_line hne).trans L.property.2.symm)

/-- Points with different abscissae determine a unique nonvertical line. -/
theorem existsUnique_join (p q : ℝ × ℝ) (hx : p.1 ≠ q.1) :
    ∃! L : NonverticalLine, p ∈ L.val.val ∧ q ∈ L.val.val := by
  have hne : p ≠ q := fun e ↦ hx (congrArg Prod.fst e)
  have hp := left_mem_affineSpan_pair ℝ p q
  have hq := right_mem_affineSpan_pair ℝ p q
  let L : NonverticalLine :=
    ⟨⟨line[ℝ, p, q], ⟨p, hp⟩, finrank_line hne⟩, p, hp, q, hq, hx⟩
  exact ⟨L, ⟨hp, hq⟩, fun _ ⟨hp', hq'⟩ ↦
    Subtype.ext (Subtype.ext (span_eq_line hp' hq' hne).symm)⟩

private theorem graph_surjective :
    Function.Surjective (fun p : ℝ × ℝ ↦ graph p.1 (-p.2)) := by
  intro L
  obtain ⟨p, hp, q, hq, hx⟩ := L.property
  let s := (q.2 - p.2) / (q.1 - p.1)
  let b := s * p.1 - p.2
  have h : s * (q.1 - p.1) = q.2 - p.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr hx.symm)
  refine ⟨(s, b), (existsUnique_join p q hx).unique ⟨?_, ?_⟩ ⟨hp, hq⟩⟩
  · apply (mem_graph ..).2
    dsimp [b]
    ring
  · apply (mem_graph ..).2
    dsimp [b]
    linarith only [h]

private theorem graph_injective :
    Function.Injective (fun p : ℝ × ℝ ↦ graph p.1 (-p.2)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ (h : graph a (-b) = graph c (-d))
  have he (x : ℝ) : a * x + -b = c * x + -d := by
    apply (mem_graph c (-d) (x, a * x + -b)).1
    rw [← h]
    exact (mem_graph ..).2 rfl
  have h₀ := he 0
  have h₁ := he 1
  exact Prod.ext (by linarith only [h₀, h₁]) (by linarith only [h₀])

end NonverticalLine

/-- **Point–line duality.** The point `(a,b)` is dual to the nonvertical affine line
`y = a*x - b`; the line `y = s*x + t` is dual to `(s,-t)`. The two assignments are inverse. -/
noncomputable def pointLineDuality : (ℝ × ℝ) ≃ NonverticalLine :=
  Equiv.ofBijective (fun p ↦ NonverticalLine.graph p.1 (-p.2))
    ⟨NonverticalLine.graph_injective, NonverticalLine.graph_surjective⟩

namespace PointLineDuality

open NonverticalLine

/-- The ordinate on the dual of `p` is `p.1*x - p.2`. -/
@[simp] theorem mem_dual (p q : ℝ × ℝ) :
    q ∈ (pointLineDuality p).val.val ↔ q.2 = p.1 * q.1 - p.2 := by
  change q ∈ (graph p.1 (-p.2)).val.val ↔ _
  simpa only [sub_eq_add_neg] using mem_graph p.1 (-p.2) q

/-- Reading an affine equation in the inverse direction negates its intercept. -/
@[simp] theorem dualPoint_graph (s t : ℝ) : pointLineDuality.symm (graph s t) = (s, -t) := by
  apply pointLineDuality.injective
  rw [Equiv.apply_symm_apply]
  change graph s t = graph s (- -t)
  rw [neg_neg]

/-- Incidence reverses the roles of points and nonvertical lines. -/
theorem incidence (p : ℝ × ℝ) (L : NonverticalLine) :
    p ∈ L.val.val ↔ pointLineDuality.symm L ∈ (pointLineDuality p).val.val := by
  obtain ⟨q, rfl⟩ := pointLineDuality.surjective L
  rw [Equiv.symm_apply_apply, mem_dual, mem_dual]
  constructor <;> intro h <;> linarith only [h]

/-- Signed vertical displacement from a line at the point's abscissa: positive above,
negative below, and zero on the line. This is not perpendicular distance. -/
noncomputable def verticalResidual (p : ℝ × ℝ) (L : NonverticalLine) : ℝ :=
  p.2 - ((pointLineDuality.symm L).1 * p.1 - (pointLineDuality.symm L).2)

/-- On `y = s*x + t` the displacement subtracts the actual ordinate at `p.1`. -/
@[simp] theorem verticalResidual_graph (p : ℝ × ℝ) (s t : ℝ) :
    verticalResidual p (graph s t) = p.2 - (s * p.1 + t) := by
  simp [verticalResidual]

/-- Duality preserves the signed displacement itself, hence both strict vertical orders. -/
theorem verticalResidual_duality (p : ℝ × ℝ) (L : NonverticalLine) :
    verticalResidual p L = verticalResidual (pointLineDuality.symm L) (pointLineDuality p) := by
  simp only [verticalResidual, Equiv.symm_apply_apply]
  ring

private theorem graph_direction (s t : ℝ) :
    (graph s t).val.val.direction = Submodule.span ℝ {((1, s) : ℝ × ℝ)} := by
  change line[ℝ, ((0, t) : ℝ × ℝ), (1, s + t)].direction = _
  rw [direction_affineSpan, vectorSpan_pair_rev]
  congr 2
  ext <;> simp [vsub_eq_sub]

/-- Two nonvertical lines are parallel exactly when their dual points have equal abscissae. -/
theorem parallel_iff (L M : NonverticalLine) :
    L.val.val.Parallel M.val.val ↔ (pointLineDuality.symm L).1 = (pointLineDuality.symm M).1 := by
  obtain ⟨p, rfl⟩ := pointLineDuality.surjective L
  obtain ⟨q, rfl⟩ := pointLineDuality.surjective M
  simp only [Equiv.symm_apply_apply]
  change (graph p.1 (-p.2)).val.val.Parallel (graph q.1 (-q.2)).val.val ↔ _
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot, graph_direction,
    graph_direction]
  have nb (N : NonverticalLine) : N.val.val ≠ ⊥ :=
    (AffineSubspace.nonempty_iff_ne_bot _).mp N.val.property.1
  simp only [nb, iff_self, and_true]
  constructor
  · intro h
    have hv := Submodule.mem_span_singleton_self (R := ℝ) ((1, p.1) : ℝ × ℝ)
    rw [h, Submodule.mem_span_singleton] at hv
    obtain ⟨r, hr⟩ := hv
    have hr₁ : r = 1 := by simpa using congrArg Prod.fst hr
    simpa [hr₁] using (congrArg Prod.snd hr).symm
  · intro h
    rw [h]

/-- Two nonparallel nonvertical affine lines have exactly one finite intersection. In the dual
plane this is uniqueness of the join of two points with different abscissae. -/
theorem existsUnique_intersection (L M : NonverticalLine) (h : ¬ L.val.val.Parallel M.val.val) :
    ∃! p : ℝ × ℝ, p ∈ L.val.val ∧ p ∈ M.val.val := by
  obtain ⟨J, ⟨hL, hM⟩, unique⟩ := existsUnique_join _ _ ((parallel_iff L M).not.mp h)
  refine ⟨pointLineDuality.symm J, ⟨(incidence ..).2 ?_, (incidence ..).2 ?_⟩, ?_⟩
  · simpa only [Equiv.apply_symm_apply] using hL
  · simpa only [Equiv.apply_symm_apply] using hM
  · rintro p ⟨hpL, hpM⟩
    exact pointLineDuality.eq_symm_apply.mpr
      (unique _ ⟨(incidence ..).1 hpL, (incidence ..).1 hpM⟩)

/-- An intersection dualizes to the actual affine span of both dual points. Nonparallelism
ensures the two points differ, so this span really is their joining line. -/
theorem intersection_iff_dual_eq_span (L M : NonverticalLine) (h : ¬ L.val.val.Parallel M.val.val)
    (p : ℝ × ℝ) : p ∈ L.val.val ∧ p ∈ M.val.val ↔
      (pointLineDuality p).val.val = line[ℝ, pointLineDuality.symm L, pointLineDuality.symm M] := by
  rw [incidence p L, incidence p M]
  constructor
  · rintro ⟨hp, hq⟩
    have hx := (parallel_iff L M).not.mp h
    exact (span_eq_line hp hq (fun e ↦ hx (congrArg Prod.fst e))).symm
  · intro e
    rw [e]
    exact ⟨left_mem_affineSpan_pair .., right_mem_affineSpan_pair ..⟩

/-- **Point–line duality reverses order and preserves incidence.** Write `p*` for the dual line
`pointLineDuality p` of a point `p`, and `ℓ*` for the dual point `pointLineDuality.symm ℓ` of a
nonvertical line `ℓ`. Say that a point `r` lies above (below) a nonvertical line `m` when some
point of `m` with abscissa `r.1` has ordinate less (greater) than `r.2`.

1. For every point `p` and nonvertical line `ℓ`: `p` lies above `ℓ` if and only if `ℓ*` lies
   above `p*` (the line `p*` passes below the point `ℓ*`); `p` lies on `ℓ` if and only if `p*`
   passes through `ℓ*`; and `p` lies below `ℓ` if and only if `ℓ*` lies below `p*`.
2. For the lines `graph s₁ t₁` and `graph s₂ t₂`, that is `y = s₁x + t₁` and `y = s₂x + t₂`,
   with distinct slopes `s₁ ≠ s₂`, and every point `p`: `p` is the unique common point of the
   two lines if and only if `p*` passes through both of their dual points.
3. For every three points `p₁`, `p₂`, `p₃`, not necessarily distinct: some nonvertical line
   contains all three if and only if some point lies on all three dual lines.

Source: [D. M. Mount, *CMSC 754: Computational Geometry* (Lecture 6, “Properties of
Point-Line Duality”, p. 42)][mount2020cmsc754], for the three properties: order reversing
(clause 1), intersection preserving (clause 2) and collinearity and coincidence (clause 3), with
the same transform. The hypothesis `s₁ ≠ s₂` follows the table of primal and dual relations on
p. 41 of the same notes, which pairs nonparallel lines meeting in a point with two points joining
to form a line. The restriction of clause 3 to a nonvertical common line is this statement's
convention: the notes leave vertical lines aside (p. 41). The proof is derived here. -/
theorem reversesOrder_and_preservesIncidence :
    (∀ (p : ℝ × ℝ) (ℓ : NonverticalLine),
      ((∃ q ∈ ℓ.val.val, q.1 = p.1 ∧ q.2 < p.2) ↔
        ∃ q ∈ (pointLineDuality p).val.val,
          q.1 = (pointLineDuality.symm ℓ).1 ∧ q.2 < (pointLineDuality.symm ℓ).2) ∧
      (p ∈ ℓ.val.val ↔ pointLineDuality.symm ℓ ∈ (pointLineDuality p).val.val) ∧
      ((∃ q ∈ ℓ.val.val, q.1 = p.1 ∧ p.2 < q.2) ↔
        ∃ q ∈ (pointLineDuality p).val.val,
          q.1 = (pointLineDuality.symm ℓ).1 ∧ (pointLineDuality.symm ℓ).2 < q.2)) ∧
    (∀ s₁ t₁ s₂ t₂ : ℝ, s₁ ≠ s₂ → ∀ p : ℝ × ℝ,
      ((∀ q : ℝ × ℝ, q ∈ (graph s₁ t₁).val.val ∧ q ∈ (graph s₂ t₂).val.val ↔ q = p) ↔
        pointLineDuality.symm (graph s₁ t₁) ∈ (pointLineDuality p).val.val ∧
          pointLineDuality.symm (graph s₂ t₂) ∈ (pointLineDuality p).val.val)) ∧
    (∀ p₁ p₂ p₃ : ℝ × ℝ,
      (∃ ℓ : NonverticalLine, p₁ ∈ ℓ.val.val ∧ p₂ ∈ ℓ.val.val ∧ p₃ ∈ ℓ.val.val) ↔
        ∃ q : ℝ × ℝ, q ∈ (pointLineDuality p₁).val.val ∧ q ∈ (pointLineDuality p₂).val.val ∧
          q ∈ (pointLineDuality p₃).val.val) := by
  have under (r : ℝ × ℝ) (x y : ℝ) :
      (∃ q ∈ (pointLineDuality r).val.val, q.1 = x ∧ q.2 < y) ↔ r.1 * x - r.2 < y := by
    constructor
    · rintro ⟨q, hq, rfl, hlt⟩
      rw [mem_dual] at hq
      linarith only [hq, hlt]
    · intro h
      exact ⟨(x, r.1 * x - r.2), (mem_dual ..).2 rfl, rfl, h⟩
  have over (r : ℝ × ℝ) (x y : ℝ) :
      (∃ q ∈ (pointLineDuality r).val.val, q.1 = x ∧ y < q.2) ↔ y < r.1 * x - r.2 := by
    constructor
    · rintro ⟨q, hq, rfl, hlt⟩
      rw [mem_dual] at hq
      linarith only [hq, hlt]
    · intro h
      exact ⟨(x, r.1 * x - r.2), (mem_dual ..).2 rfl, rfl, h⟩
  refine ⟨fun p ℓ ↦ ?_, fun s₁ t₁ s₂ t₂ hs p ↦ ?_, fun p₁ p₂ p₃ ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := pointLineDuality.surjective ℓ
    rw [Equiv.symm_apply_apply, under, under, over, over]
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_comm p.1 r.1]
      constructor <;> intro h <;> linarith only [h]
    · simpa only [Equiv.symm_apply_apply] using incidence p (pointLineDuality r)
    · rw [mul_comm p.1 r.1]
      constructor <;> intro h <;> linarith only [h]
  · simp only [dualPoint_graph, mem_dual, mem_graph]
    constructor
    · intro h
      obtain ⟨h₁, h₂⟩ := (h p).2 rfl
      constructor <;> linarith only [h₁, h₂]
    · rintro ⟨h₁, h₂⟩ q
      constructor
      · rintro ⟨e₁, e₂⟩
        have hx : q.1 = p.1 := by
          have hm : (s₁ - s₂) * (q.1 - p.1) = 0 := by linarith only [h₁, h₂, e₁, e₂]
          rcases mul_eq_zero.mp hm with h | h
          · exact absurd (sub_eq_zero.mp h) hs
          · exact sub_eq_zero.mp h
        exact Prod.ext hx (by rw [e₁, hx]; linarith only [h₁])
      · rintro rfl
        constructor <;> linarith only [h₁, h₂]
  · constructor
    · rintro ⟨ℓ, h₁, h₂, h₃⟩
      exact ⟨pointLineDuality.symm ℓ, (incidence ..).1 h₁, (incidence ..).1 h₂,
        (incidence ..).1 h₃⟩
    · rintro ⟨q, h₁, h₂, h₃⟩
      refine ⟨pointLineDuality q, (incidence ..).2 ?_, (incidence ..).2 ?_, (incidence ..).2 ?_⟩
      · rwa [Equiv.symm_apply_apply]
      · rwa [Equiv.symm_apply_apply]
      · rwa [Equiv.symm_apply_apply]

end PointLineDuality

end Cslib.Algorithms.Lean.Geometry
