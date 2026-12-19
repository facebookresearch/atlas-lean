/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.FirmlyNonexpansive
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Mul

/-!
# Tests for firmly nonexpansive and averaged operators

* `x ↦ x / 2 + 3` on `[0, 1] ⊆ ℝ` is firmly nonexpansive, although its values leave `[0, 1]`:
  the operators are maps `D → H`, not self-maps of `D`.
* `x ↦ -x` on `[-1, 1]` is `1`-averaged (it is nonexpansive) but neither firmly nonexpansive
  nor `1 / 2`-averaged; so is the rotation `z ↦ i z` of `ℂ`, a real inner product space of
  dimension `2`.
* `x ↦ x / 2` on `[-1, 1]` is `1 / 4`-averaged, with the nonexpansive operator `x ↦ -x`.
* No operator is `0`-averaged or `2`-averaged. On the empty set every operator is firmly
  nonexpansive and `α`-averaged for each `α ∈ (0, 1]`, and on a singleton every operator is
  firmly nonexpansive. The identity is firmly nonexpansive.
* The projection onto `[0, 1]` is firmly nonexpansive on `ℝ`. For `f(x) = x ^ 2 / 2` (`L = 1`),
  the gradient step with the interior step `h = 1 / 2`, `x ↦ x / 2`, is `1 / 4`-averaged; the one
  with `h = 1`, `x ↦ 0`, is `1 / 2`-averaged, hence firmly nonexpansive; and the one with
  `h = 2`, `x ↦ -x`, is `1`-averaged.
-/

open scoped InnerProductSpace NNReal
open MathlibExt.Analysis.Convex.FirmlyNonexpansive
open MathlibExt.Analysis.InnerProductSpace.ConvexProjection

namespace MathlibExtTest.Analysis.Convex.FirmlyNonexpansiveTests

/-! ### A map that leaves its domain -/

/-- `x ↦ x / 2 + 3` on `[0, 1]`. -/
private noncomputable def halfShift : Set.Icc (0 : ℝ) 1 → ℝ := fun x => (x : ℝ) / 2 + 3

/-- `halfShift` sends `0` outside `[0, 1]`. -/
example : halfShift ⟨0, by norm_num⟩ ∉ Set.Icc (0 : ℝ) 1 := by
  norm_num [halfShift]

/-- `halfShift` is firmly nonexpansive: `((x - y) / 2) ^ 2 ≤ (x - y) ^ 2 / 2`. -/
example : IsFirmlyNonexpansive halfShift := by
  intro x y
  have hdiff : halfShift x - halfShift y = ((x : ℝ) - y) / 2 := by
    simp only [halfShift]
    ring
  rw [hdiff, Real.norm_eq_abs, sq_abs, Real.inner_apply]
  nlinarith [sq_nonneg ((x : ℝ) - y)]

/-! ### `x ↦ -x` on `[-1, 1]` -/

/-- `x ↦ -x` on `[-1, 1]`. -/
private def negIcc : Set.Icc (-1 : ℝ) 1 → ℝ := fun x => -(x : ℝ)

private theorem lipschitzWith_negIcc : LipschitzWith 1 negIcc := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp [negIcc, Subtype.dist_eq, dist_neg_neg]

/-- `x ↦ -x` is not firmly nonexpansive: at `x = 1`, `y = -1`, `‖-2‖ ^ 2 = 4 > ⟪-2, 2⟫ = -4`. -/
private theorem not_isFirmlyNonexpansive_negIcc : ¬ IsFirmlyNonexpansive negIcc := by
  intro h
  have h1 := h ⟨1, by norm_num⟩ ⟨-1, by norm_num⟩
  simp only [negIcc, Real.inner_apply] at h1
  norm_num at h1

/-- `x ↦ -x` is `1`-averaged, since it is nonexpansive. -/
example : IsAveraged 1 negIcc :=
  (isAveraged_one_iff_lipschitzWith_one _).2 lipschitzWith_negIcc

/-- `x ↦ -x` is not `1 / 2`-averaged, since it is not firmly nonexpansive. -/
example : ¬ IsAveraged (1 / 2) negIcc := fun h =>
  not_isFirmlyNonexpansive_negIcc ((isFirmlyNonexpansive_iff_isAveraged_one_half _).2 h)

/-- `x ↦ -x` violates the `1 / 2`-averagedness inequality with cleared denominators at
`x = 1`, `y = -1`. -/
example : ¬ ∀ x y : Set.Icc (-1 : ℝ) 1,
    ‖negIcc x - negIcc y‖ ^ 2 - 2 * (1 - 1 / 2) * ⟪negIcc x - negIcc y, (x : ℝ) - y⟫_ℝ +
      (1 - 2 * (1 / 2)) * ‖(x : ℝ) - y‖ ^ 2 ≤ 0 := fun h =>
  not_isFirmlyNonexpansive_negIcc ((isFirmlyNonexpansive_iff_isAveraged_one_half _).2
    ((isAveraged_iff_norm_sub_sq_sub_inner_add_nonpos ⟨by norm_num, by norm_num⟩ _).2 h))

/-! ### A rotation of the plane -/

/-- The rotation `z ↦ i z` of `ℂ`, a real inner product space of dimension `2`. -/
private noncomputable def rotI : ↥(Set.univ : Set ℂ) → ℂ := fun z => Complex.I * (z : ℂ)

/-- The rotation is `1`-averaged, since it is an isometry. -/
example : IsAveraged 1 rotI := by
  rw [isAveraged_one_iff_lipschitzWith_one]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp [rotI, Subtype.dist_eq, dist_eq_norm, ← mul_sub]

/-- The rotation is not firmly nonexpansive: at `x = 1`, `y = 0`, `‖i‖ ^ 2 = 1 > ⟪i, 1⟫ = 0`. -/
example : ¬ IsFirmlyNonexpansive rotI := by
  intro h
  have h1 := h ⟨1, trivial⟩ ⟨0, trivial⟩
  norm_num [rotI, Complex.inner] at h1

/-! ### A `1 / 4`-averaged operator -/

/-- `x ↦ x / 2 = (3 / 4) x + (1 / 4) (-x)` is `1 / 4`-averaged on `[-1, 1]`. -/
example : IsAveraged (1 / 4) (fun x : Set.Icc (-1 : ℝ) 1 => (x : ℝ) / 2) :=
  ⟨⟨by norm_num, by norm_num⟩, negIcc, lipschitzWith_negIcc, fun x => by
    simp only [negIcc, smul_eq_mul]
    ring⟩

/-! ### Boundary cases -/

/-- No operator is `0`-averaged. -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {D : Set H} (T : D → H) :
    ¬ IsAveraged 0 T := fun h => absurd h.1 (by norm_num)

/-- No operator is `2`-averaged. -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {D : Set H} (T : D → H) :
    ¬ IsAveraged 2 T := fun h => absurd h.1 (by norm_num)

/-- On the empty set every operator is firmly nonexpansive. -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : (∅ : Set H) → H) :
    IsFirmlyNonexpansive T := fun x => (Set.notMem_empty _ x.2).elim

/-- On the empty set every operator is `α`-averaged for each `α ∈ (0, 1]`. -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : (∅ : Set H) → H)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) : IsAveraged α T :=
  ⟨hα, T, LipschitzWith.of_dist_le_mul fun x => (Set.notMem_empty _ x.2).elim,
    fun x => (Set.notMem_empty _ x.2).elim⟩

/-- On a singleton every operator is firmly nonexpansive. -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a : H)
    (T : ({a} : Set H) → H) : IsFirmlyNonexpansive T := by
  intro x y
  obtain rfl : x = y := Subsingleton.elim x y
  simp

/-- The identity is firmly nonexpansive. -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (D : Set H) :
    IsFirmlyNonexpansive (fun x : D => (x : H)) := fun _ _ =>
  (real_inner_self_eq_norm_sq _).ge

/-! ### The two examples on `ℝ` -/

/-- The projection onto `[0, 1]` is firmly nonexpansive on `ℝ`. -/
example : IsFirmlyNonexpansive
    ((Set.univ : Set ℝ).domRestrict (convexProjection (Set.Icc (0 : ℝ) 1))) :=
  isFirmlyNonexpansive_domRestrict_convexProjection (Set.nonempty_Icc.mpr zero_le_one)
    isClosed_Icc (convex_Icc 0 1) _

private theorem gradient_half_sq : gradient (fun x : ℝ => x ^ 2 / 2) = id := by
  funext x
  have h : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
    have := (hasDerivAt_pow 2 x).div_const 2
    convert this using 1
    simp
  simpa using h.hasGradientAt.gradient

private theorem convexOn_half_sq : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2 / 2) := by
  have h := (Even.convexOn_pow (n := 2) even_two).smul (c := (1 / 2 : ℝ)) (by norm_num)
  convert h using 1
  funext x
  simp [div_eq_inv_mul]

/-- For `f(x) = x ^ 2 / 2` on `ℝ` (`L = 1`), the gradient step with `h = 1 / 2` is `x ↦ x / 2`. -/
example (x : ℝ) : x - (1 / 2 : ℝ) • gradient (fun x : ℝ => x ^ 2 / 2) x = x / 2 := by
  rw [gradient_half_sq, id, smul_eq_mul]
  ring

/-- For `f(x) = x ^ 2 / 2` on `ℝ` (`L = 1`) and the interior step `h = 1 / 2`, the gradient step
`x ↦ x / 2` is `1 / 4`-averaged. -/
example : IsAveraged (1 / 4) ((Set.univ : Set ℝ).domRestrict
    fun x => x - (1 / 2 : ℝ) • gradient (fun x : ℝ => x ^ 2 / 2) x) := by
  have h := isAveraged_domRestrict_sub_smul_gradient (L := 1) (h := 1 / 2) convexOn_half_sq
    (by fun_prop) (by rw [gradient_half_sq]; exact LipschitzWith.id) (by norm_num) (by norm_num)
    Set.univ
  rwa [show (1 / 2 : ℝ) * ((1 : ℝ≥0) : ℝ) / 2 = 1 / 4 by norm_num] at h

/-- For `f(x) = x ^ 2 / 2` on `ℝ` (`L = 1`) and the largest step `h = 2 / L = 2`, the gradient
step `x ↦ x - 2 ∇f(x) = -x` is `1`-averaged. -/
example : IsAveraged 1 ((Set.univ : Set ℝ).domRestrict
    fun x => x - (2 : ℝ) • gradient (fun x : ℝ => x ^ 2 / 2) x) := by
  have h := isAveraged_domRestrict_sub_smul_gradient (L := 1) convexOn_half_sq (by fun_prop)
    (by rw [gradient_half_sq]; exact LipschitzWith.id) two_pos (by norm_num) Set.univ
  rwa [show (2 : ℝ) * ((1 : ℝ≥0) : ℝ) / 2 = 1 by norm_num] at h

/-- For `f(x) = x ^ 2 / 2` on `ℝ` (`L = 1`) and the step `h = 1`, the gradient step
`x ↦ x - ∇f(x) = 0` is `1 / 2`-averaged, hence firmly nonexpansive. -/
example : IsFirmlyNonexpansive ((Set.univ : Set ℝ).domRestrict
    fun x => x - (1 : ℝ) • gradient (fun x : ℝ => x ^ 2 / 2) x) := by
  have h := isAveraged_domRestrict_sub_smul_gradient (L := 1) convexOn_half_sq (by fun_prop)
    (by rw [gradient_half_sq]; exact LipschitzWith.id) one_pos (by norm_num) Set.univ
  rw [show (1 : ℝ) * ((1 : ℝ≥0) : ℝ) / 2 = 1 / 2 by norm_num] at h
  exact (isFirmlyNonexpansive_iff_isAveraged_one_half _).2 h

end MathlibExtTest.Analysis.Convex.FirmlyNonexpansiveTests
