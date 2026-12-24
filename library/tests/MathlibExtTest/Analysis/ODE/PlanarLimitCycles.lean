/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Analysis.ODE.PlanarLimitCycles
import MathlibExt.Analysis.ODE.ScalarAutonomous
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for limit cycles of planar vector fields

* The zero vector field has no limit cycle in any domain, and no curve is a limit cycle of any
  field in the empty domain.
* The empty set is not an oval of any set.
* Every subset of the plane lies in the zero set of the zero polynomial.
* The circle of radius `1` about `(2, 2)` lies in the open positive quadrant and is an oval of the
  zero set of `(x - 2)² + (y - 2)² - 1`.
* For the field `(x (x² + y² - 1)² - y, y (x² + y² - 1)² + x)`, no open set containing the unit
  circle has, at each of its points, a solution for `t ≥ 0` starting there, and the curve
  `t ↦ (cos t, sin t)` is not a stable limit cycle of this field in `ℝ × ℝ`.
-/

open Set MvPolynomial MathlibExt.Analysis.ODE.PlanarLimitCycles Real
open scoped ContDiff

namespace MathlibExtTest.Analysis.ODE.PlanarLimitCycles

/-- `IsLimitCycle`: no curve is a limit cycle of any vector field in the empty domain. -/
example (F : ℝ × ℝ → ℝ × ℝ) (γ : ℝ → ℝ × ℝ) : ¬ IsLimitCycle F ∅ γ := by
  rintro ⟨⟨-, hD, -⟩, -⟩
  exact notMem_empty _ (hD 0)

/-- `IsOval`: the empty set is not an oval of any set $Z \subseteq \mathbb{R}^2$. -/
example (Z : Set (ℝ × ℝ)) : ¬ IsOval Z ∅ := by
  rintro ⟨-, φ, -, -, -, -, hφ⟩
  exact (range_nonempty φ).ne_empty hφ

/-- The zero polynomial: every set $S \subseteq \mathbb{R}^2$ lies in its zero set. -/
example (S : Set (ℝ × ℝ)) :
    S ⊆ {q : ℝ × ℝ | eval ![q.1, q.2] (0 : MvPolynomial (Fin 2) ℝ) = 0} :=
  fun _ _ => map_zero _

/-- `IsLimitCycle`: the zero vector field has no limit cycle in any domain $D$. -/
example (D : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) : ¬ IsLimitCycle (fun _ => 0) D γ := by
  rintro ⟨⟨hγ, -, -, t, ht⟩, -⟩
  exact ht (is_const_of_deriv_eq_zero (fun s => (hγ s).differentiableAt) (fun s => (hγ s).deriv)
    t 0)

-- The polynomial `(x - 2)² + (y - 2)² - 1`.
private noncomputable def circlePoly : MvPolynomial (Fin 2) ℝ :=
  (X 0 - C 2) ^ 2 + (X 1 - C 2) ^ 2 - 1

-- The parametrization `s ↦ (2 + cos 2πs, 2 + sin 2πs)` of its zero set.
private noncomputable def circlePar (s : ℝ) : ℝ × ℝ :=
  (2 + cos (2 * π * s), 2 + sin (2 * π * s))

private theorem eval_circlePoly (p : ℝ × ℝ) :
    eval ![p.1, p.2] circlePoly = (p.1 - 2) ^ 2 + (p.2 - 2) ^ 2 - 1 := by
  simp [circlePoly]

private theorem range_circlePar :
    range circlePar = {p : ℝ × ℝ | eval ![p.1, p.2] circlePoly = 0} := by
  ext ⟨a, b⟩
  simp only [mem_range, mem_ofPred_eq, eval_circlePoly]
  constructor
  · rintro ⟨s, hs⟩
    simp only [circlePar, Prod.mk.injEq] at hs
    rw [← hs.1, ← hs.2]
    nlinarith [sin_sq_add_cos_sq (2 * π * s)]
  · intro h
    obtain ⟨z, hzdef⟩ : ∃ z : ℂ, z = ⟨a - 2, b - 2⟩ := ⟨_, rfl⟩
    have hz : ‖z‖ = 1 := by
      rw [hzdef, Complex.norm_def, Complex.normSq_mk,
        show (a - 2) * (a - 2) + (b - 2) * (b - 2) = 1 by nlinarith, sqrt_one]
    have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz
    refine ⟨Complex.arg z / (2 * π), ?_⟩
    have harg : 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z := by
      field_simp
    rw [circlePar, harg, Complex.cos_arg hz0, Complex.sin_arg, hz, div_one, div_one, hzdef]
    ext <;> simp

private theorem contDiff_circlePar : ContDiff ℝ ∞ circlePar :=
  (contDiff_const.add (contDiff_cos.comp (contDiff_const.mul contDiff_id))).prodMk
    (contDiff_const.add (contDiff_sin.comp (contDiff_const.mul contDiff_id)))

private theorem periodic_circlePar : Function.Periodic circlePar 1 := by
  intro s
  simp only [circlePar, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

private theorem injOn_circlePar : InjOn circlePar (Ico 0 1) := by
  intro s hs t ht hst
  simp only [circlePar, Prod.mk.injEq, add_right_inj] at hst
  have hexp : Complex.exp (↑(2 * π * s) * Complex.I) =
      Complex.exp (↑(2 * π * t) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hst.1, hst.2]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hn
  simp at him
  have hst' : s = t + n := by
    have hπ : 0 < π := pi_pos
    nlinarith
  have h1 : (n : ℝ) < 1 := by linarith [hs.2, ht.1]
  have h2 : (-1 : ℝ) < n := by linarith [hs.1, ht.2]
  have hn0 : n = 0 := by
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    omega
  simp [hst', hn0]

private theorem hasDerivAt_circlePar (s : ℝ) :
    HasDerivAt circlePar (-sin (2 * π * s) * (2 * π), cos (2 * π * s) * (2 * π)) s := by
  have h : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * π)
  exact (h.cos.const_add 2).prodMk (h.sin.const_add 2)

/-- `IsOval`: the circle of radius `1` about `(2, 2)` is an oval of the zero set of
`(x - 2)² + (y - 2)² - 1`, and it lies in the open positive quadrant. -/
example : IsOval {p : ℝ × ℝ | eval ![p.1, p.2] circlePoly = 0} (range circlePar) ∧
    range circlePar ⊆ Ioi 0 ×ˢ Ioi 0 := by
  refine ⟨⟨⟨circlePar 0, ?_⟩, circlePar, contDiff_circlePar, periodic_circlePar, injOn_circlePar,
    fun s => ?_, rfl⟩, ?_⟩
  · rw [← range_circlePar]
    exact (isConnected_range contDiff_circlePar.continuous).isPreconnected.connectedComponentIn
      (mem_range_self 0)
  · rw [(hasDerivAt_circlePar s).deriv]
    intro h
    have h1 : sin (2 * π * s) * (2 * π) = 0 := by
      simpa using congrArg Prod.fst h
    have h2 : cos (2 * π * s) * (2 * π) = 0 := by
      simpa using congrArg Prod.snd h
    have hπ : 2 * π ≠ 0 := by positivity
    have hs := (mul_eq_zero.mp h1).resolve_right hπ
    have hc := (mul_eq_zero.mp h2).resolve_right hπ
    have := sin_sq_add_cos_sq (2 * π * s)
    rw [hs, hc] at this
    norm_num at this
  · rintro _ ⟨s, rfl⟩
    exact ⟨by simp only [circlePar, mem_Ioi]; linarith [neg_one_le_cos (2 * π * s)],
      by simp only [circlePar, mem_Ioi]; linarith [neg_one_le_sin (2 * π * s)]⟩

-- The field `(x (x² + y² - 1)² - y, y (x² + y² - 1)² + x)`.
private noncomputable def semiStableField (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (p.1 ^ 2 + p.2 ^ 2 - 1) ^ 2 - p.2, p.2 * (p.1 ^ 2 + p.2 ^ 2 - 1) ^ 2 + p.1)

-- The unit circle `t ↦ (cos t, sin t)`.
private noncomputable def unitCircle (t : ℝ) : ℝ × ℝ :=
  (cos t, sin t)

-- Along a solution of `semiStableField` for `t ≥ 0`, `s = x² + y²` has derivative `2 s (s - 1)²`.
private theorem hasDerivWithinAt_sqNorm {η : ℝ → ℝ × ℝ}
    (hη : IsIntegralCurveOn η (fun _ => semiStableField) (Ici 0)) {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt (fun t => (η t).1 ^ 2 + (η t).2 ^ 2)
      (2 * ((η t).1 ^ 2 + (η t).2 ^ 2) * ((η t).1 ^ 2 + (η t).2 ^ 2 - 1) ^ 2) (Ici 0) t := by
  have h := hη t ht
  have h1 : HasDerivWithinAt (fun t => (η t).1) (semiStableField (η t)).1 (Ici 0) t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := η t)).comp_hasDerivWithinAt t h
  have h2 : HasDerivWithinAt (fun t => (η t).2) (semiStableField (η t)).2 (Ici 0) t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := η t)).comp_hasDerivWithinAt t h
  convert (h1.pow 2).add (h2.pow 2) using 1
  simp only [semiStableField]
  norm_num
  ring

-- No solution of `semiStableField` for `t ≥ 0` starts outside the unit circle.
private theorem false_of_one_lt_sqNorm {η : ℝ → ℝ × ℝ}
    (hη : IsIntegralCurveOn η (fun _ => semiStableField) (Ici 0))
    (h0 : 1 < (η 0).1 ^ 2 + (η 0).2 ^ 2) : False := by
  have hs : IsIntegralCurveOn (fun t => (η t).1 ^ 2 + (η t).2 ^ 2)
      (fun _ y => 2 * y * (y - 1) ^ 2) (Ici 0) := fun t ht => hasDerivWithinAt_sqNorm hη ht
  have := MathlibExt.Analysis.ODE.apply_zero_le_of_mul_sq_le (c := 2) (a := 1) two_pos
    (fun y hy => by nlinarith [sq_nonneg (y - 1)]) hs
  linarith

-- Every open set around the unit circle contains a point from which no solution of
-- `semiStableField` for `t ≥ 0` starts.
private theorem not_forall_exists_solution (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (hsub : range unitCircle ⊆ U) :
    ¬ ∀ q ∈ U, ∃ η : ℝ → ℝ × ℝ, η 0 = q ∧
      IsIntegralCurveOn η (fun _ => semiStableField) (Ici 0) ∧ MapsTo η (Ici 0) univ := by
  intro h
  have h1 : ((1 : ℝ), (0 : ℝ)) ∈ U := hsub ⟨0, by simp [unitCircle]⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU _ h1
  have hq : ((1 + δ / 2 : ℝ), (0 : ℝ)) ∈ U := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [add_sub_cancel_left, sub_self, abs_zero]
    rw [abs_of_pos (by positivity)]
    simp only [max_lt_iff]
    exact ⟨by linarith, hδ⟩
  obtain ⟨η, hη0, hη, -⟩ := h _ hq
  exact false_of_one_lt_sqNorm hη (by rw [hη0]; nlinarith)

/-- `IsStableLimitCycle`, existence clause: for the vector field
$(x (x^2 + y^2 - 1)^2 - y, \ y (x^2 + y^2 - 1)^2 + x)$, no open set $U$ containing the unit circle
is such that from every point of $U$ some solution for $t \ge 0$ starts. -/
example (U : Set (ℝ × ℝ)) (hU : IsOpen U) (hsub : range unitCircle ⊆ U) :
    ¬ ∀ q ∈ U, ∃ η : ℝ → ℝ × ℝ, η 0 = q ∧
      IsIntegralCurveOn η (fun _ => semiStableField) (Ici 0) ∧ MapsTo η (Ici 0) univ :=
  not_forall_exists_solution U hU hsub

/-- `IsStableLimitCycle`: the curve $t \mapsto (\cos t, \sin t)$ is not a stable limit cycle of
the vector field $(x (x^2 + y^2 - 1)^2 - y, \ y (x^2 + y^2 - 1)^2 + x)$ in $\mathbb{R}^2$. -/
example : ¬ IsStableLimitCycle semiStableField univ unitCircle := by
  rintro ⟨-, U, hU, hsub, hex, -⟩
  exact not_forall_exists_solution U hU hsub hex

end MathlibExtTest.Analysis.ODE.PlanarLimitCycles
