/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import MathlibExt.Analysis.ODE.LocalLyapunovCriteria
public import MathlibExt.Analysis.ODE.MaximalSolution
public import MathlibExt.LinearAlgebra.Matrix.SylvesterEquation
import MathlibExt.LinearAlgebra.Matrix.DotProductNorm
public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Lyapunov's indirect method: instability

Let `f : ℝⁿ → ℝⁿ` be `C¹` with `f(x⋆) = 0` and Jacobian matrix `A` at `x⋆`. If `A` has an
eigenvalue with positive real part, then `x⋆` is an unstable equilibrium of `x' = f(x)`: there is
`ε > 0` such that arbitrarily close to `x⋆` there are initial points from which a solution segment
on some finite interval `[0, T]` reaches distance `≥ ε` from `x⋆`. The statement is quantified
over finite-time solution segments, not over solutions defined on all of `[0, ∞)`: quantifying
only over global solutions would make it vacuous at an initial point whose solutions all blow up
in finite time, even though such a solution leaves every bounded set (hence the `ε`-ball) before
blow-up. Vectors carry the sup norm.

This is the instability half of Khalil, *Nonlinear Systems*, 3rd ed. (2002), Theorem 4.7; the
stability half is
`MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt`. For `F ≥ 0` and a
nonsingular M-matrix `V` with `R₀ = ρ(F V⁻¹) > 1`,
`MathlibExt.Biology.Epidemiology.NextGenerationMatrix.exists_re_pos_jacobian_of_one_lt_R0` gives
the eigenvalue hypothesis of this theorem for every block matrix `[[F - V, 0], [C, D]]`.

## Main results

* `exists_unstable_of_hasFDerivAt`: Lyapunov's indirect method, instability half.
* `not_isLyapunovStable_of_hasFDerivAt`: when moreover every initial point near `x⋆` has a
  solution on `[0, ∞)`, `x⋆` is not Lyapunov stable (`MathlibExt.Analysis.ODE.IsLyapunovStable`):
  each escaping segment agrees with the solution on `[0, ∞)` from its initial point.

## Implementation notes

The proof shifts `A`, solves a Lyapunov equation for a quadratic form with a positive direction and
applies Lyapunov's instability criterion. Let `μ` be an eigenvalue of `A` with `Re μ > 0`, and
choose `γ ∈ (0, Re μ)` different from every `(Re λ + Re λ') / 2` with `λ, λ'` eigenvalues of `A` (a
finite set). Then no two eigenvalues of `B = A - γ` add up to `0`, so `Bᵀ P + P B = 1` has a
symmetric solution `P` (`Matrix.exists_transpose_mul_add_mul_eq`), and since `μ - γ` is an
eigenvalue of `B` with positive real part, `vᵀ P v > 0` for some `v`
(`Matrix.exists_dotProduct_mulVec_pos`). For `V(x) = (x - x⋆)ᵀ P (x - x⋆)` the derivative along the
field is `(x - x⋆)ᵀ (x - x⋆) + 2 γ V(x) + 2 (P (x - x⋆))ᵀ r(x)`, where `r(x) = f(x) - A (x - x⋆)` is
`o(‖x - x⋆‖)`; since `‖x - x⋆‖² ≤ (x - x⋆)ᵀ (x - x⋆)` in the sup norm, it is at least `2 γ V(x)`
near `x⋆`; and `V(x⋆ + s v) > 0` for every `s > 0`. The instability part of Lyapunov's criteria
(`MathlibExt.Analysis.ODE.LocalLyapunov.lyapunov_criteria`) then gives escaping solution segments,
with derivatives within `[0, T]`. Each segment is replaced by the solution of a globally Lipschitz
field that agrees with `f` near `x⋆`
(`MathlibExt.Analysis.ODE.LinearizedStability.exists_lipschitzWith_eqOn_closedBall`,
`MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz`), which agrees
with it on `[0, T]` (`ODE_solution_unique_of_mem_Icc_right`) and has two-sided derivatives there.
The dot product is compared with the sup norm by `Matrix.abs_dotProduct_le_card_mul_norm_mul_norm`.

The private lemma `norm_sq_le_dotProduct_self` bounds the squared sup norm by the dot product,
`contDiff_quadratic` and `fderiv_quadratic` give the smoothness and the derivative of `V`, and
`exists_shift` chooses `γ`.

## References

* H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §4.3, Theorem 4.7, p. 139.
-/

@[expose] public section

open Filter Metric Set Topology Matrix

namespace MathlibExt.Analysis.ODE.LinearizedInstability

section Lemmas

variable {ι : Type*} [Fintype ι]

private theorem norm_sq_le_dotProduct_self (w : ι → ℝ) : ‖w‖ ^ 2 ≤ w ⬝ᵥ w := by
  have hnn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have h : ‖w‖ ≤ Real.sqrt (w ⬝ᵥ w) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun j => w j * w j) (fun j _ => mul_self_nonneg (w j))
      (Finset.mem_univ i)
  calc ‖w‖ ^ 2 ≤ Real.sqrt (w ⬝ᵥ w) ^ 2 := by gcongr
    _ = w ⬝ᵥ w := Real.sq_sqrt hnn

private theorem contDiff_quadratic (P : Matrix ι ι ℝ) (xstar : ι → ℝ) :
    ContDiff ℝ 1 (fun y : ι → ℝ => (y - xstar) ⬝ᵥ (P *ᵥ (y - xstar))) := by
  simp only [dotProduct, mulVec, Pi.sub_apply]
  fun_prop

private theorem fderiv_quadratic {P : Matrix ι ι ℝ} (hP : Pᵀ = P) (xstar x h : ι → ℝ) :
    fderiv ℝ (fun y : ι → ℝ => (y - xstar) ⬝ᵥ (P *ᵥ (y - xstar))) x h =
      2 * ((P *ᵥ (x - xstar)) ⬝ᵥ h) := by
  set V := fun y : ι → ℝ => (y - xstar) ⬝ᵥ (P *ᵥ (y - xstar)) with hV
  have hVd : DifferentiableAt ℝ V x := (contDiff_quadratic P xstar).differentiable one_ne_zero x
  have hline : HasDerivAt (fun s : ℝ => x + s • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x
  have h1 : HasDerivAt (fun s : ℝ => V (x + s • h)) (fderiv ℝ V x h) 0 :=
    hVd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hexp (s : ℝ) : V (x + s • h) =
      V x + s * (2 * ((P *ᵥ (x - xstar)) ⬝ᵥ h)) + s ^ 2 * (h ⬝ᵥ (P *ᵥ h)) := by
    have hs : (x - xstar) ⬝ᵥ (P *ᵥ h) = (P *ᵥ (x - xstar)) ⬝ᵥ h := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hP, dotProduct_comm]
    simp only [hV]
    rw [show x + s • h - xstar = (x - xstar) + s • h by abel, mulVec_add, mulVec_smul,
      dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul, dotProduct_smul,
      smul_dotProduct, smul_dotProduct, hs, dotProduct_comm h (P *ᵥ (x - xstar))]
    simp only [smul_eq_mul]
    ring
  have h2 : HasDerivAt (fun s : ℝ => V (x + s • h)) (2 * ((P *ᵥ (x - xstar)) ⬝ᵥ h)) 0 := by
    have h3 := (((hasDerivAt_id (0 : ℝ)).mul_const (2 * ((P *ᵥ (x - xstar)) ⬝ᵥ h))).const_add
      (V x)).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (h ⬝ᵥ (P *ᵥ h)))
    exact (h3.congr_of_eventuallyEq (Eventually.of_forall hexp)).congr_deriv (by norm_num)
  exact h1.unique h2

-- A shift `γ ∈ (0, Re μ)` such that no two eigenvalues of `A - γ` add up to `0` and `A - γ`
-- keeps an eigenvalue with positive real part.
private theorem exists_shift [DecidableEq ι] {A : Matrix ι ι ℝ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) (hμre : 0 < μ.re) :
    ∃ γ : ℝ, 0 < γ ∧
      (∀ a ∈ spectrum ℂ ((A - γ • 1).map (algebraMap ℝ ℂ)),
        ∀ b ∈ spectrum ℂ ((A - γ • 1).map (algebraMap ℝ ℂ)), a + b ≠ 0) ∧
      ∃ ν ∈ spectrum ℂ ((A - γ • 1).map (algebraMap ℝ ℂ)), 0 < ν.re := by
  set σA := spectrum ℂ (A.map (algebraMap ℝ ℂ)) with hσA
  have hfin : (σA ×ˢ σA).Finite := (Matrix.finite_spectrum _).prod (Matrix.finite_spectrum _)
  obtain ⟨γ, ⟨hγ0, hγμ⟩, hγS⟩ := (Set.Ioo_infinite hμre).exists_notMem_finite
    (hfin.image fun p : ℂ × ℂ => (p.1 + p.2).re / 2)
  have hmap : (A - γ • 1).map (algebraMap ℝ ℂ) =
      A.map (algebraMap ℝ ℂ) - algebraMap ℂ (Matrix ι ι ℂ) γ := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have hmem (a : ℂ) : a ∈ spectrum ℂ ((A - γ • 1).map (algebraMap ℝ ℂ)) ↔ a + γ ∈ σA := by
    rw [hmap, ← spectrum.sub_singleton_eq, Set.mem_sub]
    constructor
    · rintro ⟨x, hx, y, rfl, rfl⟩
      rwa [sub_add_cancel]
    · intro h
      exact ⟨a + γ, h, γ, rfl, by ring⟩
  refine ⟨γ, hγ0, fun a ha b hb hab => hγS ⟨(a + γ, b + γ), ⟨(hmem a).1 ha, (hmem b).1 hb⟩, ?_⟩,
    μ - γ, (hmem _).2 (by simpa using hμ), by simp; linarith⟩
  have h1 : (a + b).re = 0 := by rw [hab, Complex.zero_re]
  simp only [Complex.add_re, Complex.ofReal_re] at h1 ⊢
  linarith

end Lemmas

/-- **Lyapunov's indirect method, instability** (Khalil 2002, Theorem 4.7). If `f` is `C¹`,
`f x⋆ = 0`, and the Jacobian matrix `A` of `f` at `x⋆` has an eigenvalue with positive real
part, then `x⋆` is unstable: for some `ε > 0`, every neighbourhood of `x⋆` contains an initial
point `x₀` from which a solution segment of `x' = f(x)` on some finite interval `[0, T]`
reaches distance `≥ ε` from `x⋆`. Quantifying over finite segments (rather than only over
solutions on all of `[0, ∞)`) keeps the statement non-vacuous when solutions blow up in
finite time.

Source: H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §4.3, Theorem 4.7 (the
instability half), p. 139. -/
theorem exists_unstable_of_hasFDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ι → ℝ} {xstar : ι → ℝ} {A : Matrix ι ι ℝ} (hf : f xstar = 0)
    (hfC1 : ContDiff ℝ 1 f)
    (hfA : HasFDerivAt f (LinearMap.toContinuousLinearMap (Matrix.toLin' A)) xstar)
    (hA : ∃ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), 0 < μ.re) :
    ∃ ε > 0, ∀ δ > 0, ∃ x₀ : ι → ℝ, ‖x₀ - xstar‖ < δ ∧ ∃ T : ℝ, 0 ≤ T ∧
      ∃ x : ℝ → ι → ℝ, x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, HasDerivAt x (f (x t)) t) ∧
        ε ≤ ‖x T - xstar‖ := by
  obtain ⟨μ, hμ, hμre⟩ := hA
  -- the shift, the symmetric solution of the Lyapunov equation and a positive direction
  obtain ⟨γ, hγ0, hsum, ν, hν, hνre⟩ := exists_shift hμ hμre
  set B : Matrix ι ι ℝ := A - γ • 1 with hB
  obtain ⟨P, hP, hBP⟩ := exists_transpose_mul_add_mul_eq hsum (D := 1) transpose_one
  obtain ⟨v₀, hv₀⟩ := exists_dotProduct_mulVec_pos hP hBP hν hνre
  set V : (ι → ℝ) → ℝ := fun y => (y - xstar) ⬝ᵥ (P *ᵥ (y - xstar)) with hV
  -- the size of the remainder allowed near `x⋆`
  set Kp : ℝ := ‖LinearMap.toContinuousLinearMap (Matrix.toLin' P)‖ with hKp
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hKp0 : 0 ≤ Kp := norm_nonneg _
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set η : ℝ := 1 / (2 * (n * Kp + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hηK : 2 * (n * Kp * η) ≤ 1 := by
    rw [hη, mul_one_div, mul_div_assoc', div_le_one (by positivity)]
    linarith
  have hPw (w : ι → ℝ) : ‖P *ᵥ w‖ ≤ Kp * ‖w‖ := by
    have := (LinearMap.toContinuousLinearMap (Matrix.toLin' P)).le_opNorm w
    simpa [hKp, Matrix.toLin'_apply] using this
  obtain ⟨r₀, hr₀, hrem⟩ : ∃ r₀ > 0, ∀ y : ι → ℝ, dist y xstar < r₀ →
      ‖f y - A *ᵥ (y - xstar)‖ ≤ η * ‖y - xstar‖ := by
    obtain ⟨r₀, hr₀, h⟩ := Metric.eventually_nhds_iff.1 (hfA.isLittleO.def hη0)
    refine ⟨r₀, hr₀, fun y hy => ?_⟩
    simpa [hf, Matrix.toLin'_apply] using h hy
  -- a globally Lipschitz field that agrees with `f` near `x⋆`
  obtain ⟨ρ, hρ, K, g, hgLip, hgEq⟩ :=
    LinearizedStability.exists_lipschitzWith_eqOn_closedBall (hfC1.contDiffAt (x := xstar))
  set R : ℝ := min ρ r₀ with hR
  have hR0 : 0 < R := lt_min hρ hr₀
  -- `V` grows at the rate `2 γ` near `x⋆`
  have hgrowth : ∀ y ∈ ball xstar R, 2 * γ * V y ≤ fderiv ℝ V y (f y) := by
    intro y hy
    have hyr : dist y xstar < r₀ := (mem_ball.1 hy).trans_le (min_le_right _ _)
    rw [hV, fderiv_quadratic hP]
    beta_reduce
    set w := y - xstar with hw
    set r := f y - A *ᵥ w with hr
    have hdecomp : f y = B *ᵥ w + γ • w + r := by
      rw [hr, hB, sub_mulVec, smul_mulVec, one_mulVec]
      abel
    have hkey : w ⬝ᵥ w = 2 * ((P *ᵥ w) ⬝ᵥ (B *ᵥ w)) := by
      rw [← dotProduct_transpose_mul_add_mul_mulVec hP, hBP, one_mulVec]
    have hVw : w ⬝ᵥ (P *ᵥ w) = (P *ᵥ w) ⬝ᵥ w := dotProduct_comm _ _
    have hrb : |(P *ᵥ w) ⬝ᵥ r| ≤ n * Kp * η * ‖w‖ ^ 2 := by
      calc |(P *ᵥ w) ⬝ᵥ r| ≤ n * ‖P *ᵥ w‖ * ‖r‖ :=
            abs_dotProduct_le_card_mul_norm_mul_norm _ _
        _ ≤ n * (Kp * ‖w‖) * (η * ‖w‖) := by
            gcongr
            · exact hPw w
            · exact hrem y hyr
        _ = n * Kp * η * ‖w‖ ^ 2 := by ring
    have hnorm := norm_sq_le_dotProduct_self w
    have habs := abs_le.1 hrb
    have hsq : 2 * (n * Kp * η) * ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hηK (sq_nonneg ‖w‖)
      linarith
    rw [hdecomp, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul, hVw]
    nlinarith
  -- `V` is positive arbitrarily close to `x⋆`
  have hclosure : xstar ∈ closure (ball xstar R ∩ V ⁻¹' Ioi 0) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set m : ℝ := min ε R with hm
    have hm0 : 0 < m := lt_min hε hR0
    set s : ℝ := m / (2 * (‖v₀‖ + 1)) with hs
    have hs0 : 0 < s := by positivity
    have hsv : ‖s • v₀‖ < m := by
      rw [norm_smul, Real.norm_of_nonneg hs0.le, hs, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg v₀]
    refine ⟨xstar + s • v₀, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hsv.trans_le (min_le_right _ _)
    · change 0 < (xstar + s • v₀ - xstar) ⬝ᵥ (P *ᵥ (xstar + s • v₀ - xstar))
      rw [add_sub_cancel_left, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul]
      exact mul_pos hs0 (mul_pos hs0 hv₀)
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
      exact hsv.trans_le (min_le_left _ _)
  -- Lyapunov's instability criterion on the ball where `f` agrees with `g`
  have hfL : LocallyLipschitzOn (ball xstar ρ) f := hfC1.locallyLipschitz.locallyLipschitzOn
  have hBD : ball xstar R ⊆ ball xstar ρ := ball_subset_ball (min_le_left _ _)
  obtain ⟨ε, hε, hesc⟩ :=
    (LocalLyapunov.lyapunov_criteria isOpen_ball hfL hf hR0 hBD
      (contDiff_quadratic P xstar).contDiffOn).2 (2 * γ) (by positivity) hgrowth hclosure
  refine ⟨ε, hε, fun δ hδ => ?_⟩
  obtain ⟨y, hy, T, hT, c, hc0, hcsol, hcD, hcT⟩ := hesc δ hδ
  -- the solution of `g` from `y` agrees with the segment on `[0, T]`
  obtain ⟨x, hx, -⟩ := MaximalSolutionWanted.ode_global_exists_of_global_lipschitz (fun _ => g) 0
    y K (hgLip.continuous.comp continuous_snd) fun _ => hgLip
  have hfg (t : ℝ) (ht : t ∈ Icc 0 T) : f (c t) = g (c t) :=
    hgEq (ball_subset_closedBall (hcD ht))
  have heq : EqOn c x (Icc 0 T) := by
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => g) (s := fun _ => univ) (K := K)
      (fun _ _ => hgLip.lipschitzOnWith) (fun t ht => (hcsol t ht).continuousWithinAt) ?_
      (fun _ _ => mem_univ _) (fun t _ => (hx.2 t).continuousAt.continuousWithinAt)
      (fun t _ => (hx.2 t).hasDerivWithinAt) (fun _ _ => mem_univ _) (by rw [hc0, hx.1])
    intro t ht
    have h1 : HasDerivWithinAt c (f (c t)) (Icc 0 T) t := hcsol t (Ico_subset_Icc_self ht)
    rw [hfg t (Ico_subset_Icc_self ht)] at h1
    exact h1.mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  refine ⟨y, ?_, T, hT, x, hx.1, fun t ht => ?_, ?_⟩
  · rw [← dist_eq_norm]
    exact mem_ball.1 hy
  · have hgf : g (x t) = f (x t) := by rw [← heq ht]; exact (hfg t ht).symm
    exact (hx.2 t).congr_deriv hgf
  · rw [← heq ⟨hT, le_rfl⟩, ← dist_eq_norm]
    exact hcT

/-- **Lyapunov's indirect method, instability, for forward solutions.** If `f` is `C¹`,
`f x⋆ = 0`, the Jacobian matrix `A` of `f` at `x⋆` has an eigenvalue with positive real part, and
every initial point near `x⋆` has a forward solution of `x' = f(x)`, then `x⋆` is not Lyapunov
stable.

Source: derived here. -/
theorem not_isLyapunovStable_of_hasFDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ι → ℝ} {xstar : ι → ℝ} {A : Matrix ι ι ℝ} (hf : f xstar = 0)
    (hfC1 : ContDiff ℝ 1 f)
    (hfA : HasFDerivAt f (LinearMap.toContinuousLinearMap (Matrix.toLin' A)) xstar)
    (hA : ∃ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), 0 < μ.re)
    (hsol : ∀ᶠ y in 𝓝 xstar, ∃ x : ℝ → ι → ℝ, x 0 = y ∧ IsForwardSolution f x) :
    ¬ IsLyapunovStable f xstar := by
  obtain ⟨ε, hε, hseg⟩ := exists_unstable_of_hasFDerivAt hf hfC1 hfA hA
  obtain ⟨η, hη, hnear⟩ := Metric.eventually_nhds_iff.1 hsol
  refine not_isLyapunovStable_of_escape hε fun r hr => ?_
  obtain ⟨x₀, hx₀, T, hT, x, hx0, hx, hesc⟩ := hseg (min r η) (lt_min hr hη)
  obtain ⟨z, hz0, hz⟩ := hnear (y := x₀) (by
    rw [dist_eq_norm]; exact hx₀.trans_le (min_le_right _ _))
  refine ⟨z, hz, by rw [hz0]; exact hx₀.trans_le (min_le_left _ _), T, hT, ?_⟩
  -- the segment and the forward solution agree on `[0, T]`
  have hxc : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht).continuousAt.continuousWithinAt
  have hzc : ContinuousOn z (Icc 0 T) := fun t ht => (hz t ht.1).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hzc
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : ι → ℝ) (max C D)) hfC1.locallyLipschitz.locallyLipschitzOn
  have heq := ODE_solution_unique_of_mem_Icc_right (v := fun _ => f)
    (s := fun _ => closedBall (0 : ι → ℝ) (max C D)) (K := K) (fun _ _ => hK) hxc
    (fun t ht => (hx t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => by
      rw [mem_closedBall_zero_iff]; exact (hC t (Ico_subset_Icc_self ht)).trans (le_max_left _ _))
    hzc (fun t ht => (hz t ht.1).hasDerivWithinAt)
    (fun t ht => by
      rw [mem_closedBall_zero_iff]; exact (hD t (Ico_subset_Icc_self ht)).trans (le_max_right _ _))
    (by rw [hx0, hz0])
  rw [← heq ⟨hT, le_rfl⟩]
  exact hesc

end MathlibExt.Analysis.ODE.LinearizedInstability
