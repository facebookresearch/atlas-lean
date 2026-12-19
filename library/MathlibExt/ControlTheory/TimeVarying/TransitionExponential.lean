/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.ControlTheory.TimeVarying.Transition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exponential formulas for time-varying transition matrices

For real matrix coefficients that commute pairwise on the time interval, the transition is
the exponential of the interval integral. A triangular system distinguishes these matrices
when the commutation hypothesis fails. For two constant segments the later exponential acts
on the left; two square-zero generators show that this order matters.

## Reference

E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed.,
Springer, 1998, Appendix C.4, pp. 487–488
(<https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>): (C.24) for
the definition; the composition and constant-coefficient identities are posed as an exercise in
C.4.1(b),(e).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator NNReal Topology

namespace ControlTheory

section

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private theorem linear_ode_eqOn {A X Y : ℝ → Matrix n n ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) (hX : ContinuousOn X (Icc a b))
    (hX' : ∀ u ∈ Ico a b, HasDerivWithinAt X (A u * X u) (Ici u) u)
    (hY : ContinuousOn Y (Icc a b))
    (hY' : ∀ u ∈ Ico a b, HasDerivWithinAt Y (A u * Y u) (Ici u) u)
    (h₀ : X a = Y a) : EqOn X Y (Icc a b) := by
  classical
  obtain ⟨r, -, hr⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩ hA.norm
  have hLip : ∀ u ∈ Ico a b,
      LipschitzOnWith ‖A r‖₊ (fun P : Matrix n n ℝ => A u * P) univ := by
    intro u hu
    apply LipschitzOnWith.of_dist_le_mul
    intro P _ Q _
    simp only [dist_eq_norm, ← mul_sub]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hr ⟨hu.1, hu.2.le⟩) (norm_nonneg _))
  exact ODE_solution_unique_of_mem_Icc_right hLip hX hX' (fun _ _ => mem_univ _)
    hY hY' (fun _ _ => mem_univ _) h₀

private theorem commute_intervalIntegral_right {B : Type*}
    [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {A : ℝ → B} {a b : ℝ} {M : B} (hA : IntervalIntegrable A volume a b)
    (h : ∀ u ∈ uIcc a b, Commute M (A u)) : Commute M (∫ u in a..b, A u) := by
  let L := ContinuousLinearMap.mul ℝ B M
  let R := (ContinuousLinearMap.mul ℝ B).flip M
  change L (∫ u in a..b, A u) = R (∫ u in a..b, A u)
  rw [← L.intervalIntegral_comp_comm hA, ← R.intervalIntegral_comp_comm hA]
  exact intervalIntegral.integral_congr fun u hu => (h u hu).eq

/-- For continuous real matrix coefficients commuting pairwise on `[s, t]`, the transition
from `s` to `t` of a fundamental matrix `X` is the exponential of the coefficient integral.
The invertibility at `s` gives the normalization `transition X s s = 1`. -/
theorem transition_eq_exp_integral_of_commute (A X : ℝ → Matrix n n ℝ) {s t : ℝ}
    [Invertible (X s)] (hst : s ≤ t) (hA : Continuous A)
    (hcomm : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, Commute (A u) (A v))
    (hX : ∀ u ∈ Icc s t, HasDerivAt X (A u * X u) u) :
    transition X t s = NormedSpace.exp (∫ u in s..t, A u) := by
  let F : ℝ → Matrix n n ℝ := fun u => ∫ v in s..u, A v
  let E : ℝ → Matrix n n ℝ := fun u => NormedSpace.exp (F u)
  have hF (u : ℝ) : HasDerivAt F (A u) u := (hA.integral_hasStrictDerivAt s u).hasDerivAt
  have hFd : Differentiable ℝ F := fun u => (hF u).differentiableAt
  have hFc : Continuous F := hFd.continuous
  have hE : Continuous E := NormedSpace.exp_continuous.comp hFc
  have hFF (u v : ℝ) (hu : u ∈ Icc s t) (hv : v ∈ Icc s t) : Commute (F u) (F v) := by
    refine commute_intervalIntegral_right (hA.intervalIntegrable (μ := (volume : Measure ℝ)) s v) ?_
    intro y hy
    rw [uIcc_of_le hv.1] at hy
    apply Commute.symm
    refine commute_intervalIntegral_right (hA.intervalIntegrable (μ := (volume : Measure ℝ)) s u) ?_
    intro x hx
    rw [uIcc_of_le hu.1] at hx
    exact hcomm y ⟨hy.1, hy.2.trans hv.2⟩ x ⟨hx.1, hx.2.trans hu.2⟩
  have hE' (u : ℝ) (hu : u ∈ Ico s t) : HasDerivWithinAt E (A u * E u) (Ici u) u := by
    have hu' : u ∈ Icc s t := ⟨hu.1, hu.2.le⟩
    -- Factor the exponential on the commuting interval to differentiate only at zero.
    have hfactor (v : ℝ) (hv : v ∈ Icc s t) :
        E v = NormedSpace.exp (F v - F u) * E u := by
      have hc : Commute (F v - F u) (F u) := by
        change (F v - F u) * F u = F u * (F v - F u)
        rw [sub_mul, mul_sub, (hFF v u hv hu').eq]
      change NormedSpace.exp (F v) = NormedSpace.exp (F v - F u) * NormedSpace.exp (F u)
      have hadd := NormedSpace.exp_add_of_commute hc
      rw [sub_add_cancel] at hadd
      exact hadd
    have he : HasFDerivAt (NormedSpace.exp : Matrix n n ℝ → Matrix n n ℝ)
        (1 : Matrix n n ℝ →L[ℝ] Matrix n n ℝ) (F u - F u) := by
      rw [sub_self]
      exact hasFDerivAt_exp_zero
    have hd : HasDerivAt (fun v => NormedSpace.exp (F v - F u)) (A u) u := by
      exact he.comp_hasDerivAt u ((hF u).sub_const (F u))
    have hd' : HasDerivWithinAt E (A u * E u) (Icc s t) u :=
      (hd.mul_const (E u)).hasDerivWithinAt.congr_of_mem (fun v hv => hfactor v hv) hu'
    apply hd'.mono_of_mem_nhdsWithin
    have hlt : Iio t ∈ 𝓝[Ici u] u := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu.2)
    filter_upwards [self_mem_nhdsWithin, hlt] with v hv₁ hv₂
    exact ⟨hu.1.trans hv₁, hv₂.le⟩
  have hΦ (u : ℝ) (hu : u ∈ Icc s t) :
      HasDerivAt (fun v => transition X v s) (A u * transition X u s) u := by
    change HasDerivAt (fun v => X v * (X s)⁻¹) (A u * (X u * (X s)⁻¹)) u
    rw [← mul_assoc]
    exact (hX u hu).mul_const ((X s)⁻¹)
  have hΦc : ContinuousOn (fun v => transition X v s) (Icc s t) :=
    fun u hu => (hΦ u hu).continuousAt.continuousWithinAt
  have hstart : transition X s s = E s := by
    rw [transition_self]
    simp [E, F, NormedSpace.exp_zero]
  exact linear_ode_eqOn hst hA.continuousOn hΦc
    (fun u hu => (hΦ u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt) hE.continuousOn hE' hstart
    (show t ∈ Icc s t from ⟨hst, le_rfl⟩)

private theorem eq_exp_smul_mul_of_const (M : Matrix n n ℝ) {a b : ℝ}
    {X : ℝ → Matrix n n ℝ} (hab : a ≤ b) (hX : ContinuousOn X (Icc a b))
    (hX' : ∀ u ∈ Ico a b, HasDerivWithinAt X (M * X u) (Ici u) u) :
    X b = NormedSpace.exp ((b - a) • M) * X a := by
  let Y : ℝ → Matrix n n ℝ := fun u => NormedSpace.exp ((u - a) • M) * X a
  have hY (u : ℝ) : HasDerivAt Y (M * Y u) u := by
    have hd : HasDerivAt (fun v : ℝ => NormedSpace.exp ((v - a) • M))
        (M * NormedSpace.exp ((u - a) • M)) u := by
      have h := (hasDerivAt_exp_smul_const' M (u - a)).scomp u ((hasDerivAt_id u).sub_const a)
      rw [one_smul] at h
      exact h
    change HasDerivAt (fun v => NormedSpace.exp ((v - a) • M) * X a)
      (M * (NormedSpace.exp ((u - a) • M) * X a)) u
    rw [← mul_assoc]
    exact hd.mul_const (X a)
  have hYc : ContinuousOn Y (Icc a b) := fun u _ => (hY u).continuousAt.continuousWithinAt
  have hstart : X a = Y a := by simp [Y, NormedSpace.exp_zero]
  exact linear_ode_eqOn (A := fun _ => M) hab continuous_const.continuousOn hX hX' hYc
    (fun u _ => (hY u).hasDerivWithinAt) hstart (show b ∈ Icc a b from ⟨hab, le_rfl⟩)

/-- For a continuous fundamental matrix with coefficient `A₁` on `[0, 1)` and `A₂` on `[1, 2)`,
the transition from `0` to `2` is `exp A₂ * exp A₁`. Right derivatives allow the coefficient
and the derivative to jump at `1`. -/
theorem transition_eq_exp_mul_exp_of_piecewiseConstant (A₁ A₂ : Matrix n n ℝ)
    (X : ℝ → Matrix n n ℝ) [Invertible (X 0)] (hX : ContinuousOn X (Icc 0 2))
    (h₁ : ∀ u ∈ Ico 0 1, HasDerivWithinAt X (A₁ * X u) (Ici u) u)
    (h₂ : ∀ u ∈ Ico 1 2, HasDerivWithinAt X (A₂ * X u) (Ici u) u) :
    transition X 2 0 = NormedSpace.exp A₂ * NormedSpace.exp A₁ := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have hc₁ : ContinuousOn X (Icc 0 1) := hX.mono fun _ h => ⟨h.1, h.2.trans h12⟩
  have hc₂ : ContinuousOn X (Icc 1 2) := hX.mono fun _ h => ⟨h01.trans h.1, h.2⟩
  have he₁ : X 1 = NormedSpace.exp A₁ * X 0 := by
    simpa using eq_exp_smul_mul_of_const A₁ h01 hc₁ h₁
  have he₂ : X 2 = NormedSpace.exp A₂ * X 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, one_smul] using
      eq_exp_smul_mul_of_const A₂ h12 hc₂ h₂
  rw [transition, he₂, he₁]
  simp only [mul_assoc, Matrix.mul_inv_of_invertible, mul_one]

private theorem exp_of_idempotent (N : Matrix n n ℝ) (hN : N * N = N) :
    NormedSpace.exp N = 1 + (Real.exp 1 - 1) • N := by
  let Y : ℝ → Matrix n n ℝ := fun u => 1 + (Real.exp u - 1) • N
  have hY (u : ℝ) : HasDerivAt Y (N * Y u) u := by
    have hD : HasDerivAt Y (Real.exp u • N) u :=
      (((Real.hasDerivAt_exp u).sub_const 1).smul_const N).const_add 1
    have hm : N * Y u = Real.exp u • N := by
      calc
        N * Y u = N + (Real.exp u - 1) • N := by
          dsimp only [Y]
          rw [mul_add, mul_one, mul_smul_comm, hN]
        _ = (1 + (Real.exp u - 1)) • N := by rw [add_smul, one_smul]
        _ = _ := by rw [show 1 + (Real.exp u - 1) = Real.exp u by ring]
    rwa [hm]
  have hYc : ContinuousOn Y (Icc 0 1) := fun u _ => (hY u).continuousAt.continuousWithinAt
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hend := eq_exp_smul_mul_of_const N h01 hYc (fun u _ => (hY u).hasDerivWithinAt)
  simpa [Y, Real.exp_zero] using hend.symm

private theorem exp_of_mul_self_eq_zero (N : Matrix n n ℝ) (hN : N * N = 0) :
    NormedSpace.exp N = 1 + N := by
  let Y : ℝ → Matrix n n ℝ := fun u => 1 + u • N
  have hY (u : ℝ) : HasDerivAt Y (N * Y u) u := by
    have hD : HasDerivAt Y N u := by
      have h := ((hasDerivAt_id u).smul_const N).const_add (1 : Matrix n n ℝ)
      rw [one_smul] at h
      exact h
    have hm : N * Y u = N := by simp [Y, mul_add, hN]
    rwa [hm]
  have hYc : ContinuousOn Y (Icc 0 1) := fun u _ => (hY u).continuousAt.continuousWithinAt
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hend := eq_exp_smul_mul_of_const N h01 hYc (fun u _ => (hY u).hasDerivWithinAt)
  simpa [Y] using hend.symm

end

/-- The strictly upper triangular generator of the first constant segment. -/
noncomputable def upperShearGenerator : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- The strictly lower triangular generator of the second constant segment. -/
noncomputable def lowerShearGenerator : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

/-- The coefficient matrix of the time-varying triangular counterexample. -/
noncomputable def triangularGenerator (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, u; 0, 1]

/-- The fundamental matrix of the triangular counterexample, normalized at time zero. -/
noncomputable def triangularFundamental (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, (u - 1) * Real.exp u + 1; 0, Real.exp u]

/-- The triangular coefficient at zero does not commute with the coefficient at one. -/
theorem triangularGenerator_not_commute :
    ¬ Commute (triangularGenerator 0) (triangularGenerator 1) := by
  intro h
  have h₀₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h.eq
  norm_num [triangularGenerator, Matrix.mul_fin_two] at h₀₁

/-- The triangular fundamental matrix is the identity at time zero. -/
theorem triangularFundamental_zero : triangularFundamental 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [triangularFundamental, Matrix.one_apply, Real.exp_zero]

/-- The determinant of the triangular fundamental matrix is `Real.exp u`, hence never zero. -/
theorem triangularFundamental_det (u : ℝ) : (triangularFundamental u).det = Real.exp u := by
  simp [triangularFundamental, Matrix.det_fin_two]

/-- The displayed triangular fundamental matrix solves the matrix differential equation. -/
theorem triangularFundamental_hasDerivAt (u : ℝ) :
    HasDerivAt triangularFundamental (triangularGenerator u * triangularFundamental u) u := by
  have hupper : HasDerivAt (fun v => (v - 1) * Real.exp v + 1) (u * Real.exp u) u := by
    have h : HasDerivAt (fun v : ℝ => v - 1) 1 u := (hasDerivAt_id u).sub_const 1
    convert (h.mul (Real.hasDerivAt_exp u)).add_const 1 using 1
    ring
  have hdiag := (Real.hasDerivAt_exp u).sub_const 1
  have hD : HasDerivAt (fun v : ℝ => 1 + ((v - 1) * Real.exp v + 1) • upperShearGenerator +
      (Real.exp v - 1) • triangularGenerator 0)
      ((u * Real.exp u) • upperShearGenerator + Real.exp u • triangularGenerator 0) u :=
    ((hupper.smul_const upperShearGenerator).const_add 1).add (hdiag.smul_const _)
  have hfun (v : ℝ) : 1 + ((v - 1) * Real.exp v + 1) • upperShearGenerator +
      (Real.exp v - 1) • triangularGenerator 0 = triangularFundamental v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [upperShearGenerator, triangularGenerator, triangularFundamental,
        Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply]
  have hm : (u * Real.exp u) • upperShearGenerator + Real.exp u • triangularGenerator 0 =
      triangularGenerator u * triangularFundamental u := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [upperShearGenerator, triangularGenerator, triangularFundamental,
        Matrix.mul_fin_two, Matrix.add_apply, Matrix.smul_apply]
  simpa only [hfun, hm] using hD

/-- The actual transition for the triangular system from time zero to one. -/
theorem transition_triangular_one_zero :
    transition triangularFundamental 1 0 = !![1, 1; 0, Real.exp 1] := by
  rw [transition, triangularFundamental_zero]
  simp [triangularFundamental]

/-- The integral of the triangular coefficient between zero and one. -/
theorem integral_triangularGenerator :
    (∫ u in (0 : ℝ)..1, triangularGenerator u) = !![0, 1 / 2; 0, 1] := by
  have hA (u : ℝ) : triangularGenerator u = u • upperShearGenerator + triangularGenerator 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [upperShearGenerator, triangularGenerator, Matrix.add_apply, Matrix.smul_apply]
  let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun u => (u * u / 2) • upperShearGenerator + u • triangularGenerator 0
  have hP (u : ℝ) : HasDerivAt P (triangularGenerator u) u := by
    have hid : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
    have hsq : HasDerivAt (fun v : ℝ => v * v / 2) u u := by
      convert (hid.mul hid).div_const (2 : ℝ) using 1
      ring
    rw [hA u]
    have hd := (hid.smul_const (triangularGenerator 0))
    rw [one_smul] at hd
    exact (hsq.smul_const upperShearGenerator).add hd
  have hc : Continuous triangularGenerator := by
    rw [funext hA]
    exact (continuous_id.smul continuous_const).add continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hP u) (hc.intervalIntegrable 0 1)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P, upperShearGenerator, triangularGenerator, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply]

/-- The actual matrix exponential of the triangular coefficient integral. -/
theorem exp_integral_triangularGenerator :
    NormedSpace.exp (∫ u in (0 : ℝ)..1, triangularGenerator u) =
      !![1, (Real.exp 1 - 1) / 2; 0, Real.exp 1] := by
  let N : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 2; 0, 1]
  have hN : N * N = N := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [N, Matrix.mul_fin_two]
  rw [integral_triangularGenerator]
  change NormedSpace.exp N = _
  rw [exp_of_idempotent N hN]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [N, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply]
  ring

/-- The triangular transition and the exponential of the integral differ at `(1, 0)`. -/
theorem transition_triangular_ne_exp_integral :
    transition triangularFundamental 1 0 ≠
      NormedSpace.exp (∫ u in (0 : ℝ)..1, triangularGenerator u) := by
  rw [transition_triangular_one_zero, exp_integral_triangularGenerator]
  intro h
  have h₀₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  change (1 : ℝ) = (Real.exp 1 - 1) / 2 at h₀₁
  have he := Real.exp_one_lt_three
  linarith

/-- The two square-zero segment generators give different forward and reverse products. -/
theorem exp_shear_products :
    NormedSpace.exp lowerShearGenerator * NormedSpace.exp upperShearGenerator =
        !![1, 1; 1, 2] ∧
      NormedSpace.exp upperShearGenerator * NormedSpace.exp lowerShearGenerator =
        !![2, 1; 1, 1] := by
  have hU : upperShearGenerator * upperShearGenerator = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [upperShearGenerator, Matrix.mul_fin_two]
  have hL : lowerShearGenerator * lowerShearGenerator = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [lowerShearGenerator, Matrix.mul_fin_two]
  rw [exp_of_mul_self_eq_zero _ hU, exp_of_mul_self_eq_zero _ hL]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [upperShearGenerator, lowerShearGenerator, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.one_apply]

/-- The upper-then-lower shear system has the later-left transition, not the reversed product. -/
theorem transition_shear_segments (X : ℝ → Matrix (Fin 2) (Fin 2) ℝ) [Invertible (X 0)]
    (hX : ContinuousOn X (Icc 0 2))
    (h₁ : ∀ u ∈ Ico 0 1, HasDerivWithinAt X (upperShearGenerator * X u) (Ici u) u)
    (h₂ : ∀ u ∈ Ico 1 2, HasDerivWithinAt X (lowerShearGenerator * X u) (Ici u) u) :
    transition X 2 0 = !![1, 1; 1, 2] ∧
      transition X 2 0 ≠
        NormedSpace.exp upperShearGenerator * NormedSpace.exp lowerShearGenerator := by
  rw [transition_eq_exp_mul_exp_of_piecewiseConstant _ _ X hX h₁ h₂,
    exp_shear_products.1, exp_shear_products.2]
  refine ⟨rfl, fun h => ?_⟩
  have h₀₀ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num at h₀₀

/-- **The state-transition matrix of a time-varying linear system is the exponential of the
integral when the coefficients commute, but not in general.** Let $n \in \mathbb{N}$, write $I$
for the identity matrix and $\exp$ for the matrix exponential, and integrate matrices entrywise.

1. Let $A : \mathbb{R} \to \mathbb{R}^{n \times n}$ be continuous, let $\sigma \le t$, and let
   $\Phi : \mathbb{R} \to \mathbb{R}^{n \times n}$ satisfy $\Phi(\sigma) = I$ and
   $\Phi'(u) = A(u)\Phi(u)$ for every $u \in \mathbb{R}$, so that $\Phi(u)$ is the
   state-transition matrix $\Phi(u, \sigma)$. If $A(u)A(v) = A(v)A(u)$ for all
   $u, v \in [\sigma, t]$, then $\Phi(t) = \exp\big(\int_\sigma^t A(u)\, du\big)$.
2. Let $A(u) = \begin{bmatrix} 0 & u \\ 0 & 1 \end{bmatrix}$ for $u \in \mathbb{R}$. Then $A(u)$
   and $A(v)$ do not commute whenever $u \ne v$. If $\Phi : \mathbb{R} \to \mathbb{R}^{2 \times 2}$
   satisfies $\Phi(0) = I$ and $\Phi'(u) = A(u)\Phi(u)$ for every $u \in \mathbb{R}$, then
   $\Phi(1) = \begin{bmatrix} 1 & 1 \\ 0 & e \end{bmatrix}$, while
   $\exp\big(\int_0^1 A(u)\, du\big) = \begin{bmatrix} 1 & \tfrac{e - 1}{2} \\ 0 & e \end{bmatrix}$,
   and these two matrices differ.
3. Let $A_1, A_2 \in \mathbb{R}^{n \times n}$, and let
   $\Phi : \mathbb{R} \to \mathbb{R}^{n \times n}$ be continuous on $[0, 2]$ with $\Phi(0) = I$,
   with right derivative $A_1\Phi(u)$ at every $u \in [0, 1)$ and right derivative $A_2\Phi(u)$
   at every $u \in [1, 2)$: the transition matrix from $0$ of the system equal to $A_1$ on
   $[0, 1)$ and to $A_2$ on $[1, 2)$. Only right derivatives are required, so the coefficient and
   the derivative may jump at $1$. Then $\Phi(2) = e^{A_2}e^{A_1}$. For
   $A_1 = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$ and
   $A_2 = \begin{bmatrix} 0 & 0 \\ 1 & 0 \end{bmatrix}$ one has
   $e^{A_2}e^{A_1} = \begin{bmatrix} 1 & 1 \\ 1 & 2 \end{bmatrix}$ and
   $e^{A_1}e^{A_2} = \begin{bmatrix} 2 & 1 \\ 1 & 1 \end{bmatrix}$, and these two products differ.

Source: E. D. Sontag, *Mathematical Control Theory*, 2nd ed., Appendix C.4, pp. 487–488: (C.24)
defines the fundamental solution. The composition law and the constant-coefficient exponential
formula are posed as an exercise in Lemma/Exercise C.4.1(b),(e). This citation is for those
inputs, not the time-varying commuting criterion or the triangular and shear examples. -/
theorem stateTransition_exp_integral_commuting_and_counterexamples :
    (∀ (n : ℕ) (A Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) (σ t : ℝ), Continuous A → σ ≤ t →
        Φ σ = 1 → (∀ u, HasDerivAt Φ (A u * Φ u) u) →
        (∀ u ∈ Icc σ t, ∀ v ∈ Icc σ t, Commute (A u) (A v)) →
        Φ t = NormedSpace.exp (∫ u in σ..t, A u)) ∧
      (∀ u v : ℝ, u ≠ v → ¬ Commute (triangularGenerator u) (triangularGenerator v)) ∧
      (∀ Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ, Φ 0 = 1 →
        (∀ u, HasDerivAt Φ (triangularGenerator u * Φ u) u) →
        Φ 1 = !![1, 1; 0, Real.exp 1] ∧
          NormedSpace.exp (∫ u in (0 : ℝ)..1, triangularGenerator u) =
            !![1, (Real.exp 1 - 1) / 2; 0, Real.exp 1] ∧
          Φ 1 ≠ NormedSpace.exp (∫ u in (0 : ℝ)..1, triangularGenerator u)) ∧
      (∀ (n : ℕ) (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) (Φ : ℝ → Matrix (Fin n) (Fin n) ℝ),
        ContinuousOn Φ (Icc 0 2) → Φ 0 = 1 →
        (∀ u ∈ Ico 0 1, HasDerivWithinAt Φ (A₁ * Φ u) (Ici u) u) →
        (∀ u ∈ Ico 1 2, HasDerivWithinAt Φ (A₂ * Φ u) (Ici u) u) →
        Φ 2 = NormedSpace.exp A₂ * NormedSpace.exp A₁) ∧
      NormedSpace.exp lowerShearGenerator * NormedSpace.exp upperShearGenerator =
        !![1, 1; 1, 2] ∧
      NormedSpace.exp upperShearGenerator * NormedSpace.exp lowerShearGenerator =
        !![2, 1; 1, 1] ∧
      NormedSpace.exp lowerShearGenerator * NormedSpace.exp upperShearGenerator ≠
        NormedSpace.exp upperShearGenerator * NormedSpace.exp lowerShearGenerator := by
  refine ⟨?_, ?_, ?_, ?_, exp_shear_products.1, exp_shear_products.2, ?_⟩
  · intro n A Φ σ t hA hst h₁ hΦ hcomm
    let : Invertible (Φ σ) := invertibleOne.copy (Φ σ) h₁
    have h := transition_eq_exp_integral_of_commute A Φ hst hA hcomm fun u _ => hΦ u
    simpa only [transition, h₁, inv_one, mul_one] using h
  · intro u v huv h
    have h₀₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h.eq
    simp only [triangularGenerator, Fin.isValue, Matrix.mul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_two, zero_mul, mul_one, zero_add] at h₀₁
    exact huv h₀₁
  · intro Φ h₁ hΦ
    have hgen (u : ℝ) :
        triangularGenerator u = u • upperShearGenerator + triangularGenerator 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [triangularGenerator, upperShearGenerator, Matrix.add_apply, Matrix.smul_apply]
    have hAc : Continuous triangularGenerator := by
      rw [show triangularGenerator = fun u => u • upperShearGenerator + triangularGenerator 0
        from funext hgen]
      fun_prop
    have h01 : (0 : ℝ) ≤ 1 := by norm_num
    have heq := linear_ode_eqOn (A := triangularGenerator) h01 hAc.continuousOn
      (fun u _ => (hΦ u).continuousAt.continuousWithinAt)
      (fun u _ => (hΦ u).hasDerivWithinAt)
      (fun u _ => (triangularFundamental_hasDerivAt u).continuousAt.continuousWithinAt)
      (fun u _ => (triangularFundamental_hasDerivAt u).hasDerivWithinAt)
      (h₁.trans triangularFundamental_zero.symm)
    have hΦ1 : Φ 1 = transition triangularFundamental 1 0 := by
      rw [heq ⟨h01, le_rfl⟩, transition, triangularFundamental_zero, inv_one, mul_one]
    refine ⟨hΦ1.trans transition_triangular_one_zero, exp_integral_triangularGenerator, ?_⟩
    rw [hΦ1]
    exact transition_triangular_ne_exp_integral
  · intro n A₁ A₂ Φ hc h₁ hA₁ hA₂
    let : Invertible (Φ 0) := invertibleOne.copy (Φ 0) h₁
    have h := transition_eq_exp_mul_exp_of_piecewiseConstant A₁ A₂ Φ hc hA₁ hA₂
    simpa only [transition, h₁, inv_one, mul_one] using h
  · rw [exp_shear_products.1, exp_shear_products.2]
    intro h
    have h₀₀ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    norm_num at h₀₀

end ControlTheory
