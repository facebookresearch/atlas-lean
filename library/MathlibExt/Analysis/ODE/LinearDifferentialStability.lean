/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.List.TFAE
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.RowCol
import MathlibExt.Analysis.Normed.Algebra.MatrixExponentialIntertwining
import MathlibExt.Analysis.ODE.LinearizedStability
import MathlibExt.Analysis.ODE.LinearStability

/-!
# Exponential stability of linear differential equations

For a real constant matrix, the Hurwitz condition, uniform exponential decay of its
semigroup, and convergence to zero of every solution on positive times are equivalent.
The reverse implication uses a complex eigenmode: its real and imaginary parts are
real trajectories, and a nonnegative real part would prevent the mode from decaying.

## Reference

E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Springer, 1998, Appendix C.5, Proposition C.5.1(1) and Definition C.5.2,
pp. 491–492 (<https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>).
-/

public section

open Filter Topology
open scoped Matrix Matrix.Norms.Operator

namespace MathlibExt.Analysis.ODE.LinearDifferentialStability

variable {n : ℕ}

private theorem exp_mulVec_eigenmode {B : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    {v : Fin n → ℂ} (hv : B *ᵥ v = μ • v) (t : ℝ) :
    NormedSpace.exp (t • B) *ᵥ v = Complex.exp ((t : ℂ) * μ) • v := by
  let d : Matrix Unit Unit ℂ := Matrix.diagonal fun _ => (t : ℂ) * μ
  let X := Matrix.replicateCol Unit v
  have hinter : (t • B) * X = X * d := by
    rw [← Matrix.replicateCol_mulVec, Matrix.smul_mulVec, hv]
    ext i j
    cases j
    simp [d, X, Matrix.mul_apply, Complex.real_smul, mul_comm, mul_left_comm]
  have he := Matrix.exp_mul_eq_mul_exp_of_mul_eq hinter
  rw [← Matrix.replicateCol_mulVec] at he
  ext i
  have hi := congrArg (fun A : Matrix (Fin n) Unit ℂ => A i ()) he
  simpa [X, d, Matrix.exp_diagonal, Matrix.mul_apply, ← Complex.exp_eq_exp_ℂ, mul_comm]
    using hi

private theorem hasDerivAt_exp_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (t : ℝ) : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) *ᵥ v)
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) t := by
  let L := LinearMap.toContinuousLinearMap A.toLin'
  have h := (hasDerivAt_exp_smul_const' L t).clm_apply (hasDerivAt_const t v)
  have he (s : ℝ) : (NormedSpace.exp (s • L)) v = NormedSpace.exp (s • A) *ᵥ v :=
    Matrix.exp_to_clm A s v
  simp only [mul_apply_eq_comp, Function.comp_apply, map_zero, add_zero, he] at h
  exact h

private theorem isHurwitz_of_orbit_decay (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ v : Fin n → ℝ, Tendsto (fun t : ℝ => NormedSpace.exp (t • A) *ᵥ v) atTop (𝓝 0)) :
    A.IsHurwitz := by
  let B := A.map (algebraMap ℝ ℂ)
  intro μ hμ
  have he : Module.End.HasEigenvalue B.toLin' μ := by
    rwa [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  have hmode : B *ᵥ v = μ • v := hv.apply_eq_smul
  have hne : v ≠ 0 := hv.2
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hn
    exact hne (funext hn)
  let r : Fin n → ℝ := fun j => (v j).re
  let s : Fin n → ℝ := fun j => (v j).im
  have hv' : v = (fun j => (r j : ℂ)) + Complex.I • (fun j => (s j : ℂ)) := by
    ext j
    simp [r, s, Complex.ext_iff, Complex.mul_re, Complex.mul_im]
  have hcast (t : ℝ) (w : Fin n → ℝ) :
      (NormedSpace.exp (t • B) *ᵥ (fun j => (w j : ℂ))) i =
        ((NormedSpace.exp (t • A) *ᵥ w) i : ℂ) := by
    have hm : Complex.ofRealHom.mapMatrix (t • A) = t • B := by
      ext j k
      simp [B, Complex.real_smul]
    have hc : Continuous (Complex.ofRealHom.mapMatrix : Matrix (Fin n) (Fin n) ℝ →
        Matrix (Fin n) (Fin n) ℂ) := by
      change Continuous (fun D : Matrix (Fin n) (Fin n) ℝ => fun j k => (D j k : ℂ))
      fun_prop
    have hmap : (NormedSpace.exp (t • A)).map (algebraMap ℝ ℂ) =
        NormedSpace.exp (t • B) := by
      calc
        Complex.ofRealHom.mapMatrix (NormedSpace.exp (t • A)) =
            NormedSpace.exp (Complex.ofRealHom.mapMatrix (t • A)) :=
          NormedSpace.map_exp Complex.ofRealHom.mapMatrix hc (t • A)
        _ = _ := congrArg (fun C : Matrix (Fin n) (Fin n) ℂ => NormedSpace.exp C) hm
    rw [← hmap]
    exact (RingHom.map_mulVec (algebraMap ℝ ℂ) _ _ i).symm
  have hpart (w : Fin n → ℝ) :
      Tendsto (fun t : ℝ => ((NormedSpace.exp (t • A) *ᵥ w) i : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Pi.zero_apply, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp (((continuous_apply i).tendsto 0).comp (h w))
  have hsum := (hpart r).add ((hpart s).const_mul Complex.I)
  have hlim : Tendsto (fun t : ℝ => (NormedSpace.exp (t • B) *ᵥ v) i) atTop (𝓝 0) := by
    simpa only [hv', Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hcast, mul_zero, add_zero] using hsum
  have hnorm : Tendsto (fun t : ℝ => ‖(NormedSpace.exp (t • B) *ᵥ v) i‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hlim
  by_contra! hμ'
  have hle : ∀ᶠ t : ℝ in atTop, ‖v i‖ ≤ ‖(NormedSpace.exp (t • B) *ᵥ v) i‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [exp_mulVec_eigenmode hmode t, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_exp]
    have hre : ((t : ℂ) * μ).re = t * μ.re := by simp [Complex.mul_re]
    rw [hre]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg ht hμ'))
  exact (not_le_of_gt (norm_pos_iff.mpr hi)) (ge_of_tendsto hnorm hle)

private theorem exists_bound_iff_of_comparable (A : Matrix (Fin n) (Fin n) ℝ)
    (N : (Fin n → ℝ) → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : ∀ v, a * ‖v‖ ≤ N v) (hu : ∀ v, N v ≤ b * ‖v‖) :
    (∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ v : Fin n → ℝ,
      N (NormedSpace.exp (t • A) *ᵥ v) ≤ M * Real.exp (-(c * t)) * N v) ↔
    (∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ v : Fin n → ℝ,
      ‖NormedSpace.exp (t • A) *ᵥ v‖ ≤ M * Real.exp (-(c * t)) * ‖v‖) := by
  constructor
  · rintro ⟨M, c, hM, hc, h⟩
    refine ⟨M * b / a, c, div_pos (mul_pos hM hb) ha, hc, fun t ht v => ?_⟩
    have hq := calc
      a * ‖NormedSpace.exp (t • A) *ᵥ v‖ ≤ N (NormedSpace.exp (t • A) *ᵥ v) := hl _
      _ ≤ M * Real.exp (-(c * t)) * N v := h t ht v
      _ ≤ M * Real.exp (-(c * t)) * (b * ‖v‖) :=
        mul_le_mul_of_nonneg_left (hu _) (mul_pos hM (Real.exp_pos _)).le
    calc
      ‖NormedSpace.exp (t • A) *ᵥ v‖ ≤ M * Real.exp (-(c * t)) * (b * ‖v‖) / a :=
        (le_div_iff₀ ha).2 (by simpa only [mul_comm _ a] using hq)
      _ = _ := by ring
  · rintro ⟨M, c, hM, hc, h⟩
    refine ⟨b * M / a, c, div_pos (mul_pos hb hM) ha, hc, fun t ht v => ?_⟩
    have hv : ‖v‖ ≤ N v / a := (le_div_iff₀ ha).2 (by simpa only [mul_comm _ a] using hl v)
    calc
      N (NormedSpace.exp (t • A) *ᵥ v) ≤ b * ‖NormedSpace.exp (t • A) *ᵥ v‖ := hu _
      _ ≤ b * (M * Real.exp (-(c * t)) * ‖v‖) := mul_le_mul_of_nonneg_left (h t ht v) hb.le
      _ ≤ b * (M * Real.exp (-(c * t)) * (N v / a)) := by gcongr
      _ = _ := by ring

/-- **Exponential stability of a real constant matrix.** The Hurwitz condition, an exponential
semigroup bound with positive constants, and convergence to zero of every real solution on
positive times are equivalent. The bound can be measured by any `N` with positive two-sided
comparison constants against the maximum norm, so it holds for every norm on the finite-dimensional
state space. The final condition assumes the differential equation only at `t > 0`. -/
theorem linear_differential_stability_criterion (A : Matrix (Fin n) (Fin n) ℝ)
    (N : (Fin n → ℝ) → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : ∀ v, a * ‖v‖ ≤ N v) (hu : ∀ v, N v ≤ b * ‖v‖) :
    List.TFAE [A.IsHurwitz,
      ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ v : Fin n → ℝ,
        N (NormedSpace.exp (t • A) *ᵥ v) ≤ M * Real.exp (-(c * t)) * N v,
      ∀ x : ℝ → Fin n → ℝ, (∀ t : ℝ, 0 < t → HasDerivAt x (A *ᵥ x t) t) →
        Tendsto x atTop (𝓝 0)] := by
  have hN := exists_bound_iff_of_comparable A N ha hb hl hu
  tfae_have 1 → 2 := fun h => hN.mpr h.exists_norm_exp_smul_mulVec_le
  tfae_have 1 → 3 := by
    intro h x hx
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply MathlibExt.Analysis.LinearStabilityWanted.Analysis.ODE.linear_ode_asymptotic_stability
      n A _ x hx
    simpa only [Matrix.IsHurwitz, Module.End.hasEigenvalue_iff_mem_spectrum,
      Matrix.spectrum_toLin'] using h
  tfae_have 2 → 1 := by
    intro h
    obtain ⟨M, c, _, hc, h⟩ := hN.mp h
    apply isHurwitz_of_orbit_decay A
    intro v
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlim : Tendsto (fun t : ℝ => Real.exp (-(c * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (by
      simpa using (hlim.const_mul M).mul_const ‖v‖)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using h t ht v
  tfae_have 3 → 1 := by
    intro h
    exact isHurwitz_of_orbit_decay A fun v => h _ fun t _ => hasDerivAt_exp_mulVec A v t
  tfae_finish

end MathlibExt.Analysis.ODE.LinearDifferentialStability
