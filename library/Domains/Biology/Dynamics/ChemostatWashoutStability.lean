/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Chemostat
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Domains.Biology.Dynamics.PlanarStability
import MathlibExt.Analysis.ODE.LinearizedStability
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Exponential attraction to chemostat washout

For positive Monod parameters, dilution rate, feed substrate concentration and yield, we
compute the Jacobian and its complex spectrum at washout. Above the critical dilution rate
we apply the conditional linearized stability principle in the maximum norm. At the
critical rate the Jacobian has a zero eigenvalue and is not Hurwitz.

## References

* James B. Rawlings and John G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
  2nd ed., paperback, seventh printing (November 2026), Nob Hill Publishing, §10.5,
  Eq. (10.18) and the washout stability discussion (pp. 596–597), and Exercise 10.7 (p. 615).
  https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/
* `MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt`, the conditional
  form of Lyapunov's indirect method (compare H. K. Khalil, *Nonlinear Systems*, 3rd ed.,
  Prentice Hall, 2002, §4.3, Theorem 4.7).
-/

public section

open Matrix
open MathlibExt.Analysis.ODE.LinearizedStability (globalSolution_decay_of_hasFDerivAt)
open MathlibExt.Biology.Dynamics.MichaelisMenten (mmRate)

namespace Domains.Biology.Dynamics.Chemostat

/-- **Exponential attraction to chemostat washout above the critical dilution rate.** For
`μm, Ks, D, Sf, y > 0`, let `μ(S) = μm S / (Ks + S)` be the Monod rate, `Dc = μ(Sf)`
the critical dilution rate and `w = (0, Sf)` the washout state. The chemostat field is
Fréchet differentiable at `w` with Jacobian `J = [[Dc - D, 0], [-Dc / y, -D]]` in
biomass, substrate order. Its complex eigenvalues are exactly `Dc - D` and `-D`.
If `D > Dc`, the trace is negative, the determinant is `-D * (Dc - D) > 0`, and `J` is Hurwitz.
There are then `δ, C, α > 0` such that every solution `x` defined and solving the ODE for all
`t ≥ 0` with `‖x 0 - w‖ < δ` satisfies `‖x t - w‖ ≤ C * exp (-(α * t)) * ‖x 0 - w‖`
for all `t ≥ 0`, in the maximum norm on the full real state space. The rate uses real
field division (`μ(-Ks) = 0`); the denominator is positive at `w`. This estimate assumes
forward solution existence and does not prove it. If `D = Dc`, zero is an eigenvalue and
`J` is not Hurwitz.

The negative lower-left entry comes from the substrate balance of Rawlings and Ekerdt,
*Chemical Reactor Analysis and Design Fundamentals*, 2nd ed., seventh printing, §10.5,
Eq. (10.18), p. 596, rather than the opposite sign printed in Exercise 10.7 (p. 615). -/
theorem washout_linearization_and_exponential_decay {μm Ks D Sf y : ℝ}
    (hμm : 0 < μm) (hKs : 0 < Ks) (hD : 0 < D) (hSf : 0 < Sf) (hy : 0 < y) :
    let Dc := mmRate μm Ks Sf
    let F := vectorField (mmRate μm Ks) D Sf y
    let w : Fin 2 → ℝ := ![0, Sf]
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![Dc - D, 0; -Dc / y, -D]
    HasFDerivAt F (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) w ∧
      (∀ z : ℂ, z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔ z = ↑(Dc - D) ∨ z = ↑(-D)) ∧
      (Dc < D → J.trace < 0 ∧ J.det = -D * (Dc - D) ∧ 0 < J.det ∧ J.IsHurwitz ∧
        ∃ δ C α : ℝ, 0 < δ ∧ 0 < C ∧ 0 < α ∧ ∀ x : ℝ → Fin 2 → ℝ,
          (∀ t, 0 ≤ t → HasDerivAt x (F (x t)) t) → ‖x 0 - w‖ < δ →
            ∀ t, 0 ≤ t → ‖x t - w‖ ≤ C * Real.exp (-(α * t)) * ‖x 0 - w‖) ∧
      (D = Dc → (0 : ℂ) ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ∧ ¬ J.IsHurwitz) := by
  intro Dc F w J
  have hX := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) w
  have hS := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) w
  have hμ : DifferentiableAt ℝ (fun x : Fin 2 → ℝ ↦ mmRate μm Ks (x 1)) w := by
    have hden : Ks + w 1 ≠ 0 := by simpa [w] using (add_pos hKs hSf).ne'
    have hnum : DifferentiableAt ℝ (fun x : Fin 2 → ℝ ↦ μm * x 1) w :=
      hS.differentiableAt.const_mul μm
    have hinv : DifferentiableAt ℝ (fun x : Fin 2 → ℝ ↦ (Ks + x 1)⁻¹) w :=
      (hS.differentiableAt.const_add Ks).fun_inv hden
    simpa only [mmRate, div_eq_mul_inv] using hnum.fun_mul hinv
  have hJ : HasFDerivAt F (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) w := by
    apply hasFDerivAt_pi'.2
    intro i
    fin_cases i
    · change HasFDerivAt (fun x ↦ F x 0) _ w
      simp only [F, vectorField_apply_zero]
      convert (hμ.hasFDerivAt.sub_const D).mul hX using 1
      ext v
      simp [J, Dc, w, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    · change HasFDerivAt (fun x ↦ F x 1) _ w
      simp only [F, vectorField_apply_one, div_eq_mul_inv]
      convert (hS.const_sub Sf |>.const_mul D).sub ((hμ.hasFDerivAt.mul hX).mul_const y⁻¹) using 1
      ext v
      simp [J, Dc, w, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two, div_eq_mul_inv]
      ring
  have htrace : J.trace = (Dc - D) + (-D) := by simp [J, Matrix.trace_fin_two]
  have hdet : J.det = -D * (Dc - D) := by simp [J, Matrix.det_fin_two, mul_comm]
  have hspectrum (z : ℂ) :
      z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔ z = ↑(Dc - D) ∨ z = ↑(-D) := by
    rw [MathlibExt.Biology.Dynamics.PlanarStability.mem_spectrum_iff_isCharRoot,
      MathlibExt.Biology.Dynamics.PlanarStability.IsCharRoot, htrace, hdet]
    have hfactor : z ^ 2 - (↑((Dc - D) + (-D)) : ℂ) * z + ↑(-D * (Dc - D)) =
        (z - ↑(Dc - D)) * (z - ↑(-D)) := by push_cast; ring
    rw [hfactor, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  refine ⟨hJ, hspectrum, ?_, ?_⟩
  · intro hDcrit
    have hτ : J.trace < 0 := by rw [htrace]; linarith
    have hΔ : 0 < J.det := by
      rw [hdet]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos hD) (sub_neg.2 hDcrit)
    have hHurwitz :=
      (MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos J).2 ⟨hτ, hΔ⟩
    have hw : F w = 0 := (equilibria_and_washout_threshold hμm hKs hSf hy).2.1 D hD
    refine ⟨hτ, hdet, hΔ, hHurwitz, ?_⟩
    exact globalSolution_decay_of_hasFDerivAt hw hJ hHurwitz
  · intro hDcrit
    have hz := (hspectrum 0).2 (Or.inl (by rw [hDcrit, sub_self, Complex.ofReal_zero]))
    exact ⟨hz, fun h ↦ (lt_irrefl (0 : ℝ)) (by simpa using h 0 hz)⟩

end Domains.Biology.Dynamics.Chemostat
