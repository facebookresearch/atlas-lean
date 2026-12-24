/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.ConsumerResourceInvasion
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Domains.Biology.Dynamics.HurwitzStability
import Mathlib.Analysis.Calculus.FDeriv.Mul
import MathlibExt.Analysis.ODE.LinearizedInstability
import MathlibExt.LinearAlgebra.Matrix.TriangularHurwitz

/-!
# Tumour-free stability in the dendritic-cell and cytokine model

At the tumour-free equilibrium the six linearized rates appear on the diagonal of a lower
triangular matrix. The tumour and T-cell rates can change sign independently. We apply
linearized stability and instability to the integer-order ODE on the full real state space.

## References

* The ATLAS page *Tumour-free threshold of a dendritic-cell–cytokine–anti-PD-L1 tumour model*
  (Model, Tumour-free equilibrium and Proposition) cites [K. S. Nisar et al., *Fractional order
  cancer model infection in human with CD8+ T cells and anti-PD-L1 therapy: simulations and
  control strategy* (model (1), D₁, R₀ and Theorem 1) (not read; unverified)][nisar2024fractional].
-/

namespace WantedExt.Biology.Dynamics.DendriticCellTumour

open Domains.Biology.Ecology.ConsumerResourceInvasion
  (IsLocallyAsymptoticallyStableOn IsLyapunovStableOn)
open Polynomial (X C)
open MathlibExt.Analysis.ODE Set

private abbrev State := Fin 6 → ℝ

-- A positive diagonal entry gives an escaping solution segment. Starting inside the escape
-- radius ensures that its endpoint has strictly positive time.
set_option backward.isDefEq.respectTransparency false in
private lemma unstable_of_positive {F : State → State} {p : State} {J : Matrix (Fin 6) (Fin 6) ℝ}
    (he : F p = 0) (hF : ContDiff ℝ 1 F)
    (hJ : HasFDerivAt F (LinearMap.toContinuousLinearMap J.toLin') p) (htri : J.IsLowerTriangular)
    {i : Fin 6} (hi : 0 < J i i) : ¬ IsLyapunovStableOn F univ p := by
  have tri : (J.map (algebraMap ℝ ℂ)).IsLowerTriangular := fun _ _ hij => by simp [htri hij]
  obtain ⟨ε, hε, escape⟩ := LinearizedInstability.exists_unstable_of_hasFDerivAt he hF hJ
    ⟨_, tri.mem_spectrum_iff.mpr ⟨i, rfl⟩, by simpa using hi⟩
  intro stable
  obtain ⟨η, hη, inside⟩ := stable ε hε
  obtain ⟨y, hy, T, hT, u, hu, du, outside⟩ := escape (min η ε) (lt_min hη hε)
  obtain ⟨hyη, hyε⟩ := lt_min_iff.mp hy
  have hpos : 0 < T := hT.lt_of_ne fun h => hyε.not_ge (by simpa [← h, hu] using outside)
  exact outside.not_gt (inside T hpos u
    (fun t ht => (du t ht).hasDerivWithinAt.hasFDerivWithinAt.hasMFDerivWithinAt)
    (mem_univ _) (hu ▸ hyη) T (right_mem_Icc.mpr hT))

public section

-- Positivity is part of the model even for parameters whose signs the proof does not need.
set_option linter.unusedVariables false in
/-- **Tumour-free threshold.** For positive parameters, put `s = ω + λ` and `R₀ = μρ/(κs)`.
The integer-order system `x' = F(x)` on `x = (T, C, D, I₂, I₁₂, Z)` has rates
`T' = αT(1 - βT) - γT - φCT`, `C' = φCT + ρCD - κC`, `D' = μ - ρCD - sD`,
`I₂' = λD - dI₂`, `I₁₂' = dI₂ - ψI₁₂` and `Z' = ψI₁₂ - aZ`. It has equilibrium
`E₀ = (0, 0, μ/s, λμ/(ds), λμ/(ψs), λμ/(as))`. Its Jacobian there is lower triangular with
ordered diagonal `α - γ`, `μρ/s - κ = κ(R₀ - 1)`, `-s`, `-d`, `-ψ`, `-a`. These are its
eigenvalues with algebraic multiplicity, as expressed by the characteristic polynomial.

In `ℝ⁶`, if `α < γ` and `R₀ < 1`, the equilibrium is Lyapunov stable and every sufficiently
nearby initial point admits a forward solution, with all such solutions converging to `E₀`.
If `α > γ` or `R₀ > 1`, Lyapunov stability fails. The two tests follow the ATLAS page's
Proposition: the tumour direction is tested separately from the T-cell threshold.

Source: ATLAS, *Tumour-free threshold of a dendritic-cell–cytokine–anti-PD-L1 tumour model*
(Model, Tumour-free equilibrium and Proposition), citing [K. S. Nisar et al., *Fractional order
cancer model infection in human with CD8+ T cells and anti-PD-L1 therapy: simulations and control
strategy*, Scientific Reports 14 (2024)
(model (1), D₁, R₀ and Theorem 1) (not read; unverified)][nisar2024fractional]. The corrected
two-condition test is not attributed to the paper. -/
@[nolint unusedArguments]
theorem tumourFree_threshold (α β γ φ ρ κ μ ω lam d ψ a : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hφ : 0 < φ) (hρ : 0 < ρ) (hκ : 0 < κ)
    (hμ : 0 < μ) (hω : 0 < ω) (hlam : 0 < lam) (hd : 0 < d) (hψ : 0 < ψ) (ha : 0 < a) :
    let s := ω + lam
    let F : (Fin 6 → ℝ) → Fin 6 → ℝ := fun x =>
      ![α * x 0 * (1 - β * x 0) - γ * x 0 - φ * x 1 * x 0,
        φ * x 1 * x 0 + ρ * x 1 * x 2 - κ * x 1,
        μ - ρ * x 1 * x 2 - s * x 2,
        lam * x 2 - d * x 3,
        d * x 3 - ψ * x 4,
        ψ * x 4 - a * x 5]
    let E₀ := ![0, 0, μ / s, lam * μ / (d * s), lam * μ / (ψ * s), lam * μ / (a * s)]
    let R₀ := μ * ρ / (κ * s)
    let J := (fderiv ℝ F E₀).toLinearMap.toMatrix'
    let rates := ![α - γ, μ * ρ / s - κ, -s, -d, -ψ, -a]
    F E₀ = 0 ∧ J.IsLowerTriangular ∧ J.diag = rates ∧
      J.charpoly = ∏ i : Fin 6, (X - C (rates i)) ∧
      μ * ρ / s - κ = κ * (R₀ - 1) ∧
      (α < γ ∧ R₀ < 1 → IsLocallyAsymptoticallyStableOn F Set.univ E₀) ∧
      (γ < α ∨ 1 < R₀ → ¬ IsLyapunovStableOn F Set.univ E₀) := by
  intro s F E₀ R₀ J rates
  have hs : 0 < s := add_pos hω hlam
  have he : F E₀ = 0 := by
    ext i
    fin_cases i <;> simp [F, E₀] <;> field_simp <;> ring
  have smooth : ContDiff ℝ 1 F := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [F] <;> fun_prop
  have deriv : HasFDerivAt F (LinearMap.toContinuousLinearMap J.toLin') E₀ := by
    simp only [J, Matrix.toLin'_toMatrix']
    exact (smooth.differentiable one_ne_zero E₀).hasFDerivAt
  have action (v : Fin 6 → ℝ) : fderiv ℝ F E₀ v =
      ![(α - γ) * v 0, (μ * ρ / s - κ) * v 1, -(ρ * (μ / s)) * v 1 - s * v 2,
        lam * v 2 - d * v 3, d * v 3 - ψ * v 4, ψ * v 4 - a * v 5] := by
    have row (i : Fin 6) : (fderiv ℝ F E₀ v) i = fderiv ℝ (fun x => F x i) E₀ v := by
      rw [fderiv_apply (smooth.differentiable one_ne_zero E₀)]
      rfl
    ext i
    rw [row]
    fin_cases i <;>
      simp (disch := fun_prop) [F, E₀, fderiv_fun_sub, fderiv_fun_add, fderiv_fun_mul,
        (hasFDerivAt_apply (𝕜 := ℝ) _ _).fderiv, smul_eq_mul] <;> ring
  have entry (i j : Fin 6) : J i j = (fderiv ℝ F E₀ (Pi.single j 1)) i := by
    simp [J, LinearMap.toMatrix'_apply]
  have tri : J.IsLowerTriangular := by
    intro i j hij
    rw [entry, action]
    have zero (k : Fin 6) (hk : k ≤ i) : (Pi.single j 1 : Fin 6 → ℝ) k = 0 :=
      Pi.single_eq_of_ne (hk.trans_lt (show i < j from hij)).ne _
    fin_cases i <;> simp (disch := decide) [zero]
  have diag : J.diag = rates := by
    ext i
    change J i i = rates i
    rw [entry, action]
    fin_cases i <;> simp [rates]
  have factor : μ * ρ / s - κ = κ * (R₀ - 1) := by
    dsimp [R₀]
    field_simp
  have rate (i : Fin 6) : J i i = rates i := congrFun diag i
  refine ⟨he, tri, diag, ?_, factor, ?_, ?_⟩
  · simp [Matrix.charpoly, Matrix.det_of_isLowerTriangular _ tri.charmatrix,
      Matrix.charmatrix_apply_eq, rate]
  · rintro ⟨hαγ, hR⟩
    apply IsLocallyAsymptoticallyStableOn.of_isHurwitz (mem_univ _) he smooth
    apply tri.isHurwitz_iff.mpr
    intro i
    rw [rate]
    have hc : μ * ρ / s - κ < 0 := factor.trans_lt (mul_neg_of_pos_of_neg hκ (sub_neg.mpr hR))
    fin_cases i
    exacts [sub_neg.mpr hαγ, hc, neg_neg_of_pos hs, neg_neg_of_pos hd, neg_neg_of_pos hψ,
      neg_neg_of_pos ha]
  · intro h
    rcases h with hT | hC
    · apply unstable_of_positive he smooth deriv tri (i := 0)
      simpa [rate, rates] using sub_pos.mpr hT
    · apply unstable_of_positive he smooth deriv tri (i := 1)
      rw [rate]
      change 0 < μ * ρ / s - κ
      rw [factor]
      exact mul_pos hκ (sub_pos.mpr hC)

end

end WantedExt.Biology.Dynamics.DendriticCellTumour
