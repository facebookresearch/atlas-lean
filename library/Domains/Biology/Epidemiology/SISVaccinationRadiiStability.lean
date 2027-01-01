/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.SISVaccinationRadii
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import MathlibExt.Analysis.ODE.LinearizedInstability

/-!
# Stability of the disease-free equilibrium of the SIS model with vaccination

For the SIS model with vaccination and heterogeneous interaction radii of
`Domains.Biology.Epidemiology.SISVaccinationRadii`, this file computes the Jacobian matrix at the
disease-free equilibrium, which is block lower triangular, and shows that the disease-free
equilibrium is locally exponentially stable when $\mathcal R_0 < 1$ and unstable when
$\mathcal R_0 > 1$.
-/

public section

namespace Domains.Biology.Epidemiology.SISVaccinationRadii

open MathlibExt.Analysis.ODE MathlibExt.Biology.Epidemiology.NextGenerationMatrix
open Matrix Real

variable {m : ℕ}

/-- **Jacobian at the disease-free equilibrium.** For the parameters of the model, write
$\kappa_j = \beta \rho \pi r_j^2$, $s_j^0 = \varphi / (\varphi + \theta(r_j))$,
$F_{jk} = s_j^0 \kappa_j P(r_k)$ and $V = \lambda \mathrm{Id}$, with $\mathrm{Id}$ the identity
matrix. In the coordinates
$(i_1, \dots, i_m, s_1, \dots, s_m)$ the vector field is differentiable at the disease-free
equilibrium with the block lower-triangular Jacobian matrix

$$
J = \begin{pmatrix} F - V & 0 \\ (\lambda - \varphi) \mathrm{Id} - F &
  -\operatorname{diag}(\varphi + \theta(r_j)) \end{pmatrix}.
$$

Source: derived here, for the stability of the disease-free equilibrium that the repository
page [Reproduction number of SIS with vaccination among random walkers with heterogeneous
interaction radii](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/metapopulation-and-mobility-models/sis-vaccination-on-random-walk-contact-networks/reproduction-number-with-heterogeneous-interaction-radii.md) states,
which credits [Xiao-Long Peng, Ze-Qiong Zhang, Junyuan Yang, Zhen Jin, *An SIS epidemic model with
vaccination in a dynamical contact network of mobile individuals with heterogeneous spatial
constraints* (Section 2 (model and Lemma 1), Section 3 (Theorem 2, $\mathcal R_0$ in equation (9)),
Section 4 (Theorems 3, 4 and 5), Section 5 (Theorem 6, persistence))][peng2019sis] (not read;
unverified). -/
theorem hasFDerivAt_diseaseFree (p : Params m) :
    HasFDerivAt (field p) (LinearMap.toContinuousLinearMap (Matrix.toLin' (fromBlocks
      (vecMulVec (fun j => p.φ / (p.φ + p.θ j) * (p.β * p.ρ * π * p.r j ^ 2)) p.P - p.lam • 1) 0
      ((p.lam - p.φ) • 1 -
        vecMulVec (fun j => p.φ / (p.φ + p.θ j) * (p.β * p.ρ * π * p.r j ^ 2)) p.P)
      (-diagonal fun j => p.φ + p.θ j)))) (diseaseFree p) := by
  set x₀ := diseaseFree p with hx₀
  have hsum : HasFDerivAt (fun y : Fin m ⊕ Fin m → ℝ => ∑ k, p.P k * y (.inl k))
      (∑ k, p.P k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ⊕ Fin m => ℝ) (.inl k))
      x₀ := HasFDerivAt.fun_sum fun k _ => (hasFDerivAt_apply (.inl k) x₀).const_mul (p.P k)
  refine hasFDerivAt_pi'.2 fun k => ?_
  cases k with
  | inl j =>
    have h := ((hasFDerivAt_apply (.inl j) x₀).const_mul (-p.lam)).add
      (((hasFDerivAt_apply (.inr j) x₀).mul_const (p.β * p.ρ * π * p.r j ^ 2)).mul hsum)
    convert h using 1
    · funext y
      rw [field_inl]
      rfl
    · ext v
      simp [Matrix.toLin'_apply, fromBlocks_mulVec, Matrix.mulVec, dotProduct, vecMulVec_apply,
        Matrix.sub_apply, Matrix.one_apply, Finset.sum_sub_distrib, Finset.mul_sum, hx₀,
        diseaseFree_inr, diseaseFree_inl, sub_mul]
      simp only [mul_assoc]
      ring
  | inr j =>
    have h := ((((hasFDerivAt_apply (.inl j) x₀).const_mul p.lam).sub
      (((hasFDerivAt_apply (.inr j) x₀).mul_const (p.β * p.ρ * π * p.r j ^ 2)).mul hsum)).sub
      ((hasFDerivAt_apply (.inr j) x₀).const_mul (p.θ j))).add
      (((hasFDerivAt_const (1 : ℝ) x₀).sub (hasFDerivAt_apply (.inr j) x₀)).sub
        (hasFDerivAt_apply (.inl j) x₀) |>.const_mul p.φ)
    convert h using 1
    · funext y
      rw [field_inr]
      rfl
    · ext v
      simp [Matrix.toLin'_apply, fromBlocks_mulVec, Matrix.mulVec, dotProduct, vecMulVec_apply,
        Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply, Finset.sum_sub_distrib,
        Finset.mul_sum, hx₀, diseaseFree_inr, diseaseFree_inl, sub_mul]
      simp only [mul_assoc]
      ring

/-- **Stability of the disease-free equilibrium below the threshold.** For the parameters of the
model with $\mathcal R_0 < 1$, the disease-free equilibrium is locally exponentially stable: there
are $r, C, \alpha > 0$ such that every forward solution $x$ of the model with
$\lVert x(0) - E_0 \rVert < r$ satisfies
$\lVert x(t) - E_0 \rVert \le C e^{-\alpha t} \lVert x(0) - E_0 \rVert$ for all $t \ge 0$.
Reading the page's local asymptotic stability as this local exponential stability, relative to
forward solutions, is introduced here.

Source: as stated on the repository page [Reproduction number of SIS with vaccination among
random walkers with heterogeneous interaction radii](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/metapopulation-and-mobility-models/sis-vaccination-on-random-walk-contact-networks/reproduction-number-with-heterogeneous-interaction-radii.md),
which credits [Xiao-Long Peng, Ze-Qiong Zhang, Junyuan Yang, Zhen Jin, *An SIS epidemic model with
vaccination in a dynamical contact network of mobile individuals with heterogeneous spatial
constraints* (Section 2 (model and Lemma 1), Section 3 (Theorem 2, $\mathcal R_0$ in equation (9)),
Section 4 (Theorems 3, 4 and 5), Section 5 (Theorem 6, persistence))][peng2019sis] (not read;
unverified). -/
theorem diseaseFree_isLocallyExponentiallyStable (p : Params m)
    (hR : reproductionNumber p < 1) :
    IsLocallyExponentiallyStable (field p) (diseaseFree p) := by
  have hF : ∀ i j, 0 ≤ vecMulVec (fun j => p.φ / (p.φ + p.θ j) * (p.β * p.ρ * π * p.r j ^ 2))
      p.P i j := fun i j => by
    have := p.θ_nonneg i; have := p.φ_pos; have := p.β_pos; have := p.ρ_pos
    have := p.P_nonneg j
    rw [vecMulVec_apply]
    positivity
  obtain ⟨δ, K, α, hδ, hK, hα, h⟩ := globalSolution_decay_of_R0_lt_one
    (diseaseFree_spec p).2.1 (hasFDerivAt_diseaseFree p) hF
    (Matrix.isNonsingularMMatrix_smul_one p.lam_pos)
    (Matrix.isNonsingularMMatrix_diagonal fun j => by
      have := p.θ_nonneg j; have := p.φ_pos; positivity).2
    (by rwa [reproductionNumber_eq_R0])
  exact ⟨δ, K, α, hδ, hK, hα, fun x hx h0 t ht => h x hx h0 t ht⟩

-- The escape form is used rather than `¬ IsLyapunovStable`, which would need a forward solution
-- from every nearby state, including states outside the region.

/-- **Instability of the disease-free equilibrium above the threshold.** For the parameters of the
model with $\mathcal R_0 > 1$, the disease-free equilibrium is unstable: there is $\varepsilon > 0$
such that arbitrarily close to it there are initial states from which a solution of the model on
some interval $[0, T]$ reaches distance at least $\varepsilon$ from it. Reading instability as
this escape property is introduced here.

Source: as stated on the repository page [Reproduction number of SIS with vaccination among
random walkers with heterogeneous interaction radii](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/metapopulation-and-mobility-models/sis-vaccination-on-random-walk-contact-networks/reproduction-number-with-heterogeneous-interaction-radii.md),
which credits [Xiao-Long Peng, Ze-Qiong Zhang, Junyuan Yang, Zhen Jin, *An SIS epidemic model with
vaccination in a dynamical contact network of mobile individuals with heterogeneous spatial
constraints* (Section 2 (model and Lemma 1), Section 3 (Theorem 2, $\mathcal R_0$ in equation (9)),
Section 4 (Theorems 3, 4 and 5), Section 5 (Theorem 6, persistence))][peng2019sis] (not read;
unverified). -/
theorem diseaseFree_unstable (p : Params m) (hR : 1 < reproductionNumber p) :
    ∃ ε > 0, ∀ δ > 0, ∃ x₀ : Fin m ⊕ Fin m → ℝ, ‖x₀ - diseaseFree p‖ < δ ∧ ∃ T : ℝ, 0 ≤ T ∧
      ∃ x : ℝ → Fin m ⊕ Fin m → ℝ, x 0 = x₀ ∧
        (∀ t ∈ Set.Icc 0 T, HasDerivAt x (field p (x t)) t) ∧ ε ≤ ‖x T - diseaseFree p‖ := by
  have hF : ∀ i j, 0 ≤ vecMulVec (fun j => p.φ / (p.φ + p.θ j) * (p.β * p.ρ * π * p.r j ^ 2))
      p.P i j := fun i j => by
    have := p.θ_nonneg i; have := p.φ_pos; have := p.β_pos; have := p.ρ_pos
    have := p.P_nonneg j
    rw [vecMulVec_apply]
    positivity
  have hC1 : ContDiff ℝ 1 (field p) := by
    refine contDiff_pi.2 fun k => ?_
    cases k with
    | inl j => simp only [field_inl]; fun_prop
    | inr j => simp only [field_inr]; fun_prop
  exact LinearizedInstability.exists_unstable_of_hasFDerivAt (diseaseFree_spec p).2.1 hC1
    (hasFDerivAt_diseaseFree p) (exists_re_pos_jacobian_of_one_lt_R0 _ _ hF
      (Matrix.isNonsingularMMatrix_smul_one p.lam_pos) (by rwa [reproductionNumber_eq_R0]))

end Domains.Biology.Epidemiology.SISVaccinationRadii
