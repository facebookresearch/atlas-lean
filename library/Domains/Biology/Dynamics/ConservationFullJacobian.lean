/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Domains.Biology.Dynamics.SystemsBiology
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Pi

/-!
# Conservation laws make the full metabolic Jacobian singular

At every state where the rate laws are differentiable, a nonzero conservation
relation annihilates the full Jacobian `N ε'`, which is therefore singular, so no
regular steady state exists.

`conservation_fullJacobian_singular` proves the wanted statement of that name, and it and
`unscaledElasticity` keep their full names, so the pages that link them are unchanged.

## Implementation notes

A nonzero conservation relation `ℓ₀` gives `ℓ₀ ᵥ* (N * ε') = (ℓ₀ ᵥ* N) ᵥ* ε' = 0`, so the
determinant vanishes by Mathlib's `Matrix.exists_vecMul_eq_zero_iff`. The map in
`IsRegularSteadyState.regular` is `δ ↦ (N * ε') *ᵥ δ`, by linearity of the derivative
(`LinearMap.pi_apply_eq_sum_univ`), so its injectivity would make `N * ε'` a unit
(`Matrix.mulVec_injective_iff_isUnit`), against the vanishing determinant.
-/

@[expose] public section

namespace WantedExt.Biology.ConservationFullJacobianWanted

open scoped Matrix
open MathlibExt.Biology.Dynamics.SystemsBiology

/-- The unscaled elasticity matrix `ε'(e, s)` with entries
`ε' i m = e i * ∂(f i)/∂sₘ`: the enzyme level times the partial derivative of the
`i`-th rate law along the `m`-th coordinate. -/
noncomputable def unscaledElasticity {M R : Type*} [DecidableEq M]
    (f : R → (M → ℝ) → ℝ) (e : R → ℝ) (s : M → ℝ) : Matrix R M ℝ :=
  fun i m => e i * fderiv ℝ (f i) s (Pi.single m 1)

-- The statement keeps the wanted statement's binders verbatim, `[DecidableEq R]` included.
set_option linter.unusedDecidableInType false in
/-- **Conservation laws make the full Jacobian singular.** Let `M` and `R` be finite
and `N : Matrix M R ℝ` a stoichiometric matrix with `rank N < |M|`, equivalently
with some nonzero conservation relation `ℓ : M → ℝ` satisfying `ℓ ᵥ* N = 0`
(taken as the hypothesis). Let `f i : (M → ℝ) → ℝ` be rate laws with fluxes
`v i = e i * f i s` (`flux`). Then for every `e : R → ℝ` and every `s` at which all
`f i` are differentiable, the square full Jacobian `N * ε'(e, s)` has its image in
the image of `N` — stated both pointwise
(`∀ δ, ∃ w, (N * ε') *ᵥ δ = N *ᵥ w`) and as a range inclusion
(`LinearMap.range (N * ε').mulVecLin ≤ LinearMap.range N.mulVecLin`) —, every
conservation relation annihilates it (`ℓ ᵥ* (N * ε') = 0`), and it is singular
(`Matrix.det (N * ε') = 0`). Consequently no map `σ : (R → ℝ) → M → ℝ` is a
regular steady state (`IsRegularSteadyState`) at any `e₀`, since the required
injectivity of `δ ↦ N *ᵥ (e₀ ⊙ f'(σ e₀) δ)` fails. Finiteness is the page's
hypothesis; the `DecidableEq` instances are the standard Lean requirements for
`Matrix.det` and coordinate partials.

Source: E. Feliu and C. Wiuf, "Preclusion of switch behavior in networks with
mass-action kinetics", Applied Mathematics and Computation 219 (2012), 1449–1467,
Lemma 4.5 (conservation vectors annihilate the Jacobian) and Remark 4.15 (the result
also holds for general differentiable kinetics),
https://web.math.ku.dk/~pbx512/journalWiuf/applMathComput219.pdf, applied to the
vector field `s ↦ N *ᵥ flux f e s` with `e` fixed; K. Smallbone, E. Simeonidis,
N. Swainston and P. Mendes, "Towards a genome-scale kinetic model of cellular
metabolism", BMC Systems Biology 4 (2010), article 6, Methods, "Control analysis",
Equation (6), https://doi.org/10.1186/1752-0509-4-6. -/
@[nolint unusedArguments]
public theorem conservation_fullJacobian_singular
    {M R : Type*} [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R]
    (N : Matrix M R ℝ) (f : R → (M → ℝ) → ℝ) :
    (∃ ℓ : M → ℝ, ℓ ≠ 0 ∧ ℓ ᵥ* N = 0) →
    (∀ (e : R → ℝ) (s : M → ℝ), (∀ i, DifferentiableAt ℝ (f i) s) →
      ∀ ℓ : M → ℝ, ℓ ᵥ* N = 0 →
        (∀ δ : M → ℝ, ∃ w : R → ℝ,
          (N * unscaledElasticity f e s) *ᵥ δ = N *ᵥ w) ∧
        LinearMap.range (N * unscaledElasticity f e s).mulVecLin ≤
          LinearMap.range N.mulVecLin ∧
        ℓ ᵥ* (N * unscaledElasticity f e s) = 0 ∧
        Matrix.det (N * unscaledElasticity f e s) = 0) ∧
    ∀ (σ : (R → ℝ) → M → ℝ) (e₀ : R → ℝ), ¬ IsRegularSteadyState N f σ e₀ := by
  rintro ⟨ℓ₀, hℓ₀, hℓ₀N⟩
  have hdet (e : R → ℝ) (s : M → ℝ) : Matrix.det (N * unscaledElasticity f e s) = 0 :=
    Matrix.exists_vecMul_eq_zero_iff.mp
      ⟨ℓ₀, hℓ₀, by rw [← Matrix.vecMul_vecMul, hℓ₀N, Matrix.zero_vecMul]⟩
  -- The full Jacobian applied to `δ` is `N` applied to `e ⊙ f'(s) δ`, by linearity of `f'(s)`.
  have hjac (e : R → ℝ) (s δ : M → ℝ) : (N * unscaledElasticity f e s) *ᵥ δ =
      N *ᵥ fun i => e i * fderiv ℝ (f i) s δ := by
    rw [← Matrix.mulVec_mulVec]
    congr 1
    ext i
    rw [show fderiv ℝ (f i) s δ = (fderiv ℝ (f i) s).toLinearMap δ from rfl,
      LinearMap.pi_apply_eq_sum_univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm : (fun j => if m = j then (1 : ℝ) else 0) = Pi.single m 1 := by
      ext j
      simp [Pi.single_apply, eq_comm]
    simp only [unscaledElasticity, hm, ContinuousLinearMap.coe_coe, smul_eq_mul]
    ring
  refine ⟨fun e s _ ℓ hℓ => ⟨fun δ => ⟨_, (Matrix.mulVec_mulVec _ _ _).symm⟩, ?_, ?_, hdet e s⟩, ?_⟩
  · rintro _ ⟨δ, rfl⟩
    exact ⟨unscaledElasticity f e s *ᵥ δ, by simp [Matrix.mulVec_mulVec]⟩
  · rw [← Matrix.vecMul_vecMul, hℓ, Matrix.zero_vecMul]
  · intro σ e₀ h
    have hinj : Function.Injective (N * unscaledElasticity f e₀ (σ e₀)).mulVec := by
      intro a b hab
      apply h.regular
      simpa only [hjac] using hab
    have hu := Matrix.mulVec_injective_iff_isUnit.mp hinj
    rw [Matrix.isUnit_iff_isUnit_det, hdet e₀ (σ e₀)] at hu
    exact not_isUnit_zero hu

end WantedExt.Biology.ConservationFullJacobianWanted
