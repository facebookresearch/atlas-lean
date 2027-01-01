/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Neumann modes of the reaction–diffusion SIRS model

`Params.linearize` computes the Jacobian of the reaction field with a variable total
population. `Params.zeroMode` gives spectral stability at the disease-free equilibrium
below the threshold. The spectral test includes the homogeneous mode, in which changing
the total population gives a zero eigenvalue.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Epidemiology.SIRS.Modes

open Matrix

/-- Susceptible, infected and recovered densities, in that order. -/
abbrev Vec := Fin 3 → ℝ

/-- Constant positive reaction rates and diffusion coefficients of the SIRS model. -/
structure Params where
  /-- Infection rate. -/
  β : ℝ
  /-- Recovery rate. -/
  γ : ℝ
  /-- Common birth and death rate. -/
  μ : ℝ
  /-- Rate of loss of immunity. -/
  κ : ℝ
  /-- Diffusion coefficients in the order of the state coordinates. -/
  D : Vec
  /-- Every rate and diffusion coefficient is strictly positive. -/
  pos : 0 < β ∧ 0 < γ ∧ 0 < μ ∧ 0 < κ ∧ ∀ i, 0 < D i

namespace Params

variable (p : Params)

/-- SIRS reaction field with incidence `β S I / (S + I + R)`. The quotient uses Lean's
zero convention at zero total; the linearization below requires a positive total. -/
def F (x : Vec) : Vec :=
  let y := x 0 + x 1 + x 2
  let f := p.β * x 0 * x 1 / y
  ![p.μ * (y - x 0) - f + p.κ * x 2, f - (p.γ + p.μ) * x 1, p.γ * x 1 - (p.κ + p.μ) * x 2]

/-- Matrix of the Fréchet derivative of the reaction field in the coordinate basis. -/
def J (x : Vec) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  fderiv ℝ p.F x (Pi.single j 1) i

/-- The mode matrix for an eigenvalue `u` of the negative Neumann Laplacian. -/
def shifted (x : Vec) (u : ℝ) := p.J x - u • diagonal p.D

/-- The reaction field is differentiable and every mode matrix for a nonnegative real
parameter has complex spectrum in the closed left half-plane. -/
def stable (x : Vec) : Prop := DifferentiableAt ℝ p.F x ∧ ∀ u : ℝ, 0 ≤ u →
  ∀ z ∈ spectrum ℂ ((p.shifted x u).map Complex.ofReal), z.re ≤ 0

/-- At a state of positive total `M`, the incidence gradient is `(q - v, s - v, -v)`
where `q = β I / M`, `s = β S / M` and `v = s I / M`. The field is differentiable there
with the following reaction Jacobian. -/
theorem linearize (x : Vec) (M : ℝ) (ht : x 0 + x 1 + x 2 = M) (hM : 0 < M) :
    let q := p.β * x 1 / M
    let s := p.β * x 0 / M
    let v := s * x 1 / M
    DifferentiableAt ℝ p.F x ∧
      p.J x = !![v - q, p.μ - s + v, p.κ + p.μ + v;
                 q - v, s - v - (p.γ + p.μ), -v;
                 0, p.γ, -(p.κ + p.μ)] := by
  let e (i : Fin 3) : Vec →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he (i : Fin 3) : HasFDerivAt (fun y : Vec => y i) (e i) x :=
    hasFDerivAt_apply i x
  let total := e 0 + e 1 + e 2
  have ht' := ((he 0).fun_add (he 1)).fun_add (he 2)
  have hi := (hasDerivAt_inv (ht.trans_ne hM.ne')).comp_hasFDerivAt x ht'
  let df := (p.β * x 0 * x 1) • (-(M ^ 2)⁻¹ • total) +
    M⁻¹ • ((p.β * x 0) • e 1 + x 1 • (p.β • e 0))
  have hf : HasFDerivAt (fun y : Vec => p.β * y 0 * y 1 / (y 0 + y 1 + y 2)) df x := by
    simpa only [df, total, div_eq_mul_inv, Function.comp_def, ht] using
      (((he 0).const_mul p.β).fun_mul (he 1)).fun_mul hi
  let rows : Fin 3 → Vec →L[ℝ] ℝ :=
    ![p.μ • (total - e 0) - df + p.κ • e 2, df - (p.γ + p.μ) • e 1,
      p.γ • e 1 - (p.κ + p.μ) • e 2]
  have hd : HasFDerivAt p.F (ContinuousLinearMap.pi rows) x := by
    apply (hasFDerivAt_pi (φ := fun i y => p.F y i) (φ' := rows)).mpr
    intro i
    fin_cases i
    · exact ((((ht'.fun_sub (he 0)).const_mul p.μ).fun_sub hf).fun_add ((he 2).const_mul p.κ))
    · exact hf.fun_sub ((he 1).const_mul (p.γ + p.μ))
    · exact ((he 1).const_mul p.γ).fun_sub ((he 2).const_mul (p.κ + p.μ))
  refine ⟨hd.differentiableAt, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, hd.fderiv, rows, df, total, e, div_eq_mul_inv] <;> ring

/-- The disease-free state with total density `M`. -/
def boundary (M : ℝ) : Vec := ![M, 0, 0]

/-- **Disease-free spectral stability.** For constant positive reaction rates and diffusion
coefficients, if `M > 0` and `β / (γ + μ) < 1`, the disease-free state is an equilibrium.
Its reaction field is differentiable there and all eigenvalues of `J - u D` have
nonpositive real part for every `u ≥ 0`. This includes every Neumann mode on a bounded
Lipschitz domain. The spectral conclusion does not require the initial regularity or
classical solution hypotheses and makes no assertion about nonlinear evolution.

Source: Karunia Putra Wijaya, *Estimation of time-space-varying parameters in dengue
epidemic models*, Communication in Biomathematical Sciences 1 (2017), 13,
<https://doi.org/10.5614/cbms.2017.1.1.2>. Published version of arXiv:1711.04341, cited next;
locators there refer to the arXiv version (not read; unverified).

Source: Karunia Putra Wijaya, Thomas Goetz, *Estimation of time-space-varying parameters
in dengue epidemic models*, arXiv (2017). Section 2 (model and estimation problem),
Section 3.1 (standing assumptions), Lemma 3.3.
<https://doi.org/10.48550/arXiv.1711.04341> (not read; unverified). -/
theorem zeroMode (M : ℝ) (hM : 0 < M) (hβ : p.β / (p.γ + p.μ) < 1) :
    p.F (boundary M) = 0 ∧ p.stable (boundary M) := by
  obtain ⟨hd, hj⟩ := p.linearize (boundary M) M (by simp [boundary]) hM
  refine ⟨?_, hd, ?_⟩
  · ext i
    fin_cases i <;> simp [F, boundary]
  intro u hu z hz
  have h := (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz).eq_zero
  rw [Matrix.eval_charpoly, shifted, hj] at h
  have factors :
      (z - ((0 - u * p.D 0 : ℝ) : ℂ)) * (z - ((p.β - (p.γ + p.μ) - u * p.D 1 : ℝ) : ℂ)) *
        (z - ((-(p.κ + p.μ) - u * p.D 2 : ℝ) : ℂ)) = 0 := by
    rw [← h]
    simp [Matrix.det_fin_three, scalar_apply, boundary, hM.ne']
  obtain ⟨_, hg, hm, hk, hD⟩ := p.pos
  have hlt := (div_lt_one (add_pos hg hm)).mp hβ
  have hdiff (i) := mul_nonneg hu (hD i).le
  simp only [mul_eq_zero, sub_eq_zero] at factors
  rcases factors with (rfl | rfl) | rfl <;> rw [Complex.ofReal_re] <;>
    linarith [hdiff 0, hdiff 1, hdiff 2]

end Params
end Domains.Biology.Epidemiology.SIRS.Modes
