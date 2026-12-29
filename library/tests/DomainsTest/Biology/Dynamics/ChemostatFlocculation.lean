/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ChemostatFlocculation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tests for the chemostat with flocculation

These tests use only the public API of the module, through its unfolding lemmas. Concrete values
of the vector fields and of `μ`, `d` and `p`; the identity
`u' + v' = (f(S) - D₀) u + (g(S) - D₁) v` of the full field, for all parameters and states;
the balance `a (u + v) u = b v` at `u = p(x) x`, `v = (1 - p(x)) x`, for `b + a x ≠ 0`; `⊤` as
a break-even level when no `s ≥ 0` solves `h s = c`; a state with `x = 0` is not a positive
equilibrium; a Jacobian matrix at one point; a growth rate `μ(S, x) = S / (1 + x)` and a
removal rate `d(x) = (1 + x / 2) / (1 + x)` satisfying the hypotheses H0–H2, for which the
washout is a saddle and a positive equilibrium exists when `S_in = 2`; and the constant
solutions at the washout, which satisfy the hypotheses of the reduction theorem.
-/

open Filter Set
open scoped Topology
open Domains.Biology.Dynamics.ChemostatFlocculation

namespace DomainsTest.Biology.Dynamics.ChemostatFlocculation

example : isolatedFraction 4 1 1 = 1 / 5 := by norm_num [isolatedFraction_def]

example : reducedGrowth (fun S ↦ 2 * S) (fun S ↦ S) 1 1 1 1 = 3 / 2 := by
  norm_num [reducedGrowth_def]

example : reducedRemoval 1 1 1 (1 / 2) 1 = 3 / 4 := by norm_num [reducedRemoval_def]

/-- The field at the state `(S, u, v) = (1, 1, 1)`, for `f(S) = S`, `g(S) = S / 2`, `D = 1`,
`S_in = 2`, `D₀ = 1`, `D₁ = 1 / 2`, `a = b = 1` and `ε = 1 / 2`. -/
example : field (fun S ↦ S) (fun S ↦ S / 2) 1 2 1 (1 / 2) 1 1 (1 / 2) (1, 1, 1) =
    (-1 / 2, -2, 2) := by
  norm_num [field_def]

/-- For all parameters and every state `(S, u, v)`, the second and third components of the
field sum to `(f(S) - D₀) u + (g(S) - D₁) v`: the flocculation and splitting terms cancel in
`u' + v'`. -/
example (f g : ℝ → ℝ) (D Sin D₀ D₁ a b ε : ℝ) (z : ℝ × ℝ × ℝ) :
    (field f g D Sin D₀ D₁ a b ε z).2.1 + (field f g D Sin D₀ D₁ a b ε z).2.2 =
      (f z.1 - D₀) * z.2.1 + (g z.1 - D₁) * z.2.2 := by
  simp only [field_def]
  ring

example : reducedField (fun S x ↦ S / (1 + x)) (fun x ↦ (1 + x / 2) / (1 + x)) 1 2 (1, 1) =
    (1 / 2, -1 / 4) := by
  norm_num [reducedField_def]

/-- For `b + a x ≠ 0`, at `u = p(x) x` and `v = (1 - p(x)) x` the flocculation rate `a x u`
equals the splitting rate `b v`. -/
example (a b x : ℝ) (h : b + a * x ≠ 0) :
    a * x * (isolatedFraction a b x * x) = b * ((1 - isolatedFraction a b x) * x) := by
  simp only [isolatedFraction_def]
  field_simp
  ring

/-- If no `s ≥ 0` solves `h s = c`, then `⊤` is a break-even level of `h` at `c`. -/
example (h : ℝ → ℝ) (c : ℝ) (hc : ∀ s, 0 ≤ s → h s ≠ c) : IsBreakEven h c ⊤ :=
  (isBreakEven_iff h c ⊤).2 (Or.inr ⟨rfl, hc⟩)

/-- The growth rate `μ(S, x) = S / (1 + x)` and removal rate `d(x) = (1 + x / 2) / (1 + x)`
satisfy H0–H2 with `D = D₀ = 1` and `D₁ = 1 / 2`. -/
theorem hypotheses_example :
    Hypotheses (fun S x ↦ S / (1 + x)) (fun x ↦ (1 + x / 2) / (1 + x)) 1 1 (1 / 2) := by
  have hpos : ∀ x : ℝ, 0 ≤ x → (1 + x) ≠ 0 := fun x hx ↦ by positivity
  have hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt (fun x ↦ (1 + x / 2) / (1 + x))
      (-1 / (2 * (1 + x) ^ 2)) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x / 2) (1 / 2) x :=
      ((hasDerivAt_id' x).div_const 2).const_add 1
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 x := (hasDerivAt_id' x).const_add 1
    convert h1.fun_div h2 (hpos x hx) using 1
    field_simp
    ring
  refine ⟨fun S x _ hx ↦ ?_, fun x hx ↦ (hd x hx).differentiableAt, fun x _ ↦ by simp,
    fun S x _ hx ↦ ?_, fun S x hS hx ↦ ?_, by norm_num, ?_, le_rfl, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · change DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1 / (1 + p.2)) (S, x)
    have hne : 1 + (S, x).2 ≠ 0 := hpos x hx
    simp only [div_eq_mul_inv]
    fun_prop (disch := exact hne)
  · have : HasDerivAt (fun S ↦ S / (1 + x)) (1 / (1 + x)) S :=
      (hasDerivAt_id' S).div_const (1 + x)
    rw [this.deriv]
    have : 0 < 1 + x := by linarith
    positivity
  · have h2 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 x := (hasDerivAt_id' x).const_add 1
    have : HasDerivAt (fun x ↦ S / (1 + x)) (-S / (1 + x) ^ 2) x := by
      convert (hasDerivAt_const x S).fun_div h2 (hpos x hx) using 1
      ring
    rw [this.deriv]
    have : 0 < (1 + x) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (by linarith) this
  · have e : (fun x : ℝ ↦ (1 + x / 2) / (1 + x)) =ᶠ[atTop] fun x ↦ 1 / 2 + 1 / 2 * (1 + x)⁻¹ := by
      filter_upwards [eventually_ge_atTop 0] with x hx
      have := hpos x hx
      field_simp
      ring
    refine Tendsto.congr' e.symm ?_
    have h : Tendsto (fun x : ℝ ↦ (1 + x)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
    have := (h.const_mul (1 / 2)).const_add (1 / 2)
    rwa [mul_zero, add_zero] at this
  · rw [(hd x hx).deriv]
    have : 0 < 2 * (1 + x) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (by norm_num) this
  · rw [(hd x hx).deriv]
    have h1 : 0 < 1 + x := by linarith
    have e : (1 + x / 2) / (1 + x) + x * (-1 / (2 * (1 + x) ^ 2)) =
        (2 + 2 * x + x ^ 2) / (2 * (1 + x) ^ 2) := by
      field_simp
      ring
    rw [e]
    positivity

/-- A state with biomass $x = 0$ is not a positive equilibrium, for any $\mu$, $d$, $D$ and
$S_{in}$. -/
example (μ : ℝ → ℝ → ℝ) (d : ℝ → ℝ) (D Sin S : ℝ) : ¬ IsPositiveEquilibrium μ d D Sin (S, 0) :=
  fun h ↦ lt_irrefl _ ((isPositiveEquilibrium_iff μ d D Sin _).1 h).2.1

/-- For `μ(S, x) = S`, `d(x) = 1` and `D = 1`, the Jacobian matrix at `(S, x) = (2, 3)` is
`!![-4, -2; 3, 1]`. -/
example : reducedJacobian (fun S _ ↦ S) (fun _ ↦ 1) 1 (2, 3) = !![-4, -2; 3, 1] := by
  rw [reducedJacobian_def]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- `1` is a break-even level of `f(S) = μ(S, 0) = S / (1 + 0)` at `D₀ = 1`. -/
theorem isBreakEven_example : IsBreakEven (fun S ↦ S / (1 + 0)) 1 (1 : ℝ) :=
  (isBreakEven_iff _ _ _).2
    (Or.inl ⟨1, zero_le_one, by norm_num, fun r _ hr ↦ by norm_num; exact hr.ne, rfl⟩)

/-- For `μ(S, x) = S / (1 + x)`, `d(x) = (1 + x / 2) / (1 + x)`, `D = 1` and
`S_in = 2 > ℓ₀ = 1`, the washout `(2, 0)` is a saddle: the `linearType` of the trace and the
determinant of its Jacobian matrix is `saddle`. -/
example : MathlibExt.Biology.Dynamics.PlanarStability.linearType
    (reducedJacobian (fun S x ↦ S / (1 + x)) (fun x ↦ (1 + x / 2) / (1 + x)) 1 (2, 0)).trace
    (reducedJacobian (fun S x ↦ S / (1 + x)) (fun x ↦ (1 + x / 2) / (1 + x)) 1 (2, 0)).det =
      .saddle :=
  (washout_linearType (Sin := 2) hypotheses_example isBreakEven_example).2.1
    (EReal.coe_lt_coe_iff.2 (by norm_num))

/-- For `μ(S, x) = S / (1 + x)`, `d(x) = (1 + x / 2) / (1 + x)`, `D = 1`, `D₁ = 1 / 2 > 0` and
`S_in = 2 > ℓ₀ = 1`, there is a positive equilibrium. -/
example : ∃ y, IsPositiveEquilibrium (fun S x ↦ S / (1 + x))
    (fun x ↦ (1 + x / 2) / (1 + x)) 1 2 y :=
  exists_isPositiveEquilibrium hypotheses_example (by norm_num) isBreakEven_example
    (EReal.coe_lt_coe_iff.2 (by norm_num))

/-- With `f = g = id`, `a = b = D = D₀ = D₁ = 1`, `S_in = 2` and `T = 1`, the constant curves
`(2, 0, 0)` and `(2, 0)` at the washout satisfy the hypotheses of the reduction theorem, and its
first conclusion gives the uniform convergence on `[0, 1]` of the constant substrate `2`. -/
example : TendstoUniformlyOn (fun (_ : ℝ) (_ : ℝ) ↦ (2 : ℝ)) (fun _ ↦ (2 : ℝ)) (𝓝[>] 0)
    (Icc 0 1) := by
  have hz : ∀ ε : ℝ, field (fun S ↦ S) (fun S ↦ S) 1 2 1 1 1 1 ε (2, 0, 0) = 0 := by
    intro ε
    simp [field_def]
  have hY : reducedField (reducedGrowth (fun S ↦ S) (fun S ↦ S) 1 1) (reducedRemoval 1 1 1 1) 1 2
      (2, 0) = 0 := by
    simp [reducedField_def, reducedGrowth_def, reducedRemoval_def]
  have := (tendstoUniformlyOn_reduction (f := fun S ↦ S) (g := fun S ↦ S) (D := 1) (Sin := 2)
    (D₀ := 1) (D₁ := 1) contDiff_id contDiff_id one_pos one_pos (S₀ := 2) (u₀ := 0) (v₀ := 0)
    (T := 1) (by norm_num) (Y := fun _ ↦ (2, 0))
    (fun t _ ↦ (hasDerivWithinAt_const t (Icc 0 1) ((2 : ℝ), (0 : ℝ))).congr_deriv hY.symm)
    (by norm_num) (z := fun _ _ ↦ (2, 0, 0))
    (Eventually.of_forall fun ε ↦ ⟨fun t _ ↦
      (hasDerivWithinAt_const t (Icc 0 1) ((2 : ℝ), (0 : ℝ), (0 : ℝ))).congr_deriv (hz ε).symm,
      rfl⟩)).1
  simpa using this

end DomainsTest.Biology.Dynamics.ChemostatFlocculation
