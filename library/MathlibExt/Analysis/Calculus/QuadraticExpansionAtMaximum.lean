/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import MathlibExt.Analysis.Calculus.TaylorLittleoRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Quadratic expansion at a critical point, in particular at a local maximum -/

@[expose] public section

open Asymptotics Filter
open scoped Topology

namespace MathlibExt.Analysis.Calculus

/-- If a real-valued function on a real normed space is `C³` near `a` and has a critical point
there (its Fréchet derivative at `a` vanishes), its loss `f a - f x` is minus one half of the
Hessian at `a` evaluated twice on `x - a`, up to an error of order `‖x - a‖³`. No nondegeneracy
of the Hessian is assumed. The case of a local maximum at `a`, which the name refers to, is a
special case by the first-order condition `IsLocalMax.fderiv_eq_zero`; a local minimum is
covered in the same way.

Sources:
- H. Cartan, *Differential Calculus*, Chapter III, Taylor's formula with remainder.
- Derived here using the third-order Taylor formula and the vanishing of the first derivative. -/
theorem quadraticLossAtMax {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {a : E} (hf : ContDiffAt ℝ 3 f a) (hcrit : fderiv ℝ f a = 0) :
    (fun x ↦ f a - f x + iteratedFDeriv ℝ 2 f a (fun _ ↦ x - a) / 2) =O[𝓝 a]
      fun x ↦ ‖x - a‖ ^ 3 := by
  have h := (TaylorLittleoRemainderWanted.taylor_isLittleO_multivariable (n := 3) hf).isBigO
  obtain ⟨C, hC⟩ := isBigO_iff.mp h
  let D := iteratedFDeriv ℝ 3 f a
  refine isBigO_iff.mpr ⟨C + ‖D‖ / 6, ?_⟩
  filter_upwards [hC] with x hx
  have hb : |D (fun _ ↦ x - a)| ≤ ‖D‖ * ‖x - a‖ ^ 3 := by
    simpa only [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      D.le_opNorm (fun _ ↦ x - a)
  norm_num [Finset.sum_range_succ, Nat.factorial, iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply, hcrit, smul_eq_mul, Real.norm_eq_abs] at hx
  rw [Real.norm_eq_abs, norm_pow, norm_norm]
  rw [abs_le] at hx hb ⊢
  change -_ ≤ iteratedFDeriv ℝ 3 f a (fun _ ↦ x - a) ∧ _ at hb
  constructor <;> nlinarith [hx.1, hx.2, hb.1, hb.2]

end MathlibExt.Analysis.Calculus
