/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.Matrix.ProductRule

/-!
# Zero-order-hold sampling

A continuous matrix-system trajectory over the reals or complexes that solves the ODE with
constant input on each closed sampling interval (using within-interval derivatives) has an
exact discrete recurrence. For positive real sample period, the same proposition records both
integral forms of the sampled input coefficient, the matrix identity for the integral, and
the simplifications for zero and invertible state matrices.

## References

* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  2nd ed., Texts in Applied Mathematics 6, Springer, 1998, §2.10, Definition 2.10.1 (p. 72),
  and §3.4, equation (3.10) and the following matrix identity (pp. 99–100).
  <https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>
-/

public section

open MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator

namespace ControlTheory

variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m]

private theorem held_step (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (v : m → 𝕜)
    {x : ℝ → n → 𝕜} {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOn x (Icc a b))
    (hode : ∀ t ∈ Icc a b, HasDerivWithinAt x (A *ᵥ x t + B *ᵥ v) (Icc a b) t) :
    x b = NormedSpace.exp ((b - a) • A) *ᵥ x a +
      ((∫ s in 0..b - a, NormedSpace.exp (s • A)) * B) *ᵥ v := by
  let E (s : ℝ) := NormedSpace.exp (s • A)
  have hE : Continuous E := (differentiable_exp_smul_const ℝ A).continuous
  have hrev : Continuous (fun s => E (b - s)) := hE.comp (continuous_const.sub continuous_id)
  have hprod : ContinuousOn (fun s => E (b - s) *ᵥ x s) (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict] at hcont ⊢
    exact (hrev.comp continuous_subtype_val).matrix_mulVec hcont
  -- The integrating factor cancels the state term, leaving only the held input.
  have hderiv (s : ℝ) (hs : s ∈ Ioo a b) :
      HasDerivAt (fun t => E (b - t) *ᵥ x t) (E (b - s) *ᵥ B *ᵥ v) s := by
    have hexp := (hasDerivAt_exp_smul_const A (b - s)).comp_const_sub b s
    have hx := (hode s (mem_Icc_of_Ioo hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hd := hexp.matrix_mulVec hx
    rw [Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, neg_add_cancel_left] at hd
    exact hd
  let M : Matrix n n 𝕜 →L[ℝ] (n → 𝕜) :=
    ((Matrix.mulVecBilin ℝ ℝ).flip (B *ᵥ v)).toContinuousLinearMap
  rw [← Matrix.mulVec_mulVec, ← sub_eq_iff_eq_add']
  calc
    x b - E (b - a) *ᵥ x a = ∫ s in a..b, E (b - s) *ᵥ B *ᵥ v := by
      simpa only [E, sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hprod hderiv
          ((hrev.matrix_mulVec continuous_const).intervalIntegrable _ _)).symm
    _ = M (∫ s in a..b, E (b - s)) := M.intervalIntegral_comp_comm (hrev.intervalIntegrable _ _)
    _ = M (∫ s in 0..b - a, E s) := by rw [intervalIntegral.integral_comp_sub_left E b, sub_self]

/-- **Zero-order-hold sampling of a linear time-invariant system.** Let $A$ and $B$ be
matrices over $\mathbb R$ or $\mathbb C$ with finite state and input index types, let
$\delta>0$ be a real sampling period, and let $(u_k)_{k\in\mathbb N}$ be an input sequence.
Suppose $x$ is continuous on $[0,\infty)$ and satisfies $x'(t)=Ax(t)+Bu_k$ on each
$[k\delta,(k+1)\delta]$, using derivatives within that interval. The derivatives at a shared
endpoint need not agree across a switch.

Write $F=e^{\delta A}$, $H=\int_0^\delta e^{sA}\,ds$, and $G=HB$. Then for every $k$,
$x((k+1)\delta)=Fx(k\delta)+Gu_k$. Also $H=\int_0^\delta e^{(\delta-s)A}\,ds$,
$AH=F-I$, $G=\delta B$ when $A=0$, and $G=A^{-1}(F-I)B$ when $A$ is invertible.
The theorem also allows empty state or input index types.

Source: Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional
Systems*, 2nd ed. (1998), §2.10, Definition 2.10.1 (p. 72), and §3.4, equation (3.10) and
its associated identities (pp. 99–100). -/
theorem zero_order_hold_sampling (A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    (δ : ℝ) (hδ : 0 < δ) (u : ℕ → m → 𝕜) (x : ℝ → n → 𝕜)
    (hx : ContinuousOn x (Ici 0))
    (hode : ∀ (k : ℕ) (t : ℝ), t ∈ Icc (k * δ) ((k + 1) * δ) →
      HasDerivWithinAt x (A *ᵥ x t + B *ᵥ u k) (Icc (k * δ) ((k + 1) * δ)) t) :
    let F := NormedSpace.exp (δ • A)
    let H := ∫ s in 0..δ, NormedSpace.exp (s • A)
    let G := H * B
    (∀ k : ℕ, x ((k + 1) * δ) = F *ᵥ x (k * δ) + G *ᵥ u k) ∧
      H = (∫ s in 0..δ, NormedSpace.exp ((δ - s) • A)) ∧
      A * H = F - 1 ∧
      (A = 0 → G = δ • B) ∧
      (IsUnit A → G = A⁻¹ * (F - 1) * B) := by
  let F := NormedSpace.exp (δ • A)
  let H := ∫ s in 0..δ, NormedSpace.exp (s • A)
  have hAH : A * H = F - 1 := by
    have hcont : Continuous (fun s : ℝ => NormedSpace.exp (s • A)) :=
      (differentiable_exp_smul_const ℝ A).continuous
    let L := ContinuousLinearMap.mul ℝ (Matrix n n 𝕜) A
    calc
      A * H = ∫ s in 0..δ, A * NormedSpace.exp (s • A) :=
        (L.intervalIntegral_comp_comm (hcont.intervalIntegrable _ _)).symm
      _ = F - 1 := by
        rw [show F - 1 = NormedSpace.exp (δ • A) - NormedSpace.exp ((0 : ℝ) • A) by
          simp [F]]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hasDerivAt_exp_smul_const' A s)
          ((continuous_const.mul hcont).intervalIntegrable _ _)
  refine ⟨?_, ?_, hAH, ?_, ?_⟩
  · intro k
    have hd : ((k + 1 : ℝ) * δ) - k * δ = δ := by ring
    have ha : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
    have hab : (k : ℝ) * δ ≤ (k + 1) * δ := by linarith
    simpa only [hd] using held_step A B (u k) hab
      (hx.mono fun _ ht => ha.trans ht.1) (hode k)
  · exact (by simpa only [sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := δ)
        (fun s : ℝ => NormedSpace.exp (s • A)) δ).symm)
  · intro hA
    simp [hA, intervalIntegral.integral_const]
  · intro hA
    change H * B = A⁻¹ * (F - 1) * B
    rw [← hAH, Matrix.nonsing_inv_mul_cancel_left A H ((Matrix.isUnit_iff_isUnit_det A).mp hA)]

end ControlTheory
