/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import MathlibExt.Analysis.LaplaceTransform.Basic
import MathlibExt.Analysis.LaplaceTransform.BasicProperties
import MathlibExt.Analysis.LaplaceTransform.Derivative

/-! # Transfer functions of scalar constant-coefficient differential equations -/

public section

open MeasureTheory Set
open scoped BigOperators

namespace MathlibExt.Analysis.ODE

/-- The coefficients of a positive-order scalar constant-coefficient differential equation are
encoded by the real polynomial `P`, whose coefficient of degree `j` multiplies the `j`th
output derivative. The degree of `P` is the order; its leading coefficient is nonzero.

Source: [J. Lebl, *Notes on Diffy Qs* (§0.3, equation (2), constant-coefficient
specialization)][lebl2026diffyqs]. -/
abbrev ScalarConstantCoefficientODE := {P : Polynomial ℝ // 0 < P.natDegree}

namespace ScalarConstantCoefficientODE

variable (L : ScalarConstantCoefficientODE)

/-- **Transfer function of a scalar constant-coefficient ODE.** For a positive-order
real differential polynomial $P$ with zero initial data, the transfer function is $1/P(s)$
on the complex domain $P(s) \ne 0$. This domain is separate from absolute convergence of
the Laplace transforms of any particular input and output.

Source: [J. Lebl, *Notes on Diffy Qs* (§6.2.4, before Example 6.2.3)][lebl2026diffyqs]. -/
@[expose] noncomputable def transferFunction
    (s : {z : ℂ // L.val.eval₂ (algebraMap ℝ ℂ) z ≠ 0}) : ℂ :=
  (L.val.eval₂ (algebraMap ℝ ℂ) s.val)⁻¹

/-- **The output transform is the transfer function times the input transform.** Let $P$ be a real
polynomial of positive degree, let $s \in \mathbb{C}$ with $P(s) \ne 0$, and let
$Y, G \in \mathbb{C}$ satisfy $P(s) Y = G$. Then $Y = H(s) G$, where $H(s) = 1/P(s)$ is the
transfer function. The value $G$ may be zero.

This is `eq_inv_mul_iff_mul_eq₀` for the nonzero value $P(s)$.

Source: [J. Lebl, *Notes on Diffy Qs* (§6.2.4, before Example 6.2.3)][lebl2026diffyqs]. -/
theorem output_eq_transfer_mul {Y G : ℂ} (s : {z : ℂ // L.val.eval₂ (algebraMap ℝ ℂ) z ≠ 0})
    (h : L.val.eval₂ (algebraMap ℝ ℂ) s.val * Y = G) : Y = L.transferFunction s * G :=
  (eq_inv_mul_iff_mul_eq₀ s.prop).2 h

/-- **The transfer function as the ratio of output to input.** Let $P$ be a real polynomial of
positive degree, let $s \in \mathbb{C}$ with $P(s) \ne 0$, and let $Y, G \in \mathbb{C}$ satisfy
$P(s) Y = G$ and $G \ne 0$. Then the transfer function $H(s) = 1/P(s)$ equals $Y/G$. The condition
$G \ne 0$ is needed for the quotient.

Source: [J. Lebl, *Notes on Diffy Qs* (§6.2.4, before Example 6.2.3)][lebl2026diffyqs]. -/
theorem transfer_eq_output_div_input {Y G : ℂ}
    (s : {z : ℂ // L.val.eval₂ (algebraMap ℝ ℂ) z ≠ 0})
    (h : L.val.eval₂ (algebraMap ℝ ℂ) s.val * Y = G) (hG : G ≠ 0) :
    L.transferFunction s = Y / G := by
  rw [L.output_eq_transfer_mul s h, mul_div_cancel_right₀ _ hG]

private theorem hasLaplace_sum {ι : Type*} (u : Finset ι) (f : ι → ℝ → ℂ) (v : ι → ℂ)
    {s : ℂ} (h : ∀ j ∈ u, HasLaplace (f j) s (v j)) :
    HasLaplace (fun t ↦ ∑ j ∈ u, f j t) s (∑ j ∈ u, v j) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (hasLaplace_zero (E := ℂ) s)
  | @insert j u hju ih =>
    have hj := h j (Finset.mem_insert_self j u)
    have hu := ih (fun k hk ↦ h k (Finset.mem_insert_of_mem hk))
    have hadd := hasLaplace_add hj.1 hu.1
    have hf : (f j + (fun t ↦ ∑ k ∈ u, f k t)) = (fun t ↦ ∑ k ∈ insert j u, f k t) := by
      funext t
      rw [Pi.add_apply, Finset.sum_insert hju]
    rw [hj.2, hu.2, hf, ← Finset.sum_insert hju] at hadd
    exact hadd

/-- **The transformed equation with zero initial data.** Let $P(x) = \sum_{j=0}^{m} p_j x^j$ be a
real polynomial of degree $m \ge 1$. Let $y_0, \dots, y_m : \mathbb{R} \to \mathbb{C}$ be
continuous on $[0, \infty)$, and for $j < m$ let $y_{j+1}$ be the derivative of $y_j$ on
$[0, \infty)$, one-sided at $0$, and $y_j(0) = 0$. Let $g : \mathbb{R} \to \mathbb{C}$ satisfy
$\sum_{j=0}^{m} p_j y_j(t) = g(t)$ for all $t \ge 0$. Suppose that for some real $a$ and some
$M \ge 0$ one has $|y_j(t)| \le M e^{at}$ for all $j \le m$ and $t \ge 0$. Then for every
$s \in \mathbb{C}$ with $\operatorname{Re} s > a$ the Laplace transforms of $y_0$ and $g$ converge
at $s$, and $\mathcal{L}g(s) = P(s) \, \mathcal{L}y_0(s)$.

The exponential bound is a sufficient condition for convergence. It is not part of the domain
$P(s) \ne 0$ of the transfer function, and here $P(s)$ may be zero.

Source: [J. Lebl, *Notes on Diffy Qs* (§6.2.1, Table 6.2, and §6.2.4)][lebl2026diffyqs], for the
transforms of derivatives and the transformed equation. The statement for every order under these
hypotheses is derived here. -/
theorem transformedEquation_of_zeroInitial (y : ℕ → ℝ → ℂ) (g : ℝ → ℂ)
    (hderiv : ∀ j < L.val.natDegree, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (y j) (y (j + 1) t) (Ici 0) t)
    (hcont : ∀ j ≤ L.val.natDegree, ContinuousOn (y j) (Ici 0))
    (hinitial : ∀ j < L.val.natDegree, y j 0 = 0)
    (hode : ∀ t ≥ 0, (∑ j ∈ Finset.range (L.val.natDegree + 1),
      (L.val.coeff j : ℂ) * y j t) = g t)
    {a M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ j ≤ L.val.natDegree, ∀ t ≥ 0, ‖y j t‖ ≤ M * Real.exp (a * t))
    {s : ℂ} (hs : a < s.re) :
    LaplaceConvergent (y 0) s ∧
      HasLaplace g s (L.val.eval₂ (algebraMap ℝ ℂ) s * laplace (y 0) s) := by
  have base : LaplaceConvergent (y 0) s :=
    laplaceConvergent_of_norm_le_exp (y 0) a M
      (((hcont 0 (Nat.zero_le _)).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      hM (hbound 0 (Nat.zero_le _)) hs
  have hy (j : ℕ) (hj : j ≤ L.val.natDegree) :
      HasLaplace (y j) s (s ^ j * laplace (y 0) s) := by
    induction j with
    | zero => simpa only [pow_zero, one_mul] using
        (show HasLaplace (y 0) s (laplace (y 0) s) from ⟨base, rfl⟩)
    | succ j ih =>
      have hj' : j < L.val.natDegree := hj
      have hd := LaplaceTransform.laplace_deriv_of_norm_le_exp (y j) (y (j + 1))
        (hderiv j hj') (hcont _ hj) hM
        (fun t ht ↦ ⟨hbound j hj'.le t ht, hbound (j + 1) hj t ht⟩) hs
      refine ⟨hd.2.1, ?_⟩
      rw [hd.2.2, hinitial j hj', sub_zero, (ih hj'.le).2, smul_eq_mul,
        pow_succ', mul_assoc]
  refine ⟨base, ?_⟩
  have hterm (j : ℕ) (hj : j ∈ Finset.range (L.val.natDegree + 1)) :
      HasLaplace (fun t ↦ (L.val.coeff j : ℂ) * y j t) s
        ((L.val.coeff j : ℂ) * s ^ j * laplace (y 0) s) := by
    have hyj := hy j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    have h := hasLaplace_const_smul hyj.1 (L.val.coeff j : ℂ)
    rw [hyj.2] at h
    simpa only [smul_eq_mul, mul_assoc] using h
  have hsum := hasLaplace_sum _ _ _ hterm
  have heq : (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) •
      ∑ j ∈ Finset.range (L.val.natDegree + 1), (L.val.coeff j : ℂ) * y j t)
      =ᵐ[volume.restrict (Ioi 0)] (fun t ↦ Complex.exp (-s * (t : ℂ)) • g t) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ congrArg (_ • ·) (hode t ht.le)
  refine ⟨hsum.1.congr heq, ?_⟩
  change (∫ t : ℝ in Ioi 0, Complex.exp (-s * (t : ℂ)) • g t) = _
  rw [← integral_congr_ae heq]
  exact hsum.2.trans (by rw [Polynomial.eval₂_eq_sum_range, Finset.sum_mul]; rfl)

/-- **The Laplace transform of the output.** Let $P$ be a real polynomial of positive degree and let
$s \in \mathbb{C}$ with $P(s) \ne 0$. Let $g, y : \mathbb{R} \to \mathbb{C}$ have Laplace
transforms that converge at $s$ and satisfy $\mathcal{L}g(s) = P(s) \, \mathcal{L}y(s)$. Then
$\mathcal{L}y(s) = H(s) \, \mathcal{L}g(s)$, where $H(s) = 1/P(s)$ is the transfer function.

Source: [J. Lebl, *Notes on Diffy Qs* (§6.2.4, before Example 6.2.3)][lebl2026diffyqs]. -/
theorem hasLaplace_output_of_transformedEquation {g y : ℝ → ℂ}
    (s : {z : ℂ // L.val.eval₂ (algebraMap ℝ ℂ) z ≠ 0})
    (hy : LaplaceConvergent y s.val)
    (hg : HasLaplace g s.val (L.val.eval₂ (algebraMap ℝ ℂ) s.val * laplace y s.val)) :
    HasLaplace y s.val (L.transferFunction s * laplace g s.val) :=
  ⟨hy, L.output_eq_transfer_mul s hg.2.symm⟩

end ScalarConstantCoefficientODE

end MathlibExt.Analysis.ODE
