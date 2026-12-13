/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.SpecificLimits.Normed
import MathlibExt.Analysis.Series.DirichletTest

/-!
# Universal multipliers of ordered complex series

Finite variation of the weights characterizes preservation of convergence of ordinary partial
sums. If the input partial sums are merely bounded, the weights must also tend to zero.
Summation by parts and uniform boundedness on the Banach space of convergent sequences give
the necessity of the variation bound.
-/

public section

open Filter Finset Set Complex
open scoped Topology OnePoint ComplexConjugate

namespace MathlibExt.SeriesMultipliers

private noncomputable abbrev SeqSpace := C(OnePoint ℕ, ℂ)
private noncomputable abbrev ev (k : ℕ) : SeqSpace →L[ℂ] ℂ :=
  ContinuousMap.evalCLM ℂ (k : OnePoint ℕ)

/-- **A finite evaluation row on convergent complex sequences has its exact ℓ¹ norm.**
On the space of continuous complex functions on the one-point compactification of the naturals,
with the uniform norm, the functional $s\mapsto\sum_{k<N}w_k s(k)$ has operator norm
$\sum_{k<N}|w_k|$. This includes zero coefficients and the empty row.

Source: proved here. -/
theorem norm_eval_row (w : ℕ → ℂ) (N : ℕ) :
    ‖∑ k ∈ range N, w k • (ContinuousMap.evalCLM ℂ (k : OnePoint ℕ) : C(OnePoint ℕ, ℂ) →L[ℂ] ℂ)‖ =
      ∑ k ∈ range N, ‖w k‖ := by
  let T := ∑ k ∈ range N, w k • ev k
  have app (s : SeqSpace) : T s = ∑ k ∈ range N, w k * s k := by
    simp [T, ev, smul_eq_mul]
  change ‖T‖ = _
  apply le_antisymm
  · apply T.opNorm_le_bound (sum_nonneg fun _ _ ↦ norm_nonneg _); intro s
    rw [app, sum_mul]; apply (norm_sum_le ..).trans; apply sum_le_sum; intro k _
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (s.norm_coe_le_norm _) (norm_nonneg _)
  · let v (k : ℕ) := if k < N then conj (w k) / (‖w k‖ : ℝ) else 0
    have lim : Tendsto v atTop (𝓝 0) := tendsto_const_nhds.congr' <|
      (eventually_ge_atTop N).mono fun k hk ↦ by simp [v,not_lt.mpr hk]
    let s := OnePoint.continuousMapMkNat v 0 lim
    have unit : ‖s‖ ≤ 1 := by
      apply (s.norm_le zero_le_one).mpr
      refine OnePoint.forall.mpr ⟨?_, ?_⟩
      · change ‖(0 : ℂ)‖ ≤ 1; simp
      · intro k; change ‖v k‖ ≤ 1; dsimp [v]; split
        · by_cases h : w k = 0 <;> simp [h]
        · simp
    have exactRow : T s = ((∑ k ∈ range N, ‖w k‖ : ℝ) : ℂ) := by
      rw [app, Complex.ofReal_sum]; apply sum_congr rfl; intro k hk
      change w k * v k = _; dsimp only [v]
      rw [ite_eq_left (mem_range.mp hk), ← mul_div_assoc, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]; push_cast; by_cases h : w k = 0 <;> simp [h, pow_two]
    have H := T.le_opNorm s; rw [exactRow, Complex.norm_real, Real.norm_of_nonneg
      (sum_nonneg fun _ _ ↦ norm_nonneg _)] at H
    exact H.trans (mul_le_of_le_one_right (norm_nonneg _) unit)

private def increments (s : ℕ → ℂ) : ℕ → ℂ
  | 0 => s 0
  | n+1 => s (n+1) - s n

private lemma prefix_inc (s : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ range (n+1), increments s k = s n := by
  induction n with
  | zero => simp [increments]
  | succ n ih => rw [sum_range_succ, ih, increments]; abel

private lemma variation_of_preserves (v : ℕ → ℂ)
    (h : ∀ u : ℕ → ℂ, (∃ a, Tendsto (fun N ↦ ∑ k ∈ range N, u k) atTop (𝓝 a)) →
      ∃ b, Tendsto (fun N ↦ ∑ k ∈ range N, v k*u k) atTop (𝓝 b)) :
    Summable (fun k ↦ ‖v k - v (k + 1)‖) := by
  let weight (n k : ℕ) := if k = n then v n else v k - v (k + 1)
  let T (n : ℕ) := ∑ k ∈ range (n+1), weight n k • ev k
  have app (s : SeqSpace) (n : ℕ) : T n s =
      ∑ k ∈ range (n+1), v k * increments (fun j ↦ s j) k := by
    simp only [T, sum_apply, smul_apply, ev, ContinuousMap.evalCLM_apply, smul_eq_mul]
    have abelSum := sum_range_by_parts v (increments fun j ↦ s j) (n+1)
    simp only [smul_eq_mul, Nat.add_sub_cancel, prefix_inc] at abelSum
    rw [abelSum, sum_range_succ]; simp only [weight, ite_true]
    have eq : (∑ k ∈ range n, (if k = n then v n else v k - v (k + 1)) * s k) =
        -(∑ k ∈ range n, (v (k+1)-v k) * s k) := by
      rw [← sum_neg_distrib]; apply sum_congr rfl; intro k hk
      rw [ite_eq_right (mem_range.mp hk).ne]; ring
    rw [eq]; abel
  obtain ⟨C,hC⟩ := banach_steinhaus (g := T) (fun s ↦ by
    have lim := (OnePoint.continuous_iff_from_nat s).mp s.continuous
    let u := increments fun k ↦ s k
    have pre : Tendsto (fun N ↦ ∑ k ∈ range N, u k) atTop (𝓝 (s ∞)) := by
      apply (tendsto_add_atTop_iff_nat 1).mp; simpa only [u,prefix_inc] using lim
    obtain ⟨b,hb⟩ := h u ⟨_,pre⟩
    obtain ⟨c,bd⟩ := hb.norm.bddAbove_range
    exact ⟨c,fun n ↦ by rw [app]; exact bd (mem_range_self (n+1))⟩)
  apply summable_of_sum_range_le (fun _ ↦ norm_nonneg _) (c := C)
  intro n; have H := hC n
  rw [show ‖T n‖ = _ from norm_eval_row (weight n) (n+1), sum_range_succ] at H
  have eq : (∑ k ∈ range n, ‖weight n k‖) = ∑ k ∈ range n, ‖v k - v (k + 1)‖ := by
    apply sum_congr rfl; intro k hk; simp [weight, (mem_range.mp hk).ne]
  rw [eq] at H; linarith [norm_nonneg (weight n n)]

private lemma coeff_limit {v : ℕ → ℂ} (h : Summable (fun k ↦ ‖v k - v (k + 1)‖)) :
    ∃ c, Tendsto v atTop (𝓝 c) :=
  cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist (by simpa only [dist_eq_norm] using h))

/-- **Complex weights preserve convergence of every ordered series exactly at finite variation.**
Multiplication by $v_n\in\mathbb C$ sends every complex series with convergent ordinary
partial sums to another such series if and only if $\sum_n|v_{n+1}-v_n|<\infty$.
The input and the output need not converge absolutely.

Source: proved here. -/
theorem preserves_convergence_iff (v : ℕ → ℂ) :
    (∀ u : ℕ → ℂ, (∃ a, Tendsto (fun N ↦ ∑ k ∈ range N, u k) atTop (𝓝 a)) →
      ∃ b, Tendsto (fun N ↦ ∑ k ∈ range N, v k*u k) atTop (𝓝 b)) ↔
      Summable (fun k ↦ ‖v k - v (k + 1)‖) := by
  refine ⟨variation_of_preserves v, ?_⟩; intro hv u ⟨a,ha⟩
  obtain ⟨c,hc⟩ := coeff_limit hv
  obtain ⟨M,bd⟩ := ha.norm.bddAbove_range
  have h0 : Tendsto (fun n ↦ v n-c) atTop (𝓝 0) := by simpa using hc.sub_const c
  have hvar : Summable (fun n ↦ ‖(v n-c)-(v (n+1)-c)‖) := by simpa using hv
  obtain ⟨b,hb⟩ := Complex.exists_tendsto_sum_range_mul_of_bounded_of_summable_norm_sub
    u (fun n ↦ v n-c) ⟨M, fun n ↦ bd (mem_range_self (n+1))⟩ h0 hvar
  refine ⟨b+c*a,(hb.add (ha.const_mul c)).congr fun n ↦ ?_⟩
  rw [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro k _; ring

/-- **Weights force convergence for all bounded partial sums precisely at null finite variation.**
A sequence of complex weights $v_n$ makes the weighted series converge for every complex input
with bounded ordinary partial sums if and only if $v_n\to0$ and $\sum_n|v_{n+1}-v_n|<\infty$.

Source: proved here. -/
theorem bounded_to_convergent_iff (v : ℕ → ℂ) :
    (∀ u : ℕ → ℂ, (∃ M : ℝ, ∀ N : ℕ, ‖∑ k ∈ range (N+1), u k‖ ≤ M) →
      ∃ b, Tendsto (fun N ↦ ∑ k ∈ range N, v k*u k) atTop (𝓝 b)) ↔
      Summable (fun k ↦ ‖v k - v (k + 1)‖) ∧ Tendsto v atTop (𝓝 0) := by
  constructor
  · intro H; refine ⟨(preserves_convergence_iff v).mp ?_, ?_⟩
    · rintro u ⟨a,ha⟩; obtain ⟨M,bd⟩ := ha.norm.bddAbove_range
      exact H u ⟨M,fun n ↦ bd (mem_range_self (n+1))⟩
    · have alt (n : ℕ) : ‖∑ k ∈ range (n+1), (-1 : ℂ)^k‖ ≤ 1 := by
        have eq : (∑ k ∈ range (n+1), (-1 : ℂ)^k) = ↑(∑ k ∈ range (n+1), (-1 : ℝ)^k) := by
          push_cast; rfl
        rw [eq, Complex.norm_real]; exact norm_sum_neg_one_pow_le (n+1)
      obtain ⟨b,hb⟩ := H (fun n ↦ (-1 : ℂ)^n) ⟨1,alt⟩
      have D := (hb.comp (tendsto_add_atTop_nat 1)).sub hb
      simp only [Function.comp_def, sum_range_succ, add_sub_cancel_left, sub_self] at D
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,mul_one,norm_zero] using D.norm
  · rintro ⟨hv,h0⟩ u hU
    obtain ⟨b,hb⟩ := Complex.exists_tendsto_sum_range_mul_of_bounded_of_summable_norm_sub
      u v hU h0 hv
    exact ⟨b, by simpa only [mul_comm] using hb⟩

end MathlibExt.SeriesMultipliers
