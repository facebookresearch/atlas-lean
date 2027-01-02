/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fourth moments of the Rudin–Shapiro polynomials

The proof here uses the fact that shifting the conjugate cross term puts all its frequencies
strictly above zero. This leaves a one-step recurrence for the fourth moment.
-/

public noncomputable section
namespace Polynomial
open Complex Real Finset Metric
open scoped ComplexConjugate
namespace RudinShapiroMoment

private def block : ℕ → ℂ[X] × ℂ[X]
  | 0 => (1, 1)
  | k + 1 => let (p, q) := block k; (p + X ^ (2 ^ k) * q, p - X ^ (2 ^ k) * q)

private def shuffle (p : ℂ[X]) := p.comp (X ^ 2) + X * p.comp (-(X ^ 2))

private lemma shuffle_eval (p : ℂ[X]) (z : ℂ) :
    (shuffle p).eval z = p.eval (z ^ 2) + z * p.eval (-(z ^ 2)) := by simp [shuffle, eval_comp]

private lemma shuffle_shift (p : ℂ[X]) {N : ℕ} (hn : Even N) :
    shuffle (X ^ N * p) = X ^ (2 * N) * shuffle p := by
  simp only [shuffle, mul_comp, pow_comp, X_comp, hn.neg_pow, ← pow_mul]; ring

private lemma shuffle_add (p q : ℂ[X]) : shuffle (p + q) = shuffle p + shuffle q := by
  simp [shuffle, add_comp]; ring

private lemma shuffle_sub (p q : ℂ[X]) : shuffle (p - q) = shuffle p - shuffle q := by
  simp [shuffle, sub_comp]; ring

private lemma shuffle_blocks (k : ℕ) : shuffle (block (k + 1)).1 = (block (k + 2)).1 ∧
    shuffle (block (k + 1)).2 = (block (k + 2)).2 := by
  induction k with
  | zero => constructor <;> norm_num [block, shuffle, add_comp, sub_comp] <;> ring
  | succ k ih =>
    have hn : Even (2 ^ (k + 1)) := ⟨2 ^ k, by rw [pow_succ]; omega⟩
    change shuffle ((block (k + 1)).1 + X ^ (2 ^ (k + 1)) * (block (k + 1)).2) = _ ∧
      shuffle ((block (k + 1)).1 - X ^ (2 ^ (k + 1)) * (block (k + 1)).2) = _
    rw [shuffle_add, shuffle_sub, shuffle_shift _ hn, ih.1, ih.2, ← pow_succ']
    exact ⟨rfl, rfl⟩

private lemma block_degree (k : ℕ) : (block k).1.natDegree < 2 ^ k ∧
    (block k).2.natDegree < 2 ^ k := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    let p := (block k).1; let q := (block k).2; let N := 2 ^ k
    have h : (X ^ N * q).natDegree < 2 ^ (k + 1) := by
      have d := natDegree_mul_le (p := (X ^ N : ℂ[X])) (q := q)
      have hq : q.natDegree < N := ih.2
      rw [natDegree_X_pow] at d; rw [pow_succ]; change _ < N * 2; omega
    have dp : p.natDegree < 2 ^ (k + 1) := by rw [pow_succ]; dsimp [p]; omega
    exact ⟨(natDegree_add_le _ _).trans_lt (max_lt dp h),
      (natDegree_sub_le _ _).trans_lt (max_lt dp h)⟩

private lemma add_norm (a b : ℂ) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (b * conj a).re := by
  rw [add_comm a b]; simp only [Complex.sq_norm, normSq_add]; ring

private lemma balance (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(block k).1.eval z‖ ^ 2 + ‖(block k).2.eval z‖ ^ 2 = 2 * (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num [block]
  | succ k ih =>
    let a := (block k).1.eval z; let b := z ^ (2 ^ k) * (block k).2.eval z
    have hb : ‖b‖ = ‖(block k).2.eval z‖ := by simp [b, norm_pow, hz]
    change ‖eval z (_ + _)‖ ^ 2 + ‖eval z (_ - _)‖ ^ 2 = _
    rw [eval_add, eval_sub, eval_mul, eval_pow, eval_X]; change ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = _
    rw [sub_eq_add_neg, add_norm, add_norm, norm_neg, neg_mul, neg_re, hb, pow_succ (2 : ℝ) k]
    dsimp [a]; linarith

-- When P.natDegree < N, on the unit circle this is z^N Q(z) conjugate(P(z)).
-- All exponents in the sum are positive.
private def cross (N : ℕ) (p q : ℂ[X]) := q * ∑ i ∈ range N, C (conj (p.coeff i)) * X ^ (N - i)

private lemma cross_zero (N : ℕ) (p q : ℂ[X]) : (cross N p q).eval 0 = 0 := by
  simp only [cross, eval_mul, eval_finsetSum, eval_C, eval_pow, eval_X]
  rw [sum_eq_zero (fun i hi ↦ by rw [zero_pow (by have := mem_range.mp hi; omega), mul_zero]),
    mul_zero]

private lemma cross_eval {N : ℕ} (p q : ℂ[X]) (hd : p.natDegree < N) {z : ℂ} (hz : ‖z‖ = 1) :
    (cross N p q).eval z = (z ^ N * q.eval z) * conj (p.eval z) := by
  have zz : z * conj z = 1 := by rw [Complex.mul_conj, normSq_eq_norm_sq, hz]; norm_num
  have pow (i : ℕ) (hi : i < N) : z ^ N * conj z ^ i = z ^ (N - i) := by
    calc
      _ = (z ^ (N - i) * z ^ i) * conj z ^ i := by rw [← pow_add, Nat.sub_add_cancel hi.le]
      _ = _ := by rw [mul_assoc, ← mul_pow, zz, one_pow, mul_one]
  rw [cross, eval_mul, eval_finsetSum, eval_eq_sum_range' hd, map_sum]
  rw [mul_comm (z ^ N) (q.eval z), mul_assoc]; congr 1
  rw [mul_sum]
  apply sum_congr rfl; intro i hi
  simp only [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow]
  rw [mul_left_comm, pow _ (mem_range.mp hi)]

private def avg : C(ℂ, ℝ) →ₗ[ℝ] ℝ where
  toFun f := circleAverage f 0 1
  map_add' f g := circleAverage_add f.continuous.continuousOn.circleIntegrable'
    g.continuous.continuousOn.circleIntegrable'
  map_smul' a f := by
    change circleAverage (fun z ↦ a • f z) (0 : ℂ) 1 = a • circleAverage f 0 1
    exact circleAverage_fun_smul

private lemma avg_eq {f g : C(ℂ, ℝ)} (h : ∀ z, ‖z‖ = 1 → f z = g z) : avg f = avg g :=
  circleAverage_congr_sphere (c := 0) (R := 1)
    (fun z hz ↦ h z (by simpa [mem_sphere_iff_norm] using hz))

private def mom (p : ℂ[X]) (n : ℕ) : C(ℂ, ℝ) := ⟨fun z ↦ ‖p.eval z‖ ^ n, by fun_prop⟩
private def realPart (p : ℂ[X]) : C(ℂ, ℝ) := ⟨fun z ↦ (p.eval z).re, by fun_prop⟩

private lemma avg_re (p : ℂ[X]) : avg (realPart p) = (p.eval 0).re := by
  change circleAverage (reCLM ∘ (fun z ↦ p.eval z)) 0 1 = _
  rw [reCLM.circleAverage_comp_comm p.continuous.continuousOn.circleIntegrable',
    p.differentiable.diffContOnCl.circleAverage]; rfl

private lemma avg_const (a : ℝ) : avg (ContinuousMap.const ℂ a) = a :=
  circleAverage_const a 0 1

private lemma step (k : ℕ) : avg (mom (block (k + 1)).1 2) = 2 * (2 : ℝ) ^ k ∧
    avg (mom (block (k + 1)).1 4) = (2 * (2 : ℝ) ^ k) ^ 2 +
      4 * (2 : ℝ) ^ k * avg (mom (block k).1 2) - 2 * avg (mom (block k).1 4) := by
  let p := (block k).1; let q := (block k).2; let W := cross (2 ^ k) p q; let N := (2 : ℝ) ^ k
  let p' := (block (k + 1)).1
  have ww : W.eval 0 = 0 := cross_zero ..
  have w2 : (W ^ 2).eval 0 = 0 := by rw [eval_pow, ww]; norm_num
  have S (z : ℂ) (hz : ‖z‖ = 1) : ‖p'.eval z‖ ^ 2 = 2 * N + 2 * (W.eval z).re := by
    change ‖eval z (p + X ^ (2 ^ k) * q)‖ ^ 2 = _
    simp only [eval_add, eval_mul, eval_pow, eval_X, add_norm, norm_mul, norm_pow, hz, one_pow,
      one_mul, W, cross_eval p q (block_degree k).1 hz]
    linarith [balance k hz]
  have h2 : avg (mom p' 2) = avg (ContinuousMap.const ℂ (2 * N) + (2 : ℝ) • realPart W) := by
    apply avg_eq; exact S
  have h4 : avg (mom p' 4) = avg (ContinuousMap.const ℂ ((2 * N) ^ 2) + (8 * N) • realPart W +
      (2 : ℝ) • realPart (W ^ 2) + (4 * N) • mom p 2 - (2 : ℝ) • mom p 4) := by
    apply avg_eq; intro z hz
    change ‖p'.eval z‖ ^ 4 = (2 * N) ^ 2 + (8 * N) * (W.eval z).re + 2 * ((W ^ 2).eval z).re +
      (4 * N) * ‖p.eval z‖ ^ 2 - 2 * ‖p.eval z‖ ^ 4
    have e := balance k hz; change ‖p.eval z‖ ^ 2 + ‖q.eval z‖ ^ 2 = 2 * N at e
    have prod : ‖W.eval z‖ ^ 2 = ‖p.eval z‖ ^ 2 * ‖q.eval z‖ ^ 2 := by
      rw [cross_eval p q (block_degree k).1 hz]; simp [norm_pow, hz]; ring
    have reSq : 2 * (W.eval z).re ^ 2 = ‖W.eval z‖ ^ 2 + ((W ^ 2).eval z).re := by
      rw [Complex.sq_norm, normSq_apply, eval_pow, pow_two (W.eval z), mul_re]; ring
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, S z hz]
    linear_combination 2 * reSq + 2 * prod + 2 * ‖p.eval z‖ ^ 2 * e
  simp only [map_add, map_sub, map_smul, avg_re, avg_const, ww, w2, zero_re, smul_eq_mul,
    mul_zero, add_zero] at h2 h4
  exact ⟨h2, h4⟩

end RudinShapiroMoment

open RudinShapiroMoment in
/-- **Fourth moment of the Rudin–Shapiro polynomials.** Set $P_0=1$ and
$P_{k+1}(z)=P_k(z^2)+zP_k(-z^2)$. For each $k\ge0$, the normalized unit-circle average of
$|P_k|^4$ equals $(4\cdot4^k-(-2)^k)/3$.

Source: S. B. Ekhad and D. Zeilberger, *Integrals involving Rudin–Shapiro polynomials and sketch
of a proof of Saffari's conjecture*, in *Analytic Number Theory, Modular Forms and
$q$-Hypergeometric Series*, Springer Proceedings in Mathematics & Statistics 221 (2017), 253–265,
[DOI](https://doi.org/10.1007/978-3-319-68376-8_15), read in
[arXiv:1605.06679v1](https://arxiv.org/pdf/1605.06679v1), defining recurrence pp. 1–2,
constant-term moment p. 2, and the formula for $M_2(k)$, p. 3, attributed there to Littlewood. -/
theorem rudin_shapiro_fourth_moment (P : ℕ → ℂ[X]) (h₀ : P 0 = 1)
    (h : ∀ k z, (P (k + 1)).eval z = (P k).eval (z ^ 2) + z * (P k).eval (-(z ^ 2))) (k : ℕ) :
    circleAverage (fun z ↦ ‖(P k).eval z‖ ^ 4) 0 1 = (4 * (4 : ℝ) ^ k - (-2) ^ k) / 3 := by
  have hp (j : ℕ) : P j = (block j).1 := by
    induction j with
    | zero => exact h₀
    | succ j ih =>
      have e : shuffle (block j).1 = (block (j + 1)).1 := by
        cases j with
        | zero => simp [block, shuffle]
        | succ j => exact (shuffle_blocks j).1
      rw [← e]; apply Polynomial.funext; intro z; rw [shuffle_eval, h, ih]
  have vals (j : ℕ) : avg (mom (block j).1 2) = (2 : ℝ) ^ j ∧
      avg (mom (block j).1 4) = (4 * (4 : ℝ) ^ j - (-2) ^ j) / 3 := by
    induction j with
    | zero =>
      have b (n : ℕ) : mom (block 0).1 n = ContinuousMap.const ℂ 1 := by ext z; simp [mom, block]
      simp only [b, avg_const]; norm_num
    | succ j ih =>
      have ⟨s, m⟩ := step j; rw [ih.1, ih.2] at m
      have sq : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
      constructor
      · rw [s, pow_succ]; ring
      · rw [m, pow_succ (4 : ℝ), pow_succ (-2 : ℝ)]; nlinarith only [sq]
  rw [hp k]; exact (vals k).2

end Polynomial
