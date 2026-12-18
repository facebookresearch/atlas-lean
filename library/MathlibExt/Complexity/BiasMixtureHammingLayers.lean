/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BinomialTail
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

private lemma kernel (n k : ℕ) (hk : k ≤ n) :
    (∫ p : ℝ in 0..1, p^k * (1-p)^(n-k)) = 1 / ((n+1:ℝ) * n.choose k) := by
  let c : ℝ := (n+1) * n.choose k
  have cp : 0 < c := mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos hk))
  have der x : HasDerivAt (binomTail (n+1) (k+1)) (c * (x^k * (1-x)^(n-k))) x := by
    simpa [c,Nat.succ_sub_succ_eq_sub,mul_assoc] using
      hasDerivAt_binomTail (n := n+1) (k := k+1) (by omega) (by omega) x
  have integ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun x _ => der x) (Continuous.intervalIntegrable (by fun_prop) ..)
  rw [intervalIntegral.integral_const_mul,binomTail_one_right (by omega),
    binomTail_zero_right (by omega),sub_zero] at integ
  apply (eq_div_iff cp.ne').mpr; simpa only [mul_comm] using integ

private lemma permLayer {n k : ℕ} (A B : Set.powersetCard (Fin n) k) :
    (𝔼 σ : Equiv.Perm (Fin n), if σ • A = B then (1:ℝ) else 0) = 1 / n.choose k := by
  classical
  let I := Set.powersetCard (Fin n) k
  let P := fun (V : I) => 𝔼 σ : Equiv.Perm (Fin n), if σ • A = V then (1:ℝ) else 0
  let _ : MulAction.IsPretransitive (Equiv.Perm (Fin n)) I := Set.powersetCard.isPretransitive
  have same (V : I) : P B = P V := by
    obtain ⟨τ,rfl⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin n)) B V
    dsimp only [P]; simp only [Fintype.expect_eq_sum_div_card]
    congr 1; rw [← Equiv.sum_comp (Equiv.mulLeft τ)
      (fun σ : Equiv.Perm (Fin n) => if σ • A = τ • B then (1:ℝ) else 0)]
    apply sum_congr rfl; intro σ _
    change (if σ • A = B then (1:ℝ) else 0) =
      (if (τ*σ) • A = τ • B then 1 else 0)
    simp only [mul_smul,smul_left_cancel_iff]
  have total : (∑ V : I,P V)=1 := by
    dsimp only [P]; rw [← expect_sum_comm]; simp
  have card : Fintype.card I = n.choose k := by
    simpa [I,Nat.card_eq_fintype_card] using Set.powersetCard.card (Fin n) k
  have nz : (n.choose k:ℝ) ≠ 0 := by
    have hk : k≤n := by simpa [Set.powersetCard.card_eq A] using card_le_univ (A : Finset (Fin n))
    exact_mod_cast (Nat.choose_pos hk).ne'
  change P B = _; simp_rw [← same] at total; simp [card] at total
  exact (eq_div_iff nz).mpr (by linarith)

/-- **A single uniform bias makes every Hamming layer equiprobable.**
First sample $p$ uniformly in $[0,1]$; conditional on $p$, draw independent bits of bias
$p$. A specified word of length $n$ and weight $k$ then has mass
$1/((n+1)\binom nk)$. Thus all $n+1$ weights are equally likely. Summing the masses of
all completions of any fixed pattern gives its original mass, including for an empty
pattern or a word with no unspecified positions. Equivalently, choose a uniform level
on a random maximal chain: permuting any fixed prefix of size $k$ samples its layer uniformly.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a–b), pp. 239–240, which asks for the equivalence of
uniform Hamming layers, sampling a random permutation path at a uniform level, and a uniform
mixture of Bernoulli biases, and for consistency under coordinate restriction. The word-mass,
permutation-prefix and marginal formulas are proved here. -/
theorem bias_mixture_hamming_layers :
    let W := fun n k : ℕ => ∫ p : ℝ in 0..1, p^k * (1-p)^(n-k)
    (∀ n k, k ≤ n → W n k = 1 / ((n+1:ℝ) * n.choose k)) ∧
      (∀ n k, k ≤ n → (n.choose k : ℝ) * W n k = 1 / (n+1:ℝ)) ∧
        (∀ n k m, k ≤ n → (∑ j ∈ range (m+1), (m.choose j : ℝ) * W (n+m) (k+j)) = W n k) ∧
        ∀ n k, ∀ A B : Set.powersetCard (Fin n) k,
          (𝔼 σ : Equiv.Perm (Fin n), if σ • A = B then (1:ℝ) else 0) / (n+1:ℝ) = W n k := by
  intro W; refine ⟨kernel,?_,?_,?_⟩
  · intro n k hk; rw [show W n k = _ from kernel n k hk]
    field_simp [Nat.choose_pos hk |>.ne']
  · intro n k m hk; dsimp only [W]; simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum (fun j _ =>
      Continuous.intervalIntegrable (by fun_prop) ..)]
    apply intervalIntegral.integral_congr; intro p _
    have fact j (hj : j ∈ range (m+1)) :
        (m.choose j : ℝ) * (p^(k+j) * (1-p)^(n+m-(k+j))) =
          (p^k*(1-p)^(n-k)) * (p^j*(1-p)^(m-j)*(m.choose j : ℝ)) := by
      have h := mem_range.mp hj; rw [show n+m-(k+j)=(n-k)+(m-j) by omega,pow_add,pow_add]; ring
    change (∑ j ∈ range (m+1), (m.choose j:ℝ)*(p^(k+j)*(1-p)^(n+m-(k+j))))=_
    rw [sum_congr rfl fact, ← mul_sum, ← add_pow]; simp
  · intro n k A B
    have hk : k ≤ n := by simpa [Set.powersetCard.card_eq A] using card_le_univ (A : Finset (Fin n))
    rw [permLayer,show W n k = _ from kernel n k hk,div_div, mul_comm ((n.choose k):ℝ)]

end MathlibExt.Complexity
