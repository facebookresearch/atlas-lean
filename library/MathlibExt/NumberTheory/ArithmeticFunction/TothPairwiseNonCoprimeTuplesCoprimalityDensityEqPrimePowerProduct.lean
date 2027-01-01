/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Fintype.Pi
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.NumberTheory.ArithmeticFunction.CoprimalityDensityIndependentSet
public import MathlibExt.NumberTheory.ArithmeticFunction.CoprimalityIndicatorMultiplicativity
public import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuples
public import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesCoprimalityDensityEqVertexCoverProduct
public import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesExactlyCoprimePairsCountAsymp
public import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesCoprimalityDensityEqTsumMoebiusConv
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.GCD.Basic

/-!
# Prime-power Euler product for the coprimality density

* `coprimalityDensity_eq_prime_power_product`
-/

open Finset

namespace MetaMathlibExt

@[expose] public section

section Helpers

private lemma hasSum_fin_prod {k : ℕ} (f : Fin k → ℕ → ℝ) (a : Fin k → ℝ)
    (hn : ∀ i n, 0 ≤ f i n) (hs : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun ν : Fin k → ℕ => ∏ i, f i (ν i)) (∏ i, a i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := ih (fun i => f i.succ) (fun i => a i.succ)
      (fun i => hn i.succ) (fun i => hs i.succ)
    have hm := (hs 0).mul ht ((hs 0).summable.mul_of_nonneg ht.summable (hn 0)
      (fun ν => prod_nonneg fun i _ => hn i.succ (ν i)))
    rw [Fin.prod_univ_succ]
    apply (Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)).hasSum_iff.mp
    simpa only [Function.comp_def, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ] using hm

private lemma coprime_prime_powers_iff {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    Nat.Coprime (p ^ a) (p ^ b) ↔ ¬ (a ≠ 0 ∧ b ≠ 0) := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero ha),
    Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hb)]
  simp [Nat.coprime_self, hp.ne_one, ha, hb]

-- Sum the normalized geometric weights with the exponent constrained to be zero or nonzero.
private lemma hasSum_geometric_constrained {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1)
    (P : Prop) [Decidable P] :
    HasSum (fun n : ℕ => if P ↔ n ≠ 0 then (1 - x) * x ^ n else 0)
      (if P then x else 1 - x) := by
  have hz := hasSum_ite_eq (0 : ℕ) (1 - x)
  have hnorm : HasSum (fun n : ℕ => (1 - x) * x ^ n) 1 := by
    simpa only [mul_inv_cancel₀ (sub_ne_zero.mpr hx'.ne')] using
      (hasSum_geometric_of_lt_one hx hx').mul_left (1 - x)
  by_cases h : P
  · rw [ite_eq_left h]
    convert hnorm.sub hz using 1
    · funext n
      by_cases hn : n = 0 <;> simp [h, hn]
    · ring
  · convert hz using 1
    · funext n
      by_cases hn : n = 0 <;> simp [h, hn]
    · simp [h]

private lemma prime_power_factor {k : ℕ} (E : Finset (Fin k × Fin k)) (p : Nat.Primes) :
    (∑ S ∈ univ.filter (fun S : Finset (Fin k) => ∀ e ∈ E, ¬ (e.1 ∈ S ∧ e.2 ∈ S)),
      (1 / ((p : ℕ) : ℝ)) ^ S.card * (1 - 1 / ((p : ℕ) : ℝ)) ^ (k - S.card)) =
      (1 - 1 / ((p : ℕ) : ℝ)) ^ k *
        ∑' ν : Fin k → ℕ, (coprimalityIndicator E (fun i => (p : ℕ) ^ ν i) : ℝ) /
          ((p : ℕ) : ℝ) ^ (∑ i, ν i) := by
  classical
  let x : ℝ := 1 / ((p : ℕ) : ℝ)
  have hp : 1 < ((p : ℕ) : ℝ) := by exact_mod_cast p.property.one_lt
  have hx : 0 ≤ x := by positivity
  have hx' : x < 1 := (div_lt_one (by positivity)).2 hp
  let sets := univ.filter (fun S : Finset (Fin k) => ∀ e ∈ E, ¬ (e.1 ∈ S ∧ e.2 ∈ S))
  let weight (S : Finset (Fin k)) (ν : Fin k → ℕ) : ℝ :=
    ∏ i, if i ∈ S ↔ ν i ≠ 0 then (1 - x) * x ^ ν i else 0
  have hsum (S : Finset (Fin k)) :
      HasSum (weight S) (x ^ S.card * (1 - x) ^ (k - S.card)) := by
    convert hasSum_fin_prod _ _
      (fun i n => show 0 ≤ (if i ∈ S ↔ n ≠ 0 then (1 - x) * x ^ n else 0) by
        split <;> positivity)
      (fun i => hasSum_geometric_constrained hx hx' (i ∈ S)) using 1
    rw [prod_ite, filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff]
    simp [card_sdiff_of_subset (subset_univ S)]
  -- Only the set of nonzero exponents can contribute to the sum over independent sets.
  have hweight (ν : Fin k → ℕ) :
      (∑ S ∈ sets, weight S ν) = (1 - x) ^ k *
        ((coprimalityIndicator E (fun i => (p : ℕ) ^ ν i) : ℝ) /
          ((p : ℕ) : ℝ) ^ (∑ i, ν i)) := by
    let support := univ.filter fun i => ν i ≠ 0
    have hsupport (S : Finset (Fin k)) : (∀ i, i ∈ S ↔ ν i ≠ 0) ↔ S = support := by
      simp only [Finset.ext_iff, support, mem_filter, mem_univ, true_and]
    have hindicator : (∀ e ∈ E, Nat.Coprime ((p : ℕ) ^ ν e.1) ((p : ℕ) ^ ν e.2)) ↔
        support ∈ sets := by
      simp only [sets, support, mem_filter, mem_univ, true_and, coprime_prime_powers_iff p.property]
    simp only [weight, Fintype.prod_ite_zero, hsupport, sum_ite_eq', coprimalityIndicator,
      hindicator]
    by_cases h : support ∈ sets
    · simp only [h, ite_true, Nat.cast_one, Finset.prod_mul_distrib, prod_const, card_univ,
        Fintype.card_fin, prod_pow_eq_pow_sum, one_div]
      rw [show x = ((p : ℕ) : ℝ)⁻¹ from one_div _, inv_pow]
    · simp [h]
  rw [← tsum_mul_left]
  have htotal := hasSum_sum (s := sets) fun S _ => hsum S
  exact (htotal.congr_fun fun ν => (hweight ν).symm).tsum_eq.symm

end Helpers

/-- **Prime-power Euler product for the coprimality density.** Let $k \ge 2$, let $E$ be a set of
pairs $(a, b)$ with $1 \le a < b \le k$, let $G$ be the graph on $\{1, \dots, k\}$ with edge set
$E$, and let $A_G$ be its coprimality density. For natural numbers $n_1, \dots, n_k$ let
$\delta_G(n_1, \dots, n_k)$ be $1$ if $\gcd(n_a, n_b) = 1$ for every $(a, b) \in E$, and $0$
otherwise. Then
$$A_G = \prod_p \left(1 - \frac{1}{p}\right)^k \sum_{\nu \in \mathbb{N}^k}
\frac{\delta_G(p^{\nu_1}, \dots, p^{\nu_k})}{p^{\nu_1 + \dots + \nu_k}},$$
the product running over all primes $p$ and the sum over all $k$-tuples $\nu$ of natural numbers
(zero allowed).

Source: László Tóth, *On the Asymptotic Density of k-tuples of Positive
Integers with Pairwise Non-Coprime Components*, Journal of Integer Sequences 27
(2024), Article 24.8.5, Theorem 9 (`jis-2024-24.8.5-thm-9`). -/
public theorem coprimalityDensity_eq_prime_power_product {k : ℕ} (hk : 2 ≤ k)
    (E : Finset (Fin k × Fin k)) (hE : ∀ e ∈ E, e.1 < e.2) :
    coprimalityDensity E =
      ∏' p : Nat.Primes, (1 - 1 / ((p : ℕ) : ℝ)) ^ k *
        ∑' ν : Fin k → ℕ, (coprimalityIndicator E (fun i => (p : ℕ) ^ ν i) : ℝ) /
          ((p : ℕ) : ℝ) ^ (∑ i, ν i)
    := by
  classical
  have _ := hk
  have _ := hE
  rw [coprimalityDensity_eq_vertex_cover_product E univ (by simp)]
  apply tprod_congr
  intro p
  have hs (S : Finset (Fin k)) : S \ univ = ∅ :=
    sdiff_eq_empty_iff_subset.mpr (subset_univ S)
  simpa only [powerset_univ, hs, card_empty, add_zero,
    card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] using prime_power_factor E p

end

end MetaMathlibExt
