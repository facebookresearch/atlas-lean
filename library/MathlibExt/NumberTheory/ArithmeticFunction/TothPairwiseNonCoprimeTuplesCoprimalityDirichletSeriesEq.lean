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

import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Dirichlet series of the coprimality indicator

This module proves `MetaMathlibExt.coprimality_dirichlet_series_eq`.
-/

open Finset

namespace MetaMathlibExt

@[expose] public section

section Helpers

open CoprimalityDensityMoebiusConv (ite_forall_edges_eq_sum_powerset
  mem_image_finMulAntidiag_sub_one_iff sum_finMulAntidiag_mul_of_coprime
  sum_finMulAntidiag_prime_pow_eq_sum_antidiagonalTuple sum_image_finMulAntidiag_sub_one)

private lemma pi_series {k : ℕ} (b : Fin k → ℕ → ℂ)
    (hb : ∀ i, Summable fun n => ‖b i n‖) :
    Summable (fun n : Fin k → ℕ => ‖∏ i, b i (n i)‖) ∧
      (∑' n : Fin k → ℕ, ∏ i, b i (n i)) = ∏ i, ∑' n, b i n := by
  induction k with
  | zero =>
    simp only [Fin.prod_univ_zero]
    exact ⟨Summable.of_finite, by simp⟩
  | succ k ih =>
    obtain ⟨hT, hsumT⟩ := ih (fun i => b i.succ) (fun i => hb i.succ)
    let e := Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)
    have he (q : ℕ × (Fin k → ℕ)) :
        (∏ i, b i (e q i)) = b 0 q.1 * ∏ i, b i.succ (q.2 i) := by
      simp [e, Fin.prod_univ_succ]
    have hnorm := (hb 0).mul_norm hT
    have hcomp : Summable ((fun n : Fin (k + 1) → ℕ => ‖∏ i, b i (n i)‖) ∘ e) :=
      hnorm.congr (fun q => by simp only [Function.comp_apply, he])
    refine ⟨e.summable_iff.mp hcomp, ?_⟩
    rw [← e.tsum_eq]
    simp_rw [he]
    rw [← tsum_mul_tsum_of_summable_norm (hb 0) hT, hsumT, Fin.prod_univ_succ]

private noncomputable def dsTerm {k : ℕ} (E : Finset (Fin k × Fin k))
    (s : Fin k → ℂ) (n : Fin k → ℕ) : ℂ :=
  (coprimalityIndicator E n : ℂ) * ∏ i, (n i : ℂ) ^ (-s i)

private lemma dsTerm_mul {k : ℕ} (E : Finset (Fin k × Fin k))
    (s : Fin k → ℂ) (a b : Fin k → ℕ)
    (hab : Nat.Coprime (∏ i, a i) (∏ i, b i)) :
    dsTerm E s (a * b) = dsTerm E s a * dsTerm E s b := by
  unfold dsTerm
  rw [show coprimalityIndicator E (a * b) = _ from coprimalityIndicator_mul E a b hab,
    Nat.cast_mul]
  have hpow (i : Fin k) : ((a * b) i : ℂ) ^ (-s i) =
      (a i : ℂ) ^ (-s i) * (b i : ℂ) ^ (-s i) := by
    simpa only [Pi.mul_apply, Nat.cast_mul, Complex.ofReal_natCast] using
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg (a i)) (Nat.cast_nonneg (b i)) (-s i)
  simp_rw [hpow]
  rw [prod_mul_distrib]
  ring

private lemma dsTerm_one {k : ℕ} (E : Finset (Fin k × Fin k)) (s : Fin k → ℂ) :
    dsTerm E s (fun _ => 1) = 1 := by
  simp [dsTerm, coprimalityIndicator]

private lemma dsTerm_bound {k : ℕ} (E : Finset (Fin k × Fin k))
    (s : Fin k → ℂ) (n : Fin k → ℕ) :
    ‖dsTerm E s n‖ ≤ ‖∏ i, (n i : ℂ) ^ (-s i)‖ := by
  have hδ : ‖(coprimalityIndicator E n : ℂ)‖ ≤ 1 := by
    unfold coprimalityIndicator
    split_ifs <;> norm_num
  rw [dsTerm, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hδ

private lemma dsTerm_summable {k : ℕ} (E : Finset (Fin k × Fin k))
    (s : Fin k → ℂ) (hs : ∀ i, 1 < (s i).re) :
    Summable fun n : Fin k → ℕ => ‖dsTerm E s (fun i => n i + 1)‖ := by
  have hb (i : Fin k) : Summable fun n : ℕ => ‖((n + 1 : ℕ) : ℂ) ^ (-s i)‖ := by
    have h := summable_riemannZetaSummand (hs i)
    exact (summable_nat_add_iff 1).mpr h
  exact (pi_series (fun i n => ((n + 1 : ℕ) : ℂ) ^ (-s i)) hb).1.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun n => dsTerm_bound E s _)

private lemma dsTerm_eq_div {k : ℕ} (E : Finset (Fin k × Fin k))
    (s : Fin k → ℂ) (n : Fin k → ℕ) :
    dsTerm E s n = (coprimalityIndicator E n : ℂ) / ∏ i, (n i : ℂ) ^ s i := by
  simp only [dsTerm, Complex.cpow_neg, prod_inv_distrib, div_eq_mul_inv]

private lemma grouped_series {k : ℕ} (φ : (Fin k → ℕ) → ℂ)
    (hφ : Summable fun n : Fin k → ℕ => φ (fun i => n i + 1)) :
    HasSum (fun N => ∑ m ∈ Nat.finMulAntidiag k N, φ m)
      (∑' n : Fin k → ℕ, φ (fun i => n i + 1)) := by
  let P (n : Fin k → ℕ) := ∏ i, (n i + 1)
  have h := hφ.hasSum.tsum_fiberwise P
  have hf (N : ℕ) :
      (∑' n : ↑(P ⁻¹' {N}), φ (fun i => (n : Fin k → ℕ) i + 1)) =
        ∑ m ∈ Nat.finMulAntidiag k N, φ m := by
    have hset : P ⁻¹' {N} = ↑((Nat.finMulAntidiag k N).image (fun m i => m i - 1)) := by
      ext n
      simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_coe]
      exact mem_image_finMulAntidiag_sub_one_iff.symm
    rw [hset, Finset.tsum_subtype' _ (fun n : Fin k → ℕ => φ (fun i => n i + 1)),
      sum_image_finMulAntidiag_sub_one]
  exact h.congr_fun (fun N => (hf N).symm)

private lemma tuple_euler_product {k : ℕ} (E : Finset (Fin k × Fin k))
    (s : Fin k → ℂ) (hs : ∀ i, 1 < (s i).re) :
    HasProd (fun p : Nat.Primes => ∑' e : ℕ,
      ∑ n ∈ Nat.finMulAntidiag k ((p : ℕ) ^ e), dsTerm E s n)
      (∑' n : Fin k → ℕ, dsTerm E s (fun i => n i + 1)) := by
  let G (N : ℕ) := ∑ m ∈ Nat.finMulAntidiag k N, dsTerm E s m
  have hnorm := dsTerm_summable E s hs
  have hGa := grouped_series (fun n => (‖dsTerm E s n‖ : ℂ))
    (Complex.summable_ofReal.mpr hnorm)
  have hsumGa : Summable fun N => ∑ m ∈ Nat.finMulAntidiag k N, ‖dsTerm E s m‖ := by
    apply Complex.summable_ofReal.mp
    simpa only [Complex.ofReal_sum] using hGa.summable
  have hsumG : Summable fun N => ‖G N‖ :=
    hsumGa.of_nonneg_of_le (fun _ => norm_nonneg _) (fun N => norm_sum_le _ _)
  have h1 : G 1 = 1 := by simp [G, Nat.finMulAntidiag_one, dsTerm_one]
  have h0 : G 0 = 0 := by simp [G, Nat.finMulAntidiag_zero_right]
  have hmul : ∀ {m n}, Nat.Coprime m n → G (m * n) = G m * G n :=
    fun hmn => sum_finMulAntidiag_mul_of_coprime _ (dsTerm_mul E s) hmn
  have he := EulerProduct.eulerProduct_hasProd h1 hmul hsumG h0
  rw [(grouped_series (dsTerm E s) hnorm.of_norm).tsum_eq] at he
  exact he

private lemma exponent_series {k : ℕ} (φ : (Fin k → ℕ) → ℂ) (hφ : Summable φ) :
    (∑' e : ℕ, ∑ ν ∈ Finset.Nat.antidiagonalTuple k e, φ ν) = ∑' ν, φ ν := by
  let P (ν : Fin k → ℕ) := ∑ i, ν i
  have h := hφ.hasSum.tsum_fiberwise P
  have hf (e : ℕ) :
      (∑' ν : ↑(P ⁻¹' {e}), φ ν) = ∑ ν ∈ Finset.Nat.antidiagonalTuple k e, φ ν := by
    have hset : P ⁻¹' {e} = ↑(Finset.Nat.antidiagonalTuple k e) := by
      ext ν
      simp [P, Finset.Nat.mem_antidiagonalTuple]
    rw [hset, Finset.tsum_subtype' _ φ]
  exact (h.congr_fun (fun e => (hf e).symm)).tsum_eq

private lemma coprime_prime_powers {p a b : ℕ} (hp : p.Prime) :
    Nat.Coprime (p ^ a) (p ^ b) ↔ ¬ (a ≠ 0 ∧ b ≠ 0) := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  simp [ha, hb, Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero ha),
    Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hb), Nat.coprime_self, hp.ne_one]

private lemma local_expansion {k : ℕ} (E : Finset (Fin k × Fin k))
    (s : Fin k → ℂ) (p : Nat.Primes) (ν : Fin k → ℕ) :
    dsTerm E s (fun i => (p : ℕ) ^ ν i) =
      ∑ F ∈ E.powerset, (-1 : ℂ) ^ F.card *
        ∏ i, if i ∈ (univ.filter fun i => ∃ e ∈ F, e.1 = i ∨ e.2 = i)
          then (if ν i = 0 then 0 else (((p : ℕ) : ℂ) ^ (-s i)) ^ ν i)
          else (((p : ℕ) : ℂ) ^ (-s i)) ^ ν i := by
  classical
  have hδ : (coprimalityIndicator E (fun i => (p : ℕ) ^ ν i) : ℂ) =
      if ∀ e ∈ E, ¬ (ν e.1 ≠ 0 ∧ ν e.2 ≠ 0) then 1 else 0 := by
    unfold coprimalityIndicator
    simp_rw [coprime_prime_powers p.property]
    split_ifs <;> simp
  have hpow (i : Fin k) : (((p : ℕ) ^ ν i : ℕ) : ℂ) ^ (-s i) =
      (((p : ℕ) : ℂ) ^ (-s i)) ^ ν i := by
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  unfold dsTerm
  rw [hδ, ite_forall_edges_eq_sum_powerset E (fun i => ν i ≠ 0), sum_mul]
  simp_rw [hpow]
  refine sum_congr rfl fun F _ => ?_
  rw [mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  split_ifs <;> simp_all

private lemma geometric_tail {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' a : ℕ, if a = 0 then 0 else z ^ a) = z * (1 - z)⁻¹ := by
  have h := (summable_geometric_of_norm_lt_one hz).tsum_eq_add_tsum_ite 0
  simp only [pow_zero, tsum_geometric_of_norm_lt_one hz] at h
  have hn : 1 - z ≠ 0 := sub_ne_zero.mpr (fun he => by
    have := hz
    rw [← he, norm_one] at this
    exact lt_irrefl _ this)
  have ht : (∑' a : ℕ, if a = 0 then 0 else z ^ a) = (1 - z)⁻¹ - 1 := by
    linear_combination -h
  rw [ht]
  field_simp [hn]
  ring

private lemma local_series {k : ℕ} (E : Finset (Fin k × Fin k))
    (s : Fin k → ℂ) (hs : ∀ i, 1 < (s i).re) (p : Nat.Primes) :
    (∑' e : ℕ, ∑ n ∈ Nat.finMulAntidiag k ((p : ℕ) ^ e), dsTerm E s n) =
      (∏ i, (1 - ((p : ℕ) : ℂ) ^ (-s i))⁻¹) *
        ∑ F ∈ E.powerset, (-1 : ℂ) ^ F.card *
          ∏ i ∈ univ.filter (fun i => ∃ e ∈ F, e.1 = i ∨ e.2 = i),
            ((p : ℕ) : ℂ) ^ (-s i) := by
  classical
  let z (i : Fin k) := ((p : ℕ) : ℂ) ^ (-s i)
  let V (F : Finset (Fin k × Fin k)) :=
    univ.filter fun i : Fin k => ∃ e ∈ F, e.1 = i ∨ e.2 = i
  let b (F : Finset (Fin k × Fin k)) (i : Fin k) (a : ℕ) : ℂ :=
    if i ∈ V F then (if a = 0 then 0 else z i ^ a) else z i ^ a
  have hz (i : Fin k) : ‖z i‖ < 1 :=
    (Complex.norm_prime_cpow_le_one_half p (hs i)).trans_lt (by norm_num)
  have hb (F : Finset (Fin k × Fin k)) (i : Fin k) :
      Summable fun a => ‖b F i a‖ := by
    refine (summable_norm_geometric_of_norm_lt_one (hz i)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun a => ?_
    dsimp [b]
    split_ifs <;> simp
  have hprod (F : Finset (Fin k × Fin k)) :
      Summable fun ν : Fin k → ℕ => ‖∏ i, b F i (ν i)‖ := (pi_series (b F) (hb F)).1
  have hterm : Summable fun ν : Fin k → ℕ => dsTerm E s (fun i => (p : ℕ) ^ ν i) := by
    have h := (pi_series (fun i a => z i ^ a)
      (fun i => summable_norm_geometric_of_norm_lt_one (hz i))).1
    refine (h.of_nonneg_of_le (fun _ => norm_nonneg _) fun ν => ?_).of_norm
    have hpow (i : Fin k) : (((p : ℕ) ^ ν i : ℕ) : ℂ) ^ (-s i) = z i ^ ν i := by
      rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
    simpa only [hpow] using dsTerm_bound E s (fun i => (p : ℕ) ^ ν i)
  simp_rw [sum_finMulAntidiag_prime_pow_eq_sum_antidiagonalTuple p.property]
  rw [exponent_series _ hterm]
  simp_rw [local_expansion]
  change (∑' ν : Fin k → ℕ, ∑ F ∈ E.powerset, (-1 : ℂ) ^ F.card * ∏ i, b F i (ν i)) = _
  rw [Summable.tsum_finsetSum (fun F _ => (hprod F).of_norm.mul_left _)]
  simp_rw [tsum_mul_left, (pi_series (b _) (hb _)).2]
  rw [mul_sum]
  refine sum_congr rfl fun F _ => ?_
  have hi (i : Fin k) : (∑' a, b F i a) =
      (if i ∈ V F then z i else 1) * (1 - z i)⁻¹ := by
    by_cases h : i ∈ V F
    · simp only [b, h, ite_true]
      exact geometric_tail (hz i)
    · simp only [b, h, ite_false, one_mul]
      exact tsum_geometric_of_norm_lt_one (hz i)
  simp_rw [hi]
  rw [prod_mul_distrib, Fintype.prod_ite_mem]
  dsimp only [V, z]
  ring

end Helpers

/-- **Dirichlet series of the coprimality indicator.** Let $k \ge 2$, let $E$ be a set of pairs
$(a, b)$ with $1 \le a < b \le k$, let $G$ be the graph on $\{1, \dots, k\}$ with edge set $E$, and
let $J$ be a vertex cover of $G$, that is, every edge of $E$ has an endpoint in $J$. Let
$\delta_G(n_1, \dots, n_k)$ be $1$ if $\gcd(n_a, n_b) = 1$ for every $(a, b) \in E$, and $0$
otherwise. For $L \subseteq J$ let $N(L)$ be the set of vertices adjacent to some vertex of $L$.
Then for all complex numbers $s_1, \dots, s_k$ with $\operatorname{Re} s_i > 1$ for every $i$,
$$\sum_{n_1, \dots, n_k \ge 1} \frac{\delta_G(n_1, \dots, n_k)}{n_1^{s_1} \cdots n_k^{s_k}} =
\zeta(s_1) \cdots \zeta(s_k) \prod_p \sum_{L} \prod_{\ell \in L} p^{-s_\ell}
\prod_{i \in (J \setminus L) \cup (N(L) \setminus J)} \left(1 - p^{-s_i}\right),$$
where $\zeta$ is the Riemann zeta function, the product runs over all primes $p$, and the sum over
all independent sets $L \subseteq J$ of $G$, that is, subsets of $J$ such that no edge of $E$ has
both endpoints in $L$.

Source: László Tóth, *On the Asymptotic Density of k-tuples of Positive
Integers with Pairwise Non-Coprime Components*, Journal of Integer Sequences 27
(2024), Article 24.8.5, Theorem 7 (`jis-2024-24.8.5-thm-7`). -/
public theorem coprimality_dirichlet_series_eq {k : ℕ} (hk : 2 ≤ k)
    (E : Finset (Fin k × Fin k)) (hE : ∀ e ∈ E, e.1 < e.2)
    (J : Finset (Fin k)) (hJ : ∀ e ∈ E, e.1 ∈ J ∨ e.2 ∈ J)
    (s : Fin k → ℂ) (hs : ∀ i, 1 < (s i).re) :
    ∑' n : Fin k → ℕ, (coprimalityIndicator E (fun i => n i + 1) : ℂ) /
        ∏ i, ((n i + 1 : ℕ) : ℂ) ^ s i =
      (∏ i, riemannZeta (s i)) *
        ∏' p : Nat.Primes, ∑ L ∈ J.powerset.filter (fun L => ∀ e ∈ E, ¬ (e.1 ∈ L ∧ e.2 ∈ L)),
          (∏ l ∈ L, ((p : ℕ) : ℂ) ^ (-s l)) *
            ∏ i ∈ (J \ L) ∪ ((univ.filter fun i => ∃ l ∈ L, (l, i) ∈ E ∨ (i, l) ∈ E) \ J),
              (1 - ((p : ℕ) : ℂ) ^ (-s i))
    := by
  classical
  have _ := hk
  let D (p : Nat.Primes) : ℂ :=
    ∑ L ∈ J.powerset.filter (fun L => ∀ e ∈ E, ¬ (e.1 ∈ L ∧ e.2 ∈ L)),
      (∏ l ∈ L, ((p : ℕ) : ℂ) ^ (-s l)) *
        ∏ i ∈ (J \ L) ∪ ((univ.filter fun i => ∃ l ∈ L, (l, i) ∈ E ∨ (i, l) ∈ E) \ J),
          (1 - ((p : ℕ) : ℂ) ^ (-s i))
  have hlocal (p : Nat.Primes) :
      (∑' e : ℕ, ∑ n ∈ Nat.finMulAntidiag k ((p : ℕ) ^ e), dsTerm E s n) =
        (∏ i, (1 - ((p : ℕ) : ℂ) ^ (-s i))⁻¹) * D p := by
    rw [local_series E s hs p,
      CoprimalityDensityIndependentSet.sum_edges_eq_sum_independent_weighted,
      sum_independent_weight_eq_sum_vertex_cover E J hJ]
  have hDnorm : Summable fun p : Nat.Primes => ‖D p - 1‖ := by
    apply coprimality_euler_factor_summable E hE J hJ s
    intro T _ hT
    have hne : T.Nonempty := card_pos.mp (by omega)
    have hsum := sum_lt_sum_of_nonempty hne (fun i (_ : i ∈ T) => hs i)
    have hc : 1 < (T.card : ℝ) := by exact_mod_cast (show 1 < T.card by omega)
    simp only [sum_const, nsmul_eq_mul, mul_one, Complex.re_sum] at hsum ⊢
    exact hc.trans hsum
  have hD : Multipliable D := by
    simpa only [add_sub_cancel] using multipliable_one_add_of_summable hDnorm
  have hζ : HasProd (fun p : Nat.Primes =>
      ∏ i, (1 - ((p : ℕ) : ℂ) ^ (-s i))⁻¹) (∏ i, riemannZeta (s i)) :=
    hasProd_prod (fun i _ => riemannZeta_eulerProduct_hasProd (hs i))
  have he := (tuple_euler_product E s hs).congr_fun (fun p => (hlocal p).symm)
  have hprod := hζ.mul hD.hasProd
  simpa only [dsTerm_eq_div] using he.unique hprod

end

end MetaMathlibExt
