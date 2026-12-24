/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import MathlibExt.Combinatorics.Enumerative.Partition.Overpartition
public import MathlibExt.NumberTheory.SquareRepresentationCongruences
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.MercaSignedTriangularSum
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence
import MathlibExt.NumberTheory.GlaisherOverpartitionDivisors
import MathlibExt.RingTheory.PowerSeries.SeriesDivisorCalculus
import MathlibExt.RingTheory.PowerSeries.SeriesDivisorProduct

/-!
# Glaisher's divisor functions as series-divisors

The divisor sums for partitions, restricted partitions, overpartitions, squares, and
triangular numbers satisfy their generating-function convolution recurrences.
The proof combines finite-product recurrences, coefficient stabilization, and the
series-divisor calculus. A weighted triangular convolution supplies the triangular
product identity.

Source: Hartosh Singh Bal and Gaurav Bhatnagar, *Glaisher's Divisors and Infinite
Products*, Journal of Integer Sequences 27 (2024), Article 24.1.6, Theorem 9.
-/

open PowerSeries Finset Filter
open scoped PowerSeries.WithPiTopology
open scoped ArithmeticFunction.sigma

namespace MetaMathlibExt

@[expose] public section

/-- `σ(m)` as an integer. -/
local notation "σ₁" m:max => ((σ 1 m : ℕ) : ℤ)
/-- `d_B(m)`: sum of the odd divisors of `m`. -/
local notation "dB" m:max => ∑ d ∈ Nat.divisors m with Odd d, (d : ℤ)
/-- `d_C(m)`: sum of the even divisors of `m`. -/
local notation "dC" m:max => ∑ d ∈ Nat.divisors m with Even d, (d : ℤ)
/-- `d_D(m)`: sum of the divisors `d` of `m` with `m / d` odd. -/
local notation "dD" m:max => ∑ d ∈ Nat.divisors m with Odd (m / d), (d : ℤ)
/-- `d_E(m)`: sum of the divisors `d` of `m` with `m / d` even. -/
local notation "dE" m:max => ∑ d ∈ Nat.divisors m with Even (m / d), (d : ℤ)
/-- `d_F(m) = ∑_{d ∣ m} (-1)^(d-1) d`. -/
local notation "dF" m:max => ∑ d ∈ Nat.divisors m, (-1 : ℤ) ^ (d - 1) * (d : ℤ)
/-- `d_G(m) = ∑_{d ∣ m} (-1)^(m/d-1) d`. -/
local notation "dG" m:max => ∑ d ∈ Nat.divisors m, (-1 : ℤ) ^ (m / d - 1) * (d : ℤ)
/-- `p(m)`, the number of partitions of `m`. -/
local notation "pp" m:max => ((Fintype.card (Nat.Partition m) : ℕ) : ℤ)
/-- `p_o(m)`, the number of partitions of `m` into odd parts. -/
local notation "po" m:max => ((Finset.card (Nat.Partition.odds m) : ℕ) : ℤ)
/-- `p_d(m)`, the number of partitions of `m` into distinct parts. -/
local notation "pd" m:max => ((Finset.card (Nat.Partition.distincts m) : ℕ) : ℤ)
set_option quotPrecheck false in
/-- `p_e(m)`, the number of partitions of `m` into even parts. -/
local notation "pe" m:max =>
  ((Finset.card (Finset.filter (fun π : Nat.Partition m => ∀ i ∈ π.parts, Even i)
    Finset.univ) : ℕ) : ℤ)
/-- `p̄(m)`, the number of overpartitions of `m`. -/
local notation "pbar" m:max => ((Nat.card (Nat.Overpartition m) : ℕ) : ℤ)
private lemma geometric_recurrence (n : ℕ) :
    (n : ℤ) * coeff n (PowerSeries.mk (fun _ ↦ (1 : ℤ))) =
      ∑ i ∈ Icc 1 n, (1 : ℤ) * coeff (n - i) (PowerSeries.mk (fun _ ↦ (1 : ℤ))) := by
  simp

private lemma product_recurrence (F : ℕ → ℤ⟦X⟧) (u : ℕ → ℕ → ℤ) (A : ℤ⟦X⟧)
    (hA : HasProd F A)
    (hF : ∀ j n : ℕ, (n : ℤ) * coeff n (F j) =
      ∑ i ∈ Icc 1 n, (if j + 1 ∣ i then (j + 1 : ℤ) * u (j + 1) (i / (j + 1))
        else 0) * coeff (n - i) (F j)) (n : ℕ) :
    (n : ℤ) * coeff n A = ∑ i ∈ Icc 1 n,
      (∑ d ∈ Nat.divisors i, (d : ℤ) * u d (i / d)) * coeff (n - i) A := by
  let w (j i : ℕ) : ℤ :=
    if j + 1 ∣ i then (j + 1 : ℤ) * u (j + 1) (i / (j + 1)) else 0
  have hp (s : Finset ℕ) (k : ℕ) : (k : ℤ) * coeff k (∏ j ∈ s, F j) =
      ∑ i ∈ Icc 1 k, (∑ j ∈ s, w j i) * coeff (k - i) (∏ j ∈ s, F j) := by
    induction s using Finset.induction_on generalizing k with
    | empty => cases k <;> simp [coeff_one]
    | @insert j s hj ih =>
      simpa only [prod_insert hj, sum_insert hj] using
        series_divisor_add_of_mul _ _ (w j) (fun i ↦ ∑ a ∈ s, w a i) (hF j) ih k
  have hc (k : ℕ) : ∀ᶠ s : Finset ℕ in atTop, coeff k (∏ j ∈ s, F j) = coeff k A := by
    exact (((WithPiTopology.continuous_coeff ℤ k).tendsto A).comp hA).eventually
      ((isOpen_discrete {coeff k A}).mem_nhds (by simp))
  obtain ⟨s, hs, hc⟩ := ((eventually_ge_atTop (range n)).and
    ((eventually_all_finset _).mpr fun k (_ : k ∈ range (n + 1)) ↦ hc k)).exists
  have hw (i : ℕ) (hi : i ∈ Icc 1 n) :
      ∑ j ∈ s, w j i = ∑ d ∈ Nat.divisors i, (d : ℤ) * u d (i / d) := by
    rw [show (∑ j ∈ s, w j i) =
      ∑ j ∈ s.filter (fun j ↦ j + 1 ∣ i), (j + 1 : ℤ) * u (j + 1) (i / (j + 1))
      by simp [w, sum_filter]]
    refine sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j hj
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hj).2,
        Nat.ne_zero_of_lt (mem_Icc.mp hi).1⟩
    · intro a _ b _ hab
      omega
    · intro d hd
      have hdpos := Nat.pos_of_mem_divisors hd
      have hdle := (Nat.divisor_le hd).trans (mem_Icc.mp hi).2
      refine ⟨d - 1, mem_filter.mpr ⟨hs (mem_range.mpr (by omega)), ?_⟩, by omega⟩
      simpa [Nat.sub_add_cancel hdpos] using Nat.dvd_of_mem_divisors hd
  rw [← hc n (mem_range.mpr (Nat.lt_succ_self n)), hp]
  exact sum_congr rfl fun i hi ↦ by
    rw [hw i hi, hc (n - i) (mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le ..)))]

private lemma restricted_recurrence (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    (n : ℤ) * (Nat.Partition.restricted n P).card = ∑ i ∈ Icc 1 n,
      (∑ d ∈ Nat.divisors i with P d, (d : ℤ)) *
        ((Nat.Partition.restricted (n - i) P).card : ℤ) := by
  let G : ℤ⟦X⟧ := PowerSeries.mk fun _ ↦ 1
  let F (j : ℕ) : ℤ⟦X⟧ := if P (j + 1) then expand (j + 1) (Nat.succ_ne_zero j) G else 1
  have hf (j : ℕ) : (∑' k : ℕ, (X : ℤ⟦X⟧) ^ ((j + 1) * k)) =
      expand (j + 1) (Nat.succ_ne_zero j) G := by
    apply mul_right_cancel₀ (show (1 - X ^ (j + 1) : ℤ⟦X⟧) ≠ 0 by
      intro h
      have hh := congrArg constantCoeff h
      simp at hh)
    calc
      (∑' k : ℕ, X ^ ((j + 1) * k)) * (1 - X ^ (j + 1)) = 1 := by
        simpa only [pow_mul] using
          WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
            (f := (X : ℤ⟦X⟧) ^ (j + 1)) (by simp)
      _ = expand (j + 1) (Nat.succ_ne_zero j) G * (1 - X ^ (j + 1)) := by
        simpa [G, expand_X, Pi.one_def] using
          (congrArg (expand (j + 1) (Nat.succ_ne_zero j))
            (mk_one_mul_one_sub_eq_one ℤ)).symm
  have hA : HasProd F (PowerSeries.mk fun k ↦
      ((Nat.Partition.restricted k P).card : ℤ)) := by
    simpa only [F, hf] using Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ P
  have hF (j k : ℕ) : (k : ℤ) * coeff k (F j) = ∑ i ∈ Icc 1 k,
      (if j + 1 ∣ i then (j + 1 : ℤ) * (if P (j + 1) then 1 else 0) else 0) *
        coeff (k - i) (F j) := by
    by_cases hj : P (j + 1)
    · simpa [F, hj, G] using
        (series_divisor_calculus G (fun _ ↦ 1) geometric_recurrence).2.2.1
          (j + 1) (Nat.succ_ne_zero j) k
    · cases k <;> simp [F, hj, coeff_one]
  have h := product_recurrence F (fun d _ ↦ if P d then 1 else 0) _ hA hF n
  simpa only [coeff_mk, mul_ite, mul_one, mul_zero, sum_filter] using h

private lemma even_divisors_eq_twice_even_cofactors (n : ℕ) : (dC n) = 2 * dE n := by
  by_cases hn : n = 0
  · subst n
    simp
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun d _ ↦ 2 * d) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd, he⟩ := Finset.mem_filter.mp hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨by simpa [Nat.mul_comm] using
        (Nat.dvd_div_iff_mul_dvd hdvd).mp he.two_dvd, hn⟩, even_two_mul d⟩
  · intro a _ b _ h
    omega
  · intro d hd
    obtain ⟨hd, he⟩ := Finset.mem_filter.mp hd
    obtain ⟨k, hk⟩ := he
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hkvd : k ∣ n := by
      apply dvd_trans (show k ∣ d by rw [hk]; exact dvd_add (dvd_refl k) (dvd_refl k)) hdvd
    refine ⟨k, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hkvd, hn⟩, ?_⟩, by omega⟩
    apply even_iff_two_dvd.mpr
    apply (Nat.dvd_div_iff_mul_dvd hkvd).mpr
    simpa only [hk, Nat.mul_two] using hdvd
  · intro d _
    simp

private lemma sign_pred (k : ℕ) (hk : 0 < k) :
    (-1 : ℤ) ^ (k - 1) = if Odd k then 1 else -1 := by
  have he : Even (k - 1) ↔ Odd k := by
    rw [Nat.even_iff, Nat.odd_iff]
    omega
  simp only [neg_one_pow_eq_ite, he]

private lemma alternating_cofactor_eq_odd_divisors (n : ℕ) : dG n = dB n := by
  have hparts : dB n + dC n = ∑ d ∈ Nat.divisors n, (d : ℤ) := by
    simpa only [Nat.not_odd_iff_even] using sum_filter_add_sum_filter_not
      (Nat.divisors n) Odd (fun d ↦ (d : ℤ))
  have hcofactors : dD n + dE n = ∑ d ∈ Nat.divisors n, (d : ℤ) := by
    simpa only [Nat.not_odd_iff_even] using sum_filter_add_sum_filter_not
      (Nat.divisors n) (fun d ↦ Odd (n / d)) (fun d ↦ (d : ℤ))
  have hsign : dG n = dD n - dE n := by
    rw [sum_filter, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun d hd ↦ ?_
    rw [sign_pred (n / d) (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd))]
    by_cases he : Odd (n / d) <;> simp [he, ← Nat.not_odd_iff_even]
  rw [hsign]
  have h := even_divisors_eq_twice_even_cofactors n
  linarith

/-- The square theta coefficient counts all integer square roots, without an interval bound. -/
public theorem coeff_squareThetaSeries_eq_ncard (n : ℕ) : coeff n squareThetaSeries =
    ((Set.ncard {k : ℤ | k ^ 2 = (n : ℤ)} : ℕ) : ℤ) := by
  have hs : {k : ℤ | k ^ 2 = (n : ℤ)} =
      ↑((Icc (-(n : ℤ)) n).filter (fun k : ℤ ↦ k ^ 2 = (n : ℤ))) := by
    ext k
    simp only [Set.mem_ofPred_eq, mem_coe, mem_filter, mem_Icc]
    refine ⟨fun h ↦ ⟨⟨?_, ?_⟩, h⟩, And.right⟩
    · have hb := Int.le_self_sq (-k)
      rw [neg_sq, h] at hb
      omega
    · simpa only [h] using Int.le_self_sq k
  rw [hs, Set.ncard_coe_finset, squareThetaSeries, coeff_mk]

private lemma coeff_count_mul (f : ℕ → ℕ) (hf : ∀ k, k ≤ f k)
    (w : ℕ → ℤ) (A : ℤ⟦X⟧) (n : ℕ) :
    coeff n ((PowerSeries.mk fun i ↦ w i * (Set.ncard {k : ℕ | f k = i} : ℤ)) * A) =
      ∑ k ∈ (range (n + 1)).filter (fun k ↦ f k ≤ n), w (f k) * coeff (n - f k) A := by
  let s := (range (n + 1)).filter (fun k ↦ f k ≤ n)
  have hmap (k : ℕ) (hk : k ∈ s) : f k ∈ range (n + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hk).2)
  have hsum := sum_fiberwise_of_maps_to' hmap (fun i ↦ w i * coeff (n - i) A)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← hsum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hs : {k : ℕ | f k = i} = ↑(s.filter (fun k ↦ f k = i)) := by
    ext k
    simp only [Set.mem_ofPred_eq, mem_coe, mem_filter, mem_range, s]
    refine ⟨fun h ↦ ⟨⟨?_, ?_⟩, h⟩, fun h ↦ h.2⟩
    · have := hf k
      have := mem_range.mp hi
      omega
    · have := mem_range.mp hi
      omega
  rw [coeff_mk, hs, Set.ncard_coe_finset, sum_const, nsmul_eq_mul]
  ring

private lemma triangular_divisor_sequence (n : ℕ) :
    (-1 : ℤ) ^ n * ((if 2 ∣ n then 2 * dB (n / 2) else 0) - σ₁ n) = dF n := by
  have hF : dF n = dB n - dC n := by
    rw [sum_filter, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun d hd ↦ ?_
    rw [sign_pred d (Nat.pos_of_mem_divisors hd)]
    by_cases ho : Odd d <;> simp [ho, ← Nat.not_odd_iff_even]
  have hsum : dB n + dC n = σ₁ n := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
    simpa only [Nat.not_odd_iff_even] using sum_filter_add_sum_filter_not
      (Nat.divisors n) Odd (fun d ↦ (d : ℤ))
  by_cases hn : 2 ∣ n
  · have hodd : dB (n / 2) = dB n := by
      by_cases hz : n = 0
      · subst n
        rfl
      have hhalf : n / 2 ≠ 0 := Nat.ne_zero_of_lt
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hn) (by decide))
      congr 1
      ext d
      simp only [mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd, _⟩, ho⟩
        exact ⟨⟨hd.trans (Nat.div_dvd_of_dvd hn), hz⟩, ho⟩
      · rintro ⟨⟨hd, _⟩, ho⟩
        exact ⟨⟨(Nat.dvd_div_iff_mul_dvd hn).mpr
          (ho.coprime_two_left.mul_dvd_of_dvd_of_dvd hn hd), hhalf⟩, ho⟩
    rw [(even_iff_two_dvd.mpr hn).neg_one_pow, ite_eq_left hn, one_mul, hodd, hF]
    linarith
  · have hC : dC n = 0 := by
      refine sum_eq_zero fun d hd ↦ ?_
      obtain ⟨hd, he⟩ := mem_filter.mp hd
      exact (hn (he.two_dvd.trans (Nat.dvd_of_mem_divisors hd))).elim
    have ho : Odd n := Nat.not_even_iff_odd.mp (fun h ↦ hn h.two_dvd)
    rw [ho.neg_one_pow, ite_eq_right hn, zero_sub, neg_one_mul, neg_neg, hF, hC, sub_zero]
    linarith

/-- **Glaisher's divisor functions as series-divisors.** Let $n$ be a natural number. For a
positive integer $m$, write $\sigma(m)$ for the sum of the divisors of $m$, $d_B(m)$ and
$d_C(m)$ for the sums of the odd and of the even divisors of $m$, $d_D(m)$ and $d_E(m)$ for the
sums of the divisors $d$ of $m$ with $m/d$ odd and with $m/d$ even,
$d_F(m) = \sum_{d \mid m} (-1)^{d-1} d$ and $d_G(m) = \sum_{d \mid m} (-1)^{m/d-1} d$, and set all
of these to $0$ at $m = 0$. Let $p(m)$, $p_o(m)$, $p_e(m)$ and $p_d(m)$ be the numbers of
partitions of $m$, of partitions of $m$ into odd parts, into even parts and into distinct parts,
let $\bar p(m)$ be the number of overpartitions of $m$, let $r(m)$ be the number of integers $k$
with $k^2 = m$, and let $t(m)$ be the number of natural numbers $k$ with $k(k+1)/2 = m$. Then
$d_C(n) = 2 d_E(n)$, and, with every sum running over $1 \le i \le n$,
$n\,p(n) = \sum_i \sigma(i)\,p(n-i)$, $n\,p_o(n) = \sum_i d_B(i)\,p_o(n-i)$,
$n\,p_e(n) = \sum_i d_C(i)\,p_e(n-i)$, $n\,\bar p(n) = \sum_i 2 d_D(i)\,\bar p(n-i)$,
$n\,r(n) = \sum_i (-1)^{i+1} 2 d_D(i)\,r(n-i)$, $n\,t(n) = \sum_i d_F(i)\,t(n-i)$ and
$n\,p_d(n) = \sum_i d_G(i)\,p_d(n-i)$.

In the language of the source, these recurrences say that $\sigma$, $d_B$, $d_C$, $2 d_D$,
$i \mapsto (-1)^{i+1} 2 d_D(i)$, $d_F$ and $d_G$ are the series-divisors of the generating
functions of $p$, $p_o$, $p_e$, $\bar p$, $\varphi(q) = \sum_{k \in \mathbb{Z}} q^{k^2}$,
$\psi(q) = \sum_{k \ge 0} q^{k(k+1)/2}$ and $p_d$ respectively.

Source: Hartosh Singh Bal and Gaurav Bhatnagar, *Glaisher's Divisors and Infinite
Products*, Journal of Integer Sequences 27 (2024), Article 24.1.6, Theorem 9
(`jis-2024-24.1.6-thm-9`). -/
public theorem glaisher_divisors_series_divisor_recurrences (n : ℕ) :
    (n : ℤ) * pp n = ∑ i ∈ Finset.Icc 1 n, (σ₁ i) * pp (n - i) ∧
    (n : ℤ) * po n = ∑ i ∈ Finset.Icc 1 n, (dB i) * po (n - i) ∧
    (dC n) = 2 * dE n ∧
    (n : ℤ) * pe n = ∑ i ∈ Finset.Icc 1 n, (dC i) * pe (n - i) ∧
    (n : ℤ) * pbar n = ∑ i ∈ Finset.Icc 1 n, 2 * (dD i) * pbar (n - i) ∧
    (n : ℤ) * ((Set.ncard {k : ℤ | k ^ 2 = (n : ℤ)} : ℕ) : ℤ) =
      ∑ i ∈ Finset.Icc 1 n, (-1) ^ (i + 1) * 2 * (dD i) *
        ((Set.ncard {k : ℤ | k ^ 2 = ((n - i : ℕ) : ℤ)} : ℕ) : ℤ) ∧
    (n : ℤ) * ((Set.ncard {k : ℕ | k * (k + 1) / 2 = n} : ℕ) : ℤ) =
      ∑ i ∈ Finset.Icc 1 n, (dF i) * ((Set.ncard {k : ℕ | k * (k + 1) / 2 = n - i} : ℕ) : ℤ) ∧
    (n : ℤ) * pd n = ∑ i ∈ Finset.Icc 1 n, (dG i) * pd (n - i)
    := by
  let P : ℤ⟦X⟧ := PowerSeries.mk fun k ↦ pp k
  let E := pentagonalSeries ℤ
  let O := Nat.Partition.genFun (fun _ _ ↦ (2 : ℤ))
  have hP (k : ℕ) : (k : ℤ) * coeff k P =
      ∑ i ∈ Icc 1 k, (σ₁ i) * coeff (k - i) P := by
    simpa [P, Nat.Partition.restricted, ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
      using restricted_recurrence (fun _ ↦ True) k
  have hInv : P * E = 1 := by
    have hp : HasProd
        (fun j : ℕ ↦ ∑' k : ℕ, (X : ℤ⟦X⟧) ^ ((j + 1) * k)) P := by
      simpa [P, Nat.Partition.restricted] using
        Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ (fun _ ↦ True)
    have hfactor (j : ℕ) :
        (∑' k : ℕ, (X : ℤ⟦X⟧) ^ ((j + 1) * k)) * (1 - X ^ (j + 1)) = 1 := by
      simpa only [pow_mul] using
        WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
          (f := (X : ℤ⟦X⟧) ^ (j + 1)) (by simp)
    have h := hp.mul (WithPiTopology.hasProd_one_sub_X_pow ℤ)
    simpa only [hfactor, tprod_one] using h.tprod_eq.symm
  have hO (k : ℕ) : (k : ℤ) * coeff k O =
      ∑ i ∈ Icc 1 k, 2 * (dD i) * coeff (k - i) O := by
    have hE := (series_divisor_calculus P (fun i ↦ σ₁ i) hP).1 E hInv
    have hE2 := (series_divisor_calculus E (fun i ↦ -(σ₁ i)) hE).2.2.1 2 two_ne_zero
    have hPP := (series_divisor_calculus P (fun i ↦ σ₁ i) hP).2.2.2 2
    have hquot : expand 2 two_ne_zero E * P ^ 2 = O := by
      have hh := congrArg (fun F : ℤ⟦X⟧ ↦ F * P ^ 2)
        overpartition_genFun_mul_pentagonalSeries_sq
      have hhInv : E ^ 2 * P ^ 2 = 1 := by rw [← mul_pow, mul_comm E P, hInv, one_pow]
      change O * E ^ 2 * P ^ 2 = expand 2 two_ne_zero E * P ^ 2 at hh
      rw [mul_assoc, hhInv, mul_one] at hh
      exact hh.symm
    have h := series_divisor_add_of_mul _ _
      (fun i ↦ if 2 ∣ i then (2 : ℤ) * -(σ₁ (i / 2)) else 0)
      (fun i ↦ (2 : ℤ) * (σ₁ i)) hE2 hPP k
    rw [hquot] at h
    rw [h]
    refine sum_congr rfl fun i _ ↦ ?_
    have hd := (overpartition_glaisher_dD_formulas i).1.1
    congr 1
    by_cases hi : 2 ∣ i <;> simp only [hi, ite_true, ite_false] at hd ⊢ <;> linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Nat.Partition.restricted, ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
      using restricted_recurrence (fun _ ↦ True) n
  · simpa [Nat.Partition.odds, Nat.not_even_iff_odd] using
      restricted_recurrence (fun d ↦ ¬ Even d) n
  · exact even_divisors_eq_twice_even_cofactors n
  · exact restricted_recurrence Even n
  · simpa only [O, ← overpartition_card_eq_coeff_genFun] using hO n
  · have hR := (series_divisor_calculus O (fun i ↦ 2 * (dD i)) hO).2.1
    have hInvR : rescale (-1 : ℤ) O * squareThetaSeries = 1 := by
      simpa only [O, mul_comm] using
        overpartitionOdd_square_recurrence.theta_mul_rescale_genFun
    have h := (series_divisor_calculus (rescale (-1 : ℤ) O)
      (fun i ↦ (-1 : ℤ) ^ i * (2 * (dD i))) hR).1 squareThetaSeries hInvR n
    simpa only [coeff_squareThetaSeries_eq_ncard, pow_succ, mul_neg_one, neg_mul, neg_neg,
      mul_assoc] using h
  · let f (k : ℕ) := k * (k + 1) / 2
    let T : ℤ⟦X⟧ := PowerSeries.mk fun i ↦ (Set.ncard {k : ℕ | f k = i} : ℤ)
    let S : ℤ⟦X⟧ := PowerSeries.mk fun i ↦ (-1 : ℤ) ^ i * (Set.ncard {k : ℕ | f k = i} : ℤ)
    let M : ℤ⟦X⟧ := PowerSeries.mk fun i ↦ (sumDistinctPartsModEq 1 0 i : ℤ)
    let W : ℤ⟦X⟧ := PowerSeries.mk fun i ↦ (i : ℤ)
    let Q : ℤ⟦X⟧ := PowerSeries.mk fun i ↦ pd i
    have hf (k : ℕ) : k ≤ f k := by
      have h := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [f]
      · dsimp [f]
        nlinarith
    have hM : M = W * P := by
      ext k
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [M, W, P, coeff_mk]
      rw [sumDistinctPartsModEq_eq_sum_partition 1 0 k (by decide), Nat.cast_sum]
      have hs : (range (k + 1)).filter (fun j ↦ j ≤ k) = range (k + 1) := by
        ext j
        simp only [mem_filter, mem_range]
        omega
      simp only [one_mul, add_zero, Nat.cast_mul, Nat.succ_eq_add_one]
      rw [hs]
    have hSM : S * M = W * expand 2 two_ne_zero Q := by
      ext k
      rw [show coeff k (S * M) = ∑ j ∈ (range (k + 1)).filter (fun j ↦ f j ≤ k),
        (-1 : ℤ) ^ f j * coeff (k - f j) M from coeff_count_mul f hf (fun i ↦ (-1) ^ i) M k]
      simp only [M, coeff_mk, f]
      rw [sumDistinctPartsModEq_triangular_eq_distinct_half 1 0 k (by decide),
        coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hs : (range (k + 1)).filter (fun j ↦ j ≤ k) = range (k + 1) := by
        ext j
        simp only [mem_filter, mem_range]
        omega
      simp only [one_mul, add_zero, W, Q, coeff_mk, coeff_expand,
        even_iff_two_dvd, Nat.succ_eq_add_one]
      rw [hs]
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases hj : 2 ∣ k - j
      · simp only [hj, ite_true]
        exact congrArg (fun m : ℕ ↦ (j : ℤ) * (Nat.Partition.distincts m).card) (by simp)
      · simp [hj]
    have hW : W ≠ 0 := by
      intro h
      have hh := congrArg (coeff 1) h
      simp [W] at hh
    have hSP : S * P = expand 2 two_ne_zero Q := by
      apply mul_left_cancel₀ hW
      calc
        W * (S * P) = S * M := by rw [hM]; ac_rfl
        _ = W * expand 2 two_ne_zero Q := hSM
    have hQ (k : ℕ) : (k : ℤ) * coeff k Q =
        ∑ i ∈ Icc 1 k, (dB i) * coeff (k - i) Q := by
      have h := restricted_recurrence (fun d ↦ ¬ Even d) k
      have ho : (k : ℤ) * po k = ∑ i ∈ Icc 1 k, (dB i) * po (k - i) := by
        simpa only [Nat.Partition.odds, Nat.not_even_iff_odd] using h
      simpa only [Q, coeff_mk, Nat.Partition.card_odds_eq_card_distincts] using ho
    have hSE : S = expand 2 two_ne_zero Q * E := by
      calc
        S = S * (P * E) := by rw [hInv, mul_one]
        _ = expand 2 two_ne_zero Q * E := by rw [← mul_assoc, hSP]
    let s (i : ℕ) : ℤ := (if 2 ∣ i then 2 * dB (i / 2) else 0) - σ₁ i
    have hS (k : ℕ) : (k : ℤ) * coeff k S =
        ∑ i ∈ Icc 1 k, s i * coeff (k - i) S := by
      have hE := (series_divisor_calculus P (fun i ↦ σ₁ i) hP).1 E hInv
      have hQ2 := (series_divisor_calculus Q (fun i ↦ dB i) hQ).2.2.1 2 two_ne_zero
      have h := series_divisor_add_of_mul _ _
        (fun i ↦ if 2 ∣ i then (2 : ℤ) * dB (i / 2) else 0)
        (fun i ↦ -(σ₁ i)) hQ2 hE k
      simpa only [← hSE, s, sub_eq_add_neg] using h
    have hST : rescale (-1 : ℤ) S = T := by
      ext k
      simp [S, T, ← mul_assoc, ← mul_pow]
    have h := (series_divisor_calculus S s hS).2.1 n
    rw [hST] at h
    simpa only [T, coeff_mk, f, s, triangular_divisor_sequence, mul_assoc] using h
  · have h := restricted_recurrence (fun d ↦ ¬ Even d) n
    have ho : (n : ℤ) * po n = ∑ i ∈ Icc 1 n, (dB i) * po (n - i) := by
      simpa only [Nat.Partition.odds, Nat.not_even_iff_odd] using h
    simpa only [Nat.Partition.card_odds_eq_card_distincts,
      alternating_cofactor_eq_odd_divisors] using ho

end

end MetaMathlibExt
