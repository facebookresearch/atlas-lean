/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuples
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Asymptotic count of tuples with exactly `r` coprime pairs

This file proves `MetaMathlibExt.exactly_coprime_pairs_count_asymp`: for `k ≥ 2` and `r ≥ 0`
there is a constant `C` such that for every `N ≥ 2` the number `T_r(N)` of tuples
`n ∈ {1, …, N}^k` with exactly `r` coprime pairs satisfies
`|T_r(N) - C_{k,r} N^k| ≤ C N^(k-1) (log N)^(k-1)`, where `C_{k,r}` is the alternating
combination of the coprimality densities `A_E` of the graphs with `j ≥ r` edges.

The proof first shows, for each graph with edge set `E` of pairs `a < b`, that the number of
tuples in `{1, …, N}^k` coprime along every edge of `E` is `A_E N^k + O(N^(k-1) (log N)^(k-1))`.
This is Theorem 1 of the source with the exponent `k - 1` in place of the maximum degree of the
graph, which is at most `k - 1`.

* For `n ∈ {1, …, N}^k`, the coprimality indicator is the product over the primes `p ≤ N` of
  `∑_{F ⊆ E} (-1)^|F| [p ∣ n_j for every vertex j covered by F]`. Expanding the product over
  assignments of edge sets to primes and summing over the box gives an alternating sum of
  products of `⌊N / d_j⌋`, where `d_j` is the product of the primes whose edge set covers `j`.
* Replacing each `⌊N / d_j⌋` by `N / d_j` gives `N^k` times the partial Euler product
  `∏_{p ≤ N} ∑_{F ⊆ E} (-1)^|F| p^(-v(F))`, with `v(F)` the number of covered vertices. The
  rounding error is bounded with Rankin's trick, for the exponent `σ = 1 / (1 + log N)`, by
  `k N^(k-1+σ) (1 + 1/σ)^(k-1) 2^(2^|E|)`: the local factors are at most
  `(1 + p^(-1-σ))^(k-1) (1 + p^(-2))^(2^|E|)`, and `∏_{p ≤ N} (1 + p^(-1-σ))` is at most
  `∑_{n ≥ 1} n^(-1-σ) ≤ 1 + 1/σ`.
* Each local factor of `A_E` is `1 + O(p^(-2))`, so the Euler product converges and differs from
  its partial product over `p ≤ N` by `O(1 / N)`.

The theorem then follows from the inclusion–exclusion identity
`exactly_coprime_pairs_inclusion_exclusion`.

## References

* László Tóth, *On the Asymptotic Density of k-tuples of Positive Integers with Pairwise
  Non-Coprime Components*, Journal of Integer Sequences 27 (2024), Article 24.8.5, Theorem 1,
  Lemma 5 and Theorem 11.
-/

open Finset

namespace MetaMathlibExt

@[expose] public section

namespace ExactlyCoprimePairsCountAsymp

/-- Vertices covered by a set of edges. -/
private def vtx {k : ℕ} (F : Finset (Fin k × Fin k)) : Finset (Fin k) :=
  univ.filter fun i : Fin k => ∃ e ∈ F, e.1 = i ∨ e.2 = i

/-- The primes up to `N`. -/
private def primesLE (N : ℕ) : Finset Nat.Primes := (range (N + 1)).subtype Nat.Prime

/-- The modulus imposed on the `j`-th coordinate by an assignment of edge sets to primes. -/
private def modulus {k : ℕ} {S : Finset Nat.Primes} (F : S → Finset (Fin k × Fin k))
    (j : Fin k) : ℕ :=
  ∏ p : S, if j ∈ vtx (F p) then ((p : Nat.Primes) : ℕ) else 1

private lemma mem_primesLE {N : ℕ} {p : Nat.Primes} : p ∈ primesLE N ↔ (p : ℕ) ≤ N := by
  exact Finset.mem_subtype.trans (by rw [mem_range]; omega)

private lemma mem_vtx {k : ℕ} {F : Finset (Fin k × Fin k)} {i : Fin k} :
    i ∈ vtx F ↔ ∃ e ∈ F, e.1 = i ∨ e.2 = i := by
  simp [vtx]

private lemma vtx_empty {k : ℕ} : vtx (∅ : Finset (Fin k × Fin k)) = ∅ := by
  ext j
  simp [mem_vtx]

/-- Each local factor of the indicator. -/
private lemma local_indicator {k : ℕ} (E : Finset (Fin k × Fin k)) (n : Fin k → ℕ) (q : ℕ) :
    (∑ F ∈ E.powerset, (-1 : ℝ) ^ F.card * ∏ j ∈ vtx F, if q ∣ n j then (1 : ℝ) else 0) =
      if ∀ e ∈ E, ¬ (q ∣ n e.1 ∧ q ∣ n e.2) then 1 else 0 := by
  have h1 : ∀ F ∈ E.powerset, (∏ j ∈ vtx F, if q ∣ n j then (1 : ℝ) else 0) =
      ∏ e ∈ F, (if q ∣ n e.1 ∧ q ∣ n e.2 then (1 : ℝ) else 0) := by
    intro F _
    rw [prod_boole, prod_boole]
    congr 1
    apply propext
    simp only [mem_vtx]
    constructor
    · intro h e he
      exact ⟨h _ ⟨e, he, Or.inl rfl⟩, h _ ⟨e, he, Or.inr rfl⟩⟩
    · rintro h j ⟨e, he, rfl | rfl⟩
      · exact (h e he).1
      · exact (h e he).2
  rw [sum_congr rfl (fun F hF => by rw [h1 F hF])]
  have h2 := Finset.prod_add (fun e => -(if q ∣ n e.1 ∧ q ∣ n e.2 then (1 : ℝ) else 0))
    (fun _ => (1 : ℝ)) E
  simp only [prod_const_one, mul_one, prod_neg] at h2
  rw [← h2]
  have h3 : ∀ e ∈ E, (-(if q ∣ n e.1 ∧ q ∣ n e.2 then (1 : ℝ) else 0) + 1) =
      if ¬ (q ∣ n e.1 ∧ q ∣ n e.2) then 1 else 0 := by
    intro e _
    split_ifs <;> simp_all
  rw [prod_congr rfl h3, prod_boole]
  congr 1

/-- The coprimality indicator as a product over the primes up to `N`. -/
private lemma indicator_eq_prod {k N : ℕ} (E : Finset (Fin k × Fin k)) (n : Fin k → ℕ)
    (hn : ∀ j, n j ∈ Icc 1 N) :
    (coprimalityIndicator E n : ℝ) =
      ∏ p : primesLE N, if ∀ e ∈ E, ¬ (((p : Nat.Primes) : ℕ) ∣ n e.1 ∧
        ((p : Nat.Primes) : ℕ) ∣ n e.2) then (1 : ℝ) else 0 := by
  rw [prod_boole, coprimalityIndicator]
  push_cast
  congr 1
  apply propext
  constructor
  · intro h p _ e he hdvd
    have hp := (p : Nat.Primes).2
    have hg := Nat.dvd_gcd hdvd.1 hdvd.2
    rw [Nat.Coprime.gcd_eq_one (h e he)] at hg
    exact hp.one_lt.ne' (Nat.dvd_one.mp hg)
  · intro h e he
    apply Nat.coprime_of_dvd
    intro q hq hq1 hq2
    have hle : q ≤ N := (Nat.le_of_dvd (mem_Icc.mp (hn e.1)).1 hq1).trans (mem_Icc.mp (hn e.1)).2
    exact h ⟨⟨q, hq⟩, mem_primesLE.mpr hle⟩ (mem_univ _) e he ⟨hq1, hq2⟩

/-- Expansion of the coprimality indicator over assignments of edge sets to primes. -/
private lemma indicator_eq_sum {k N : ℕ} (E : Finset (Fin k × Fin k)) (n : Fin k → ℕ)
    (hn : ∀ j, n j ∈ Icc 1 N) :
    (coprimalityIndicator E n : ℝ) =
      ∑ F ∈ Fintype.piFinset (fun _ : primesLE N => E.powerset),
        ∏ p : primesLE N, ((-1 : ℝ) ^ (F p).card *
          ∏ j ∈ vtx (F p), if ((p : Nat.Primes) : ℕ) ∣ n j then (1 : ℝ) else 0) := by
  rw [← Finset.prod_univ_sum (fun _ : primesLE N => E.powerset)
    (fun p F => (-1 : ℝ) ^ F.card *
      ∏ j ∈ vtx F, if ((p : Nat.Primes) : ℕ) ∣ n j then (1 : ℝ) else 0),
    indicator_eq_prod E n hn]
  exact prod_congr rfl (fun p _ => (local_indicator E n _).symm)

/-- The indicator of divisibility by the modulus, as a product over primes. -/
private lemma prod_ite_dvd_eq {k : ℕ} {S : Finset Nat.Primes} (F : S → Finset (Fin k × Fin k))
    (j : Fin k) (m : ℕ) :
    (∏ p : S, if j ∈ vtx (F p) then
        (if ((p : Nat.Primes) : ℕ) ∣ m then (1 : ℝ) else 0) else 1) =
      if modulus F j ∣ m then 1 else 0 := by
  have h0 : (∏ p : S, if j ∈ vtx (F p) then
        (if ((p : Nat.Primes) : ℕ) ∣ m then (1 : ℝ) else 0) else 1) =
      ∏ p : S, if (j ∈ vtx (F p) → ((p : Nat.Primes) : ℕ) ∣ m) then (1 : ℝ) else 0 := by
    apply prod_congr rfl
    intro p _
    by_cases hj : j ∈ vtx (F p) <;> by_cases hd : ((p : Nat.Primes) : ℕ) ∣ m <;> simp [hj, hd]
  rw [h0, prod_boole]
  congr 1
  apply propext
  constructor
  · intro h
    have hz : ((modulus F j : ℕ) : ℤ) ∣ (m : ℤ) := by
      unfold modulus
      rw [Nat.cast_prod]
      apply Finset.prod_dvd_of_coprime
      · intro a _ b _ hab
        apply Nat.isCoprime_iff_coprime.mpr
        have hne : ((a : Nat.Primes) : ℕ) ≠ ((b : Nat.Primes) : ℕ) := fun h =>
          hab (Subtype.ext (Subtype.ext h))
        split_ifs
        · exact (Nat.coprime_primes (a : Nat.Primes).2 (b : Nat.Primes).2).mpr hne
        · exact Nat.coprime_one_right _
        · exact Nat.coprime_one_left _
        · exact Nat.coprime_one_left _
      · intro p _
        split_ifs with hj
        · exact Int.natCast_dvd_natCast.mpr (h p (mem_univ _) hj)
        · exact one_dvd _
    exact Int.natCast_dvd_natCast.mp hz
  · intro h p _ hj
    refine dvd_trans ?_ h
    have := Finset.dvd_prod_of_mem
      (fun p : S => if j ∈ vtx (F p) then ((p : Nat.Primes) : ℕ) else 1) (mem_univ p)
    rw [ite_eq_left hj] at this
    exact this

/-- Summing an assignment term over the box `{1, …, N}^k`. -/
private lemma sum_assignment_term {k N : ℕ} (F : primesLE N → Finset (Fin k × Fin k)) :
    ∑ n ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N),
        ∏ p : primesLE N, ((-1 : ℝ) ^ (F p).card *
          ∏ j ∈ vtx (F p), if ((p : Nat.Primes) : ℕ) ∣ n j then (1 : ℝ) else 0) =
      (∏ p : primesLE N, (-1 : ℝ) ^ (F p).card) * ∏ j, ((N / modulus F j : ℕ) : ℝ) := by
  simp_rw [prod_mul_distrib]
  rw [← mul_sum]
  congr 1
  have h1 : ∀ n : Fin k → ℕ, (∏ p : primesLE N, ∏ j ∈ vtx (F p),
      if ((p : Nat.Primes) : ℕ) ∣ n j then (1 : ℝ) else 0) =
        ∏ j, if modulus F j ∣ n j then (1 : ℝ) else 0 := by
    intro n
    calc _ = ∏ p : primesLE N, ∏ j, if j ∈ vtx (F p) then
          (if ((p : Nat.Primes) : ℕ) ∣ n j then (1 : ℝ) else 0) else 1 := by
          apply prod_congr rfl
          intro p _
          rw [prod_ite_mem univ (vtx (F p)), univ_inter]
      _ = ∏ j, ∏ p : primesLE N, if j ∈ vtx (F p) then
          (if ((p : Nat.Primes) : ℕ) ∣ n j then (1 : ℝ) else 0) else 1 := prod_comm
      _ = _ := prod_congr rfl (fun j _ => prod_ite_dvd_eq F j (n j))
  simp_rw [h1]
  rw [← Finset.prod_univ_sum (fun _ : Fin k => Icc 1 N)
    (fun j m => if modulus F j ∣ m then (1 : ℝ) else 0)]
  apply prod_congr rfl
  intro j _
  rw [sum_boole]
  congr 1
  rw [← Nat.Ioc_filter_dvd_card_eq_div, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]

/-- The partial Euler product times `N ^ k`, expanded over assignments. -/
private lemma prod_localFactor_mul {k N : ℕ} (E : Finset (Fin k × Fin k)) :
    (∏ p ∈ primesLE N, ∑ F ∈ E.powerset,
        (-1 : ℝ) ^ F.card / ((p : ℕ) : ℝ) ^ (vtx F).card) * (N : ℝ) ^ k =
      ∑ F ∈ Fintype.piFinset (fun _ : primesLE N => E.powerset),
        (∏ p : primesLE N, (-1 : ℝ) ^ (F p).card) * ∏ j, ((N : ℝ) / modulus F j) := by
  rw [← prod_coe_sort (primesLE N), Finset.prod_univ_sum, sum_mul]
  apply sum_congr rfl
  intro F _
  have hD : ∏ j, (modulus F j : ℝ) =
      ∏ p : primesLE N, ((p : Nat.Primes) : ℝ) ^ (vtx (F p)).card := by
    unfold modulus
    push_cast
    rw [prod_comm]
    apply prod_congr rfl
    intro p _
    rw [prod_ite_mem univ (vtx (F p)), univ_inter, prod_const]
  rw [prod_div_distrib, prod_div_distrib, prod_const, card_univ, Fintype.card_fin, hD]
  ring

/-- Telescoping bound for the difference of two products of nonnegative reals. -/
private lemma prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x y : ι → ℝ)
    (hy : ∀ i ∈ s, 0 ≤ y i) (hyx : ∀ i ∈ s, y i ≤ x i) :
    ∏ i ∈ s, y i ≤ ∏ i ∈ s, x i ∧
      ∏ i ∈ s, x i - ∏ i ∈ s, y i ≤ ∑ i ∈ s, (x i - y i) * ∏ j ∈ s.erase i, x j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hy' : ∀ i ∈ s, 0 ≤ y i := fun i hi => hy i (mem_insert_of_mem hi)
    have hyx' : ∀ i ∈ s, y i ≤ x i := fun i hi => hyx i (mem_insert_of_mem hi)
    obtain ⟨h1, h2⟩ := ih hy' hyx'
    have hya := hy a (mem_insert_self a s)
    have hxa := hyx a (mem_insert_self a s)
    have hPy : 0 ≤ ∏ i ∈ s, y i := prod_nonneg hy'
    rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha]
    have hsum : ∑ i ∈ s, (x i - y i) * ∏ j ∈ (insert a s).erase i, x j =
        x a * ∑ i ∈ s, (x i - y i) * ∏ j ∈ s.erase i, x j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [erase_insert_of_ne (by rintro rfl; exact ha hi),
        prod_insert (fun h => ha (mem_of_mem_erase h))]
      ring
    rw [hsum]
    refine ⟨mul_le_mul hxa h1 hPy (hya.trans hxa), ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right hxa (sub_nonneg.mpr h1),
      mul_le_mul_of_nonneg_left h2 (hya.trans hxa)]

/-- The rounding error of `N / D`, bounded by a power of `N / D`. -/
private lemma floor_err {N D : ℕ} (hN : 1 ≤ N) (hD : 1 ≤ D) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) :
    0 ≤ ((N / D : ℕ) : ℝ) ∧ ((N / D : ℕ) : ℝ) ≤ (N : ℝ) / D ∧
      (N : ℝ) / D - ((N / D : ℕ) : ℝ) ≤ ((N : ℝ) / D) ^ σ := by
  have hx0 : 0 < (N : ℝ) / D := div_pos (by exact_mod_cast hN) (by exact_mod_cast hD)
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  refine ⟨Nat.cast_nonneg _, Nat.floor_le hx0.le, ?_⟩
  have hlt := Nat.lt_floor_add_one ((N : ℝ) / D)
  rcases le_or_gt 1 ((N : ℝ) / D) with h1 | h1
  · have := Real.one_le_rpow h1 hσ0
    linarith
  · have := Real.rpow_le_rpow_of_exponent_ge hx0 h1.le hσ1
    rw [Real.rpow_one] at this
    have h0 : (0 : ℝ) ≤ ⌊(N : ℝ) / D⌋₊ := Nat.cast_nonneg _
    linarith

/-- Rewriting the error weight of an assignment as a product over primes. -/
private lemma weight_eq {k N : ℕ} (hN : 1 ≤ N) (F : primesLE N → Finset (Fin k × Fin k))
    (i : Fin k) (σ : ℝ) :
    ((N : ℝ) / modulus F i) ^ σ * ∏ j ∈ univ.erase i, ((N : ℝ) / modulus F j) =
      (N : ℝ) ^ (σ + ((k - 1 : ℕ) : ℝ)) * ∏ p : primesLE N, ∏ j ∈ vtx (F p),
        (((p : Nat.Primes) : ℕ) : ℝ) ^ (-(if j = i then σ else 1)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hmod : ∀ j, (0 : ℝ) ≤ modulus F j := fun j => Nat.cast_nonneg _
  set r : Fin k → ℝ := fun j => if j = i then σ else 1 with hr
  have h1 : ((N : ℝ) / modulus F i) ^ σ * ∏ j ∈ univ.erase i, ((N : ℝ) / modulus F j) =
      ∏ j, ((N : ℝ) / modulus F j) ^ r j := by
    rw [← mul_prod_erase univ (fun j => ((N : ℝ) / modulus F j) ^ r j) (mem_univ i)]
    simp only [hr, ↓reduceIte]
    congr 1
    apply prod_congr rfl
    intro j hj
    rw [ite_eq_right (ne_of_mem_erase hj), Real.rpow_one]
  have h2 : ∀ j, ((N : ℝ) / modulus F j) ^ r j =
      (N : ℝ) ^ r j * ∏ p : primesLE N, if j ∈ vtx (F p) then
        (((p : Nat.Primes) : ℕ) : ℝ) ^ (-r j) else 1 := by
    intro j
    rw [Real.div_rpow hN0.le (hmod j), div_eq_mul_inv, ← Real.rpow_neg (hmod j)]
    congr 1
    unfold modulus
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by split_ifs <;> positivity)]
    apply prod_congr rfl
    intro p _
    split_ifs
    · rfl
    · exact Real.one_rpow _
  have hsum : ∑ j, r j = σ + ((k - 1 : ℕ) : ℝ) := by
    rw [← add_sum_erase univ r (mem_univ i)]
    simp only [hr, ↓reduceIte]
    congr 1
    rw [sum_congr rfl (fun j hj => ite_eq_right (ne_of_mem_erase hj)), sum_const,
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [h1, prod_congr rfl (fun j _ => h2 j), prod_mul_distrib, ← Real.rpow_sum_of_pos hN0,
    hsum, prod_comm]
  congr 1
  apply prod_congr rfl
  intro p _
  rw [prod_ite_mem univ (vtx (F p)), univ_inter]

/-- A vertex lies on at most `k - 1` edges. -/
private lemma card_edges_at_le {k : ℕ} (E : Finset (Fin k × Fin k)) (hE : ∀ e ∈ E, e.1 < e.2)
    (i : Fin k) : (E.filter fun e => e.1 = i ∨ e.2 = i).card ≤ k - 1 := by
  calc _ ≤ (univ.erase i).card := by
        apply card_le_card_of_injOn (fun e => if e.1 = i then e.2 else e.1)
        · intro e he
          obtain ⟨heE, _⟩ := mem_filter.mp (mem_coe.mp he)
          have h := hE e heE
          rw [mem_coe, mem_erase]
          refine ⟨?_, mem_univ _⟩
          simp only
          split_ifs with h1
          · exact fun h2 => by rw [h1, h2] at h; exact lt_irrefl _ h
          · exact h1
        · intro e he e' he' heq
          obtain ⟨heE, hi⟩ := mem_filter.mp (mem_coe.mp he)
          obtain ⟨heE', hi'⟩ := mem_filter.mp (mem_coe.mp he')
          have h := hE e heE
          have h' := hE e' heE'
          rw [Fin.lt_def] at h h'
          rw [Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
          simp only [Fin.ext_iff] at hi hi'
          simp only at heq
          split_ifs at heq with h1 h2 h2 <;> simp only [Fin.ext_iff] at heq h1 h2 <;> omega
    _ = k - 1 := by rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]

/-- A nonempty edge set that is not a single edge at `i` covers two vertices other than `i`. -/
private lemma two_vertices {k : ℕ} (E : Finset (Fin k × Fin k)) (hE : ∀ e ∈ E, e.1 < e.2)
    (i : Fin k) (F : Finset (Fin k × Fin k)) (hF : F ⊆ E) (hne : F ≠ ∅)
    (hsing : F ∉ (E.filter fun e => e.1 = i ∨ e.2 = i).image fun e => {e}) :
    ∃ j₁ j₂, j₁ ≠ j₂ ∧ j₁ ≠ i ∧ j₂ ≠ i ∧ j₁ ∈ vtx F ∧ j₂ ∈ vtx F := by
  obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hne
  have hlt := hE e (hF he)
  by_cases hi : e.1 = i ∨ e.2 = i
  · have hF' : F ≠ {e} := by
      rintro rfl
      exact hsing (mem_image.mpr ⟨e, mem_filter.mpr ⟨hF he, hi⟩, rfl⟩)
    obtain ⟨e', he', hee'⟩ : ∃ e' ∈ F, e' ≠ e := by
      by_contra h
      push Not at h
      exact hF' (eq_singleton_iff_unique_mem.mpr ⟨he, h⟩)
    have hlt' := hE e' (hF he')
    by_cases hi' : e'.1 = i ∨ e'.2 = i
    · refine ⟨if e.1 = i then e.2 else e.1, if e'.1 = i then e'.2 else e'.1, ?_, ?_, ?_,
        mem_vtx.mpr ⟨e, he, ?_⟩, mem_vtx.mpr ⟨e', he', ?_⟩⟩
      · obtain ⟨a, b⟩ := e
        obtain ⟨a', b'⟩ := e'
        simp only [Fin.lt_def] at hlt hlt'
        simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff] at hee' hi hi' ⊢
        split_ifs <;> simp_all <;> omega
      · obtain ⟨a, b⟩ := e
        simp only [Fin.lt_def] at hlt
        simp only [Fin.ext_iff] at hi ⊢
        split_ifs <;> simp_all <;> omega
      · obtain ⟨a', b'⟩ := e'
        simp only [Fin.lt_def] at hlt'
        simp only [Fin.ext_iff] at hi' ⊢
        split_ifs <;> simp_all <;> omega
      · split_ifs <;> simp
      · split_ifs <;> simp
    · push Not at hi'
      exact ⟨e'.1, e'.2, hlt'.ne, hi'.1, hi'.2, mem_vtx.mpr ⟨e', he', Or.inl rfl⟩,
        mem_vtx.mpr ⟨e', he', Or.inr rfl⟩⟩
  · push Not at hi
    exact ⟨e.1, e.2, hlt.ne, hi.1, hi.2, mem_vtx.mpr ⟨e, he, Or.inl rfl⟩,
      mem_vtx.mpr ⟨e, he, Or.inr rfl⟩⟩

/-- The local factor of the error term. -/
private lemma local_bound {k : ℕ} (E : Finset (Fin k × Fin k)) (hE : ∀ e ∈ E, e.1 < e.2)
    {d : ℕ}
    (hd : ∀ j : Fin k, (E.filter fun e => e.1 = j ∨ e.2 = j).card ≤ d)
    (i : Fin k) {σ : ℝ} (hσ0 : 0 ≤ σ) {p : ℝ} (hp : 1 ≤ p) :
    ∑ F ∈ E.powerset, ∏ j ∈ vtx F, p ^ (-(if j = i then σ else 1)) ≤
      (1 + p ^ (-(1 + σ))) ^ d * (1 + p ^ (-2 : ℝ)) ^ (2 ^ E.card) := by
  have hp0 : 0 < p := by linarith
  set t : Fin k → ℝ := fun j => p ^ (-(if j = i then σ else 1)) with ht
  have ht0 : ∀ j, 0 ≤ t j := fun j => by positivity
  have ht1 : ∀ j, t j ≤ 1 := fun j =>
    Real.rpow_le_one_of_one_le_of_nonpos hp (by split_ifs <;> linarith)
  have hsub : ∀ F U, U ⊆ vtx F → ∏ j ∈ vtx F, t j ≤ ∏ j ∈ U, t j := by
    intro F U hU
    rw [← prod_sdiff hU]
    exact mul_le_of_le_one_left (prod_nonneg fun j _ => ht0 j)
      (prod_le_one₀ (fun j _ => ht0 j) (fun j _ => ht1 j))
  set Sing := (E.filter fun e => e.1 = i ∨ e.2 = i).image fun e => ({e} : Finset _) with hSing
  have hpt : ∀ F ∈ E.powerset, ∏ j ∈ vtx F, t j ≤ (if F = ∅ then 1 else 0) +
      (if F ∈ Sing then p ^ (-(1 + σ)) else 0) + p ^ (-2 : ℝ) := by
    intro F hF
    have hA : (0 : ℝ) ≤ if F = ∅ then 1 else 0 := by split_ifs <;> norm_num
    have hB : (0 : ℝ) ≤ if F ∈ Sing then p ^ (-(1 + σ)) else 0 := by
      split_ifs
      · positivity
      · rfl
    have hC : (0 : ℝ) ≤ p ^ (-2 : ℝ) := by positivity
    by_cases h0 : F = ∅
    · subst h0
      rw [vtx_empty, prod_empty, ite_eq_left rfl]
      linarith
    by_cases hs : F ∈ Sing
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hs
      have hlt := hE e (mem_filter.mp he).1
      have hi := (mem_filter.mp he).2
      have h2 := hsub {e} {e.1, e.2} (by
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact mem_vtx.mpr ⟨e, mem_singleton_self e, Or.inl rfl⟩
        · rw [mem_singleton.mp hj]
          exact mem_vtx.mpr ⟨e, mem_singleton_self e, Or.inr rfl⟩)
      rw [prod_pair hlt.ne] at h2
      have h3 : t e.1 * t e.2 = p ^ (-(1 + σ)) := by
        simp only [ht]
        rw [← Real.rpow_add hp0]
        congr 1
        rcases hi with h | h
        · rw [ite_eq_left h, ite_eq_right (fun h' => hlt.ne (h.trans h'.symm))]
          ring
        · rw [ite_eq_left h, ite_eq_right (fun h' => hlt.ne (h'.trans h.symm))]
          ring
      rw [ite_eq_left hs]
      linarith
    · obtain ⟨j₁, j₂, h12, h1, h2, hj1, hj2⟩ :=
        two_vertices E hE i F (mem_powerset.mp hF) h0 hs
      have h3 := hsub F {j₁, j₂} (by
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact hj1
        · rw [mem_singleton.mp hj]
          exact hj2)
      rw [prod_pair h12] at h3
      have h4 : t j₁ * t j₂ = p ^ (-2 : ℝ) := by
        simp only [ht]
        rw [← Real.rpow_add hp0, ite_eq_right h1, ite_eq_right h2]
        norm_num
      linarith
  calc _ ≤ ∑ F ∈ E.powerset, ((if F = ∅ then 1 else 0) +
        (if F ∈ Sing then p ^ (-(1 + σ)) else 0) + p ^ (-2 : ℝ)) := sum_le_sum hpt
    _ ≤ 1 + (d : ℝ) * p ^ (-(1 + σ)) + ((2 ^ E.card : ℕ) : ℝ) * p ^ (-2 : ℝ) := by
        rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left (empty_mem_powerset E),
          sum_ite_mem, sum_const, sum_const, card_powerset, nsmul_eq_mul, nsmul_eq_mul]
        have hcard : (E.powerset ∩ Sing).card ≤ d :=
          (card_le_card inter_subset_right).trans (card_image_le.trans (hd i))
        have hx : (0 : ℝ) ≤ p ^ (-(1 + σ)) := by positivity
        have : ((E.powerset ∩ Sing).card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hcard
        nlinarith
    _ ≤ _ := by
        have hx : (0 : ℝ) ≤ p ^ (-(1 + σ)) := by positivity
        have hy : (0 : ℝ) ≤ p ^ (-2 : ℝ) := by positivity
        have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ p ^ (-(1 + σ)) by linarith) d
        have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ p ^ (-2 : ℝ) by linarith) (2 ^ E.card)
        have h3 : (0 : ℝ) ≤ (d : ℝ) * p ^ (-(1 + σ)) := by positivity
        have h4 : (0 : ℝ) ≤ ((2 ^ E.card : ℕ) : ℝ) * p ^ (-2 : ℝ) := by positivity
        calc 1 + (d : ℝ) * p ^ (-(1 + σ)) + ((2 ^ E.card : ℕ) : ℝ) * p ^ (-2 : ℝ)
            ≤ (1 + (d : ℝ) * p ^ (-(1 + σ))) *
                (1 + ((2 ^ E.card : ℕ) : ℝ) * p ^ (-2 : ℝ)) := by nlinarith
          _ ≤ _ := mul_le_mul h1 h2 (by linarith) (by positivity)

/-- A key inequality for the partial sums of `n ^ (-(1 + σ))`. -/
private lemma rpow_step {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) {a : ℝ} (ha : 1 ≤ a) :
    σ * (a + 1) ^ (-(1 + σ)) ≤ a ^ (-σ) - (a + 1) ^ (-σ) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < a + 1 := by linarith
  have hbern := rpow_one_add_le_one_add_mul_self (s := -1 / (a + 1))
    (by rw [neg_div, neg_le_neg_iff, div_le_one hb0]; linarith) hσ0.le hσ1
  have hfrac : 1 + -1 / (a + 1) = a / (a + 1) := by field_simp; ring
  rw [hfrac, Real.div_rpow ha0.le hb0.le] at hbern
  set u := a ^ σ with hu
  set v := (a + 1) ^ σ with hv
  have hu0 : 0 < u := Real.rpow_pos_of_pos ha0 σ
  have hv0 : 0 < v := Real.rpow_pos_of_pos hb0 σ
  have huv : u ≤ v := Real.rpow_le_rpow ha0.le (by linarith) hσ0.le
  have e1 : a ^ (-σ) = u⁻¹ := Real.rpow_neg ha0.le σ
  have e2 : (a + 1) ^ (-σ) = v⁻¹ := Real.rpow_neg hb0.le σ
  have e3 : (a + 1) ^ (-(1 + σ)) = ((a + 1) * v)⁻¹ := by
    rw [Real.rpow_neg hb0.le, Real.rpow_add hb0, Real.rpow_one]
  rw [e1, e2, e3]
  have key : σ * v ≤ (a + 1) * (v - u) := by
    rw [div_le_iff₀ hv0] at hbern
    have h1 : (1 + σ * (-1 / (a + 1))) * v = v - σ * v / (a + 1) := by ring
    have h2 : σ * v / (a + 1) ≤ v - u := by linarith
    rw [div_le_iff₀ hb0] at h2
    linarith
  rw [show u⁻¹ - v⁻¹ = (v - u) / (u * v) by field_simp, ← div_eq_mul_inv, div_le_div_iff₀
    (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left huv hσ0.le]

/-- Partial sums of `n ^ (-(1 + σ))`. -/
private lemma partial_zeta_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (M : ℕ) :
    ∑ n ∈ Icc 1 M, (n : ℝ) ^ (-(1 + σ)) ≤ 1 + 1 / σ := by
  have aux : ∀ M : ℕ, ∑ n ∈ Icc 1 (M + 1), (n : ℝ) ^ (-(1 + σ)) ≤
      1 + (1 - ((M + 1 : ℕ) : ℝ) ^ (-σ)) / σ := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_Icc_succ_top (by omega)]
      have h := rpow_step hσ0 hσ1 (a := ((M + 1 : ℕ) : ℝ)) (by
        exact_mod_cast Nat.succ_pos M)
      have hcast : ((M + 1 : ℕ) : ℝ) + 1 = ((M + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast] at h
      have : (1 - ((M + 1 : ℕ) : ℝ) ^ (-σ)) / σ + ((M + 1 + 1 : ℕ) : ℝ) ^ (-(1 + σ)) ≤
          (1 - ((M + 1 + 1 : ℕ) : ℝ) ^ (-σ)) / σ := by
        rw [div_add' _ _ _ hσ0.ne', div_le_div_iff_of_pos_right hσ0]
        linarith
      linarith
  rcases M with _ | M
  · rw [Icc_eq_empty_of_lt zero_lt_one, sum_empty]
    positivity
  · have h := aux M
    have : 0 ≤ ((M + 1 : ℕ) : ℝ) ^ (-σ) / σ := by positivity
    rw [sub_div] at h
    linarith [show (1 : ℝ) / σ - ((M + 1 : ℕ) : ℝ) ^ (-σ) / σ ≤ 1 / σ by linarith]

/-- Products over primes of `1 + p ^ (-(1 + σ))` are bounded by the partial zeta sums. -/
private lemma prod_one_add_rpow_le (S : Finset Nat.Primes) {σ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) :
    ∏ p ∈ S, (1 + ((p : ℕ) : ℝ) ^ (-(1 + σ))) ≤ 1 + 1 / σ := by
  rw [prod_one_add]
  have h1 : ∀ T ∈ S.powerset, ∏ p ∈ T, ((p : ℕ) : ℝ) ^ (-(1 + σ)) =
      ((∏ p ∈ T, (p : ℕ) : ℕ) : ℝ) ^ (-(1 + σ)) := by
    intro T _
    rw [Nat.cast_prod, Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg _)]
  rw [sum_congr rfl h1]
  let emb : Nat.Primes ↪ ℕ := ⟨fun p => (p : ℕ), fun a b h => Subtype.ext h⟩
  have key : ∀ T : Finset Nat.Primes, (∏ p ∈ T, (p : ℕ)).primeFactors = T.map emb := by
    intro T
    have : ∏ p ∈ T, (p : ℕ) = ∏ q ∈ T.map emb, q := by
      rw [prod_map]
      rfl
    rw [this]
    apply Nat.primeFactors_prod
    intro q hq
    obtain ⟨p, _, rfl⟩ := mem_map.mp hq
    exact p.2
  have hinj : Set.InjOn (fun T : Finset Nat.Primes => ∏ p ∈ T, (p : ℕ)) ↑S.powerset := by
    intro T₁ _ T₂ _ h
    have h' := congrArg Nat.primeFactors h
    simp only at h'
    rw [key, key] at h'
    exact map_injective _ h'
  rw [← sum_image (f := fun n : ℕ => (n : ℝ) ^ (-(1 + σ))) hinj]
  calc _ ≤ ∑ n ∈ Icc 1 (∏ p ∈ S, (p : ℕ)), (n : ℝ) ^ (-(1 + σ)) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro n hn
          obtain ⟨T, hT, rfl⟩ := mem_image.mp hn
          have hpos : ∀ U : Finset Nat.Primes, 0 < ∏ p ∈ U, (p : ℕ) :=
            fun U => prod_pos fun p _ => p.2.pos
          rw [mem_Icc]
          exact ⟨hpos T, Nat.le_of_dvd (hpos S)
            (prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hT))⟩
        · intro n _ _
          positivity
    _ ≤ _ := partial_zeta_le hσ0 hσ1 _

/-- The local factor of the coprimality density at `x`. -/
private noncomputable def lam {k : ℕ} (E : Finset (Fin k × Fin k)) (x : ℝ) : ℝ :=
  ∑ F ∈ E.powerset, (-1 : ℝ) ^ F.card / x ^ (vtx F).card

/-- The local factor differs from `1` by `O(x⁻²)`. -/
private lemma abs_lam_sub_one_le {k : ℕ} (E : Finset (Fin k × Fin k)) (hE : ∀ e ∈ E, e.1 < e.2)
    {x : ℝ} (hx : 1 ≤ x) : |lam E x - 1| ≤ ((2 ^ E.card : ℕ) : ℝ) * (x ^ 2)⁻¹ := by
  unfold lam
  rw [← add_sum_erase _ _ (empty_mem_powerset E)]
  simp only [vtx_empty, card_empty, pow_zero, div_one, add_sub_cancel_left]
  have hx0 : 0 < x := by linarith
  calc _ ≤ ∑ F ∈ E.powerset.erase ∅, |(-1 : ℝ) ^ F.card / x ^ (vtx F).card| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ F ∈ E.powerset.erase ∅, (x ^ 2)⁻¹ := by
        apply sum_le_sum
        intro F hF
        obtain ⟨hne, hF⟩ := mem_erase.mp hF
        obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hne
        have hlt := hE e (mem_powerset.mp hF he)
        have h2 : 2 ≤ (vtx F).card := one_lt_card.mpr ⟨e.1, mem_vtx.mpr ⟨e, he, Or.inl rfl⟩,
          e.2, mem_vtx.mpr ⟨e, he, Or.inr rfl⟩, hlt.ne⟩
        rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_pow, abs_of_pos hx0, one_div]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hx h2)
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast (card_erase_le).trans (card_powerset E).le

/-- Products over primes of `1 + p⁻²` are at most `2`. -/
private lemma prod_one_add_inv_sq_le (S : Finset Nat.Primes) :
    ∏ p ∈ S, (1 + ((((p : ℕ) : ℝ)) ^ 2)⁻¹) ≤ 2 := by
  have h := prod_one_add_rpow_le S (σ := 1) one_pos le_rfl
  have he : ∀ p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(1 + 1 : ℝ)) = ((((p : ℕ) : ℝ)) ^ 2)⁻¹ := by
    intro p
    rw [show (-(1 + 1 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg _),
      Real.rpow_natCast]
  simp only [he] at h
  linarith

/-- Products over primes of `1 + B p⁻²`. -/
private lemma prod_one_add_mul_inv_sq_le (S : Finset Nat.Primes) (B : ℕ) :
    ∏ p ∈ S, (1 + (B : ℝ) * ((((p : ℕ) : ℝ)) ^ 2)⁻¹) ≤ 2 ^ B := by
  calc _ ≤ ∏ p ∈ S, (1 + ((((p : ℕ) : ℝ)) ^ 2)⁻¹) ^ B := by
        apply prod_le_prod₀
        · intro p _
          positivity
        · intro p _
          exact one_add_mul_le_pow (by have : (0 : ℝ) ≤ ((((p : ℕ) : ℝ)) ^ 2)⁻¹ := by positivity
                                       linarith) B
    _ ≤ _ := by
        rw [prod_pow]
        exact pow_le_pow_left₀ (prod_nonneg fun p _ => by positivity)
          (prod_one_add_inv_sq_le S) B

/-- Sums of `p⁻²` over finite sets of primes larger than `N`. -/
private lemma sum_primes_inv_sq_le {N : ℕ} (hN : 1 ≤ N) (U : Finset Nat.Primes)
    (hU : ∀ p ∈ U, N < (p : ℕ)) : ∑ p ∈ U, ((((p : ℕ) : ℝ)) ^ 2)⁻¹ ≤ 2 / N := by
  let emb : Nat.Primes ↪ ℕ := ⟨fun p => (p : ℕ), fun a b h => Subtype.ext h⟩
  have h1 : ∑ p ∈ U, ((((p : ℕ) : ℝ)) ^ 2)⁻¹ = ∑ n ∈ U.map emb, (((n : ℕ) : ℝ) ^ 2)⁻¹ := by
    rw [sum_map]
    rfl
  set M := ∑ p ∈ U, (p : ℕ) with hM
  have h2 : U.map emb ⊆ Ioo N (M + 1) := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hn
    rw [mem_Ioo]
    exact ⟨hU p hp, Nat.lt_succ_of_le (single_le_sum (f := fun p : Nat.Primes => (p : ℕ))
      (fun _ _ => Nat.zero_le _) hp)⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [h1]
  calc _ ≤ ∑ n ∈ Ioo N (M + 1), (((n : ℕ) : ℝ) ^ 2)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg h2 (fun _ _ _ => by positivity)
    _ ≤ 2 / ((N : ℝ) + 1) := sum_Ioo_inv_sq_le N (M + 1)
    _ ≤ 2 / N := div_le_div_of_nonneg_left (by norm_num) hN0 (by linarith)

/-- The partial Euler products converge to the coprimality density at rate `O(1 / N)`. -/
private lemma density_sub_partial_le {k : ℕ} (E : Finset (Fin k × Fin k))
    (hE : ∀ e ∈ E, e.1 < e.2) {N : ℕ} (hN : 1 ≤ N) :
    |coprimalityDensity E - ∏ p ∈ primesLE N, lam E ((p : ℕ) : ℝ)| ≤
      2 ^ (2 ^ E.card) * (2 * ((2 ^ E.card : ℕ) : ℝ)) * Real.exp (2 * ((2 ^ E.card : ℕ) : ℝ)) /
        N := by
  set B : ℝ := ((2 ^ E.card : ℕ) : ℝ) with hB
  have hB0 : 0 ≤ B := Nat.cast_nonneg _
  have hp1 : ∀ p : Nat.Primes, (1 : ℝ) ≤ ((p : ℕ) : ℝ) := fun p => by
    exact_mod_cast p.2.one_lt.le
  have hbound : ∀ p : Nat.Primes, ‖lam E ((p : ℕ) : ℝ) - 1‖ ≤ B * ((((p : ℕ) : ℝ)) ^ 2)⁻¹ :=
    fun p => by rw [Real.norm_eq_abs]; exact abs_lam_sub_one_le E hE (hp1 p)
  have hsum : Summable fun p : Nat.Primes => ‖lam E ((p : ℕ) : ℝ) - 1‖ := by
    have hs : Summable fun p : Nat.Primes => ((((p : ℕ) : ℝ)) ^ 2)⁻¹ := by
      have := Nat.Primes.summable_rpow.mpr (show (-2 : ℝ) < -1 by norm_num)
      refine this.congr fun p => ?_
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg _),
        Real.rpow_natCast]
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound (hs.mul_left B)
  have hmult := multipliable_one_add_of_summable hsum
  have hlim : Filter.Tendsto (fun T : Finset Nat.Primes => ∏ p ∈ T, lam E ((p : ℕ) : ℝ))
      Filter.atTop (nhds (coprimalityDensity E)) := by
    have h := hmult.hasProd
    simp only [add_sub_cancel] at h
    exact h
  set P := ∏ p ∈ primesLE N, lam E ((p : ℕ) : ℝ) with hP
  have hPabs : |P| ≤ 2 ^ (2 ^ E.card) := by
    rw [hP, abs_prod]
    calc _ ≤ ∏ p ∈ primesLE N, (1 + B * ((((p : ℕ) : ℝ)) ^ 2)⁻¹) := by
          apply prod_le_prod₀
          · intro p _
            exact abs_nonneg _
          · intro p _
            have h := abs_lam_sub_one_le E hE (hp1 p)
            have : |lam E ((p : ℕ) : ℝ)| ≤ 1 + |lam E ((p : ℕ) : ℝ) - 1| := by
              have := abs_add_le (lam E ((p : ℕ) : ℝ) - 1) 1
              simp only [sub_add_cancel, abs_one] at this
              linarith
            linarith
      _ ≤ _ := prod_one_add_mul_inv_sq_le _ _
  have hclosed : IsClosed {y : ℝ | |y - P| ≤
      2 ^ (2 ^ E.card) * (2 * B) * Real.exp (2 * B) / N} :=
    isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  have hev : ∀ᶠ T : Finset Nat.Primes in Filter.atTop, ∏ p ∈ T, lam E ((p : ℕ) : ℝ) ∈
      {y : ℝ | |y - P| ≤ 2 ^ (2 ^ E.card) * (2 * B) * Real.exp (2 * B) / N} := by
    filter_upwards [Filter.eventually_ge_atTop (primesLE N)] with T hT
    rw [← prod_sdiff hT, ← hP]
    set U := T \ primesLE N with hU
    have hUbig : ∀ p ∈ U, N < (p : ℕ) := by
      intro p hp
      have := (mem_sdiff.mp hp).2
      rw [mem_primesLE] at this
      omega
    have hsumU : ∑ p ∈ U, ‖lam E ((p : ℕ) : ℝ) - 1‖ ≤ 2 * B / N := by
      calc _ ≤ ∑ p ∈ U, B * ((((p : ℕ) : ℝ)) ^ 2)⁻¹ := sum_le_sum fun p _ => hbound p
        _ = B * ∑ p ∈ U, ((((p : ℕ) : ℝ)) ^ 2)⁻¹ := by rw [mul_sum]
        _ ≤ B * (2 / N) := mul_le_mul_of_nonneg_left (sum_primes_inv_sq_le hN U hUbig) hB0
        _ = 2 * B / N := by ring
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hBN : 2 * B / N ≤ 2 * B := div_le_self (by positivity) hN'
    have htail : |∏ p ∈ U, lam E ((p : ℕ) : ℝ) - 1| ≤ 2 * B / N * Real.exp (2 * B) := by
      have h := Finset.norm_prod_one_add_sub_one_le U (fun p => lam E ((p : ℕ) : ℝ) - 1)
      simp only [add_sub_cancel, Real.norm_eq_abs] at h
      set a := ∑ p ∈ U, |lam E ((p : ℕ) : ℝ) - 1| with ha
      have ha' : a ≤ 2 * B / N := by simpa [Real.norm_eq_abs] using hsumU
      have ha0 : 0 ≤ a := sum_nonneg fun p _ => abs_nonneg _
      have h1 : Real.exp a - 1 ≤ a * Real.exp a := by
        have := Real.add_one_le_exp (-a)
        have h2 : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos a]
      have h3 : Real.exp a ≤ Real.exp (2 * B) := Real.exp_le_exp.mpr (ha'.trans hBN)
      calc _ ≤ Real.exp a - 1 := h
        _ ≤ a * Real.exp a := h1
        _ ≤ 2 * B / N * Real.exp (2 * B) :=
          mul_le_mul ha' h3 (Real.exp_pos _).le (by positivity)
    calc |(∏ p ∈ U, lam E ((p : ℕ) : ℝ)) * P - P|
        = |P| * |∏ p ∈ U, lam E ((p : ℕ) : ℝ) - 1| := by
          rw [← abs_mul]
          ring_nf
      _ ≤ 2 ^ (2 ^ E.card) * (2 * B / N * Real.exp (2 * B)) :=
          mul_le_mul hPabs htail (abs_nonneg _) (by positivity)
      _ = 2 ^ (2 ^ E.card) * (2 * B) * Real.exp (2 * B) / N := by ring
  exact hclosed.mem_of_tendsto hlim hev

private lemma modulus_pos {k : ℕ} {S : Finset Nat.Primes} (F : S → Finset (Fin k × Fin k))
    (j : Fin k) : 1 ≤ modulus F j := by
  unfold modulus
  rw [Nat.one_le_iff_ne_zero]
  apply Nat.pos_iff_ne_zero.mp
  apply Finset.prod_pos
  intro p _
  split_ifs
  · exact (p : Nat.Primes).2.pos
  · exact one_pos

/-- The count of tuples coprime along `E` differs from the partial Euler product by the
rounding errors, bounded by Rankin's trick. -/
private lemma count_sub_partial_le {k N : ℕ} (hN : 1 ≤ N) (E : Finset (Fin k × Fin k))
    (hE : ∀ e ∈ E, e.1 < e.2) {d : ℕ}
    (hd : ∀ j : Fin k, (E.filter fun e => e.1 = j ∨ e.2 = j).card ≤ d)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    |(∑ n ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), (coprimalityIndicator E n : ℝ)) -
        (∏ p ∈ primesLE N, lam E ((p : ℕ) : ℝ)) * (N : ℝ) ^ k| ≤
      k * (N : ℝ) ^ (σ + ((k - 1 : ℕ) : ℝ)) * ((1 + 1 / σ) ^ d * 2 ^ (2 ^ E.card)) := by
  have hcount : (∑ n ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N),
      (coprimalityIndicator E n : ℝ)) =
        ∑ F ∈ Fintype.piFinset (fun _ : primesLE N => E.powerset),
          (∏ p : primesLE N, (-1 : ℝ) ^ (F p).card) * ∏ j, ((N / modulus F j : ℕ) : ℝ) := by
    rw [sum_congr rfl (fun n hn => indicator_eq_sum E n (fun j => Fintype.mem_piFinset.mp hn j)),
      sum_comm]
    exact sum_congr rfl (fun F _ => sum_assignment_term F)
  simp only [lam]
  rw [hcount, prod_localFactor_mul, ← sum_sub_distrib]
  have hF : ∀ F ∈ Fintype.piFinset (fun _ : primesLE N => E.powerset),
      |(∏ p : primesLE N, (-1 : ℝ) ^ (F p).card) * ∏ j, ((N / modulus F j : ℕ) : ℝ) -
        (∏ p : primesLE N, (-1 : ℝ) ^ (F p).card) * ∏ j, ((N : ℝ) / modulus F j)| ≤
      ∑ i, (N : ℝ) ^ (σ + ((k - 1 : ℕ) : ℝ)) * ∏ p : primesLE N, ∏ j ∈ vtx (F p),
        (((p : Nat.Primes) : ℕ) : ℝ) ^ (-(if j = i then σ else 1)) := by
    intro F _
    rw [← mul_sub, abs_mul, abs_prod]
    simp only [abs_pow, abs_neg, abs_one, one_pow, prod_const_one, one_mul]
    have hfl := fun j => floor_err hN (modulus_pos F j) hσ0.le hσ1
    obtain ⟨h1, h2⟩ := prod_sub_prod_le univ (fun j => (N : ℝ) / modulus F j)
      (fun j => ((N / modulus F j : ℕ) : ℝ)) (fun j _ => (hfl j).1) (fun j _ => (hfl j).2.1)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
    refine h2.trans (sum_le_sum fun i _ => ?_)
    rw [← weight_eq hN F i σ]
    exact mul_le_mul_of_nonneg_right (hfl i).2.2
      (prod_nonneg fun j _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hzeta2 : ∏ p ∈ primesLE N, (1 + ((p : ℕ) : ℝ) ^ (-2 : ℝ)) ≤ 2 := by
    refine (prod_congr rfl fun p _ => ?_).trans_le (prod_one_add_inv_sq_le (primesLE N))
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg _),
      Real.rpow_natCast]
  calc _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ _ := sum_le_sum hF
    _ = ∑ i, (N : ℝ) ^ (σ + ((k - 1 : ℕ) : ℝ)) * ∏ p : primesLE N, ∑ F' ∈ E.powerset,
          ∏ j ∈ vtx F', (((p : Nat.Primes) : ℕ) : ℝ) ^ (-(if j = i then σ else 1)) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [← mul_sum, Finset.prod_univ_sum]
    _ ≤ ∑ _i : Fin k, (N : ℝ) ^ (σ + ((k - 1 : ℕ) : ℝ)) *
          ((1 + 1 / σ) ^ d * 2 ^ (2 ^ E.card)) := by
        apply sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc _ ≤ ∏ p : primesLE N, ((1 + (((p : Nat.Primes) : ℕ) : ℝ) ^ (-(1 + σ))) ^ d *
                (1 + (((p : Nat.Primes) : ℕ) : ℝ) ^ (-2 : ℝ)) ^ (2 ^ E.card)) :=
              prod_le_prod₀ (fun p _ => sum_nonneg fun F _ => prod_nonneg fun j _ => by positivity)
                (fun p _ => local_bound E hE hd i hσ0.le
                  (by exact_mod_cast (p : Nat.Primes).2.one_lt.le))
          _ = (∏ p ∈ primesLE N, (1 + ((p : ℕ) : ℝ) ^ (-(1 + σ)))) ^ d *
                (∏ p ∈ primesLE N, (1 + ((p : ℕ) : ℝ) ^ (-2 : ℝ))) ^ (2 ^ E.card) := by
              rw [prod_mul_distrib, prod_pow, prod_pow,
                prod_coe_sort (primesLE N) (fun p : Nat.Primes => 1 + ((p : ℕ) : ℝ) ^ (-(1 + σ))),
                prod_coe_sort (primesLE N) (fun p : Nat.Primes => 1 + ((p : ℕ) : ℝ) ^ (-2 : ℝ))]
          _ ≤ _ := mul_le_mul
              (pow_le_pow_left₀ (prod_nonneg fun p _ => by positivity)
                (prod_one_add_rpow_le _ hσ0 hσ1) _)
              (pow_le_pow_left₀ (prod_nonneg fun p _ => by positivity) hzeta2 _)
              (by positivity) (by positivity)
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Counting tuples coprime along a graph with bounded degrees.** Let $k \ge 2$ and let $E$
be a set of pairs $(i, j)$ with $0 \le i < j < k$, the edge set of a graph $G$ on the vertices
$0, \dots, k-1$. Let $d$ be a natural number such that every vertex lies in at most $d$ pairs of
$E$, and let $\delta_G$ be the coprimality indicator and $A_G$ the coprimality density of $G$.
Then there is a real constant $C$ such that for every integer $N \ge 2$,
$$\Bigl|\sum_{n \in \{1, \dots, N\}^k} \delta_G(n) - A_G N^k\Bigr| \le C N^{k-1} (\log N)^d.$$ -/
public theorem _root_.MetaMathlibExt.coprimality_graph_count_asymp_of_degree_le {k : ℕ} (hk : 2 ≤ k)
    (E : Finset (Fin k × Fin k)) (hE : ∀ e ∈ E, e.1 < e.2) {d : ℕ}
    (hd : ∀ i : Fin k, (E.filter fun e => e.1 = i ∨ e.2 = i).card ≤ d) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      |(∑ n ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), (coprimalityIndicator E n : ℝ)) -
          coprimalityDensity E * (N : ℝ) ^ k| ≤
        C * (N : ℝ) ^ (k - 1) * Real.log N ^ d := by
  set K := 2 ^ (2 ^ E.card) * (2 * ((2 ^ E.card : ℕ) : ℝ)) *
    Real.exp (2 * ((2 ^ E.card : ℕ) : ℝ)) with hK
  set c := Real.log 2 with hc
  have hc0 : 0 < c := Real.log_pos one_lt_two
  refine ⟨k * Real.exp 1 * (2 / c + 1) ^ d * 2 ^ (2 ^ E.card) + K * (1 / c) ^ d,
    fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set L := Real.log N with hL
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hNr
  have hL0 : 0 < L := by linarith
  set σ := 1 / (1 + L) with hσ
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ ≤ 1 := by
    rw [hσ, div_le_one (by positivity)]
    linarith
  have h1 := count_sub_partial_le hN1 E hE hd hσ0 hσ1
  have h2 := density_sub_partial_le E hE hN1
  set P := ∏ p ∈ primesLE N, lam E ((p : ℕ) : ℝ) with hP
  set T := ∑ n ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), (coprimalityIndicator E n : ℝ)
    with hT
  have hNσ : (N : ℝ) ^ σ ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hN0, ← hL]
    apply Real.exp_le_exp.mpr
    rw [hσ, mul_one_div, div_le_one (by positivity)]
    linarith
  have hσinv : 1 + 1 / σ ≤ (2 / c + 1) * L := by
    have h2c : 2 ≤ 2 / c * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
      linarith
    rw [hσ, one_div_one_div]
    linarith
  have hpow : (N : ℝ) ^ (σ + ((k - 1 : ℕ) : ℝ)) = (N : ℝ) ^ σ * (N : ℝ) ^ (k - 1) := by
    rw [Real.rpow_add hN0, Real.rpow_natCast]
  have hNk : (N : ℝ) ^ k = N * (N : ℝ) ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hone : (1 : ℝ) ≤ (1 / c) ^ d * L ^ d := by
    rw [← mul_pow]
    exact one_le_pow₀ (by rw [one_div_mul_eq_div, le_div_iff₀ hc0]; linarith)
  have hE1 : |T - P * (N : ℝ) ^ k| ≤
      k * Real.exp 1 * (2 / c + 1) ^ d * 2 ^ (2 ^ E.card) * (N : ℝ) ^ (k - 1) *
        L ^ d := by
    refine h1.trans ?_
    rw [hpow]
    have h3 : (1 + 1 / σ) ^ d ≤ (2 / c + 1) ^ d * L ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hσinv _
    calc (k : ℝ) * ((N : ℝ) ^ σ * (N : ℝ) ^ (k - 1)) * ((1 + 1 / σ) ^ d * 2 ^ (2 ^ E.card))
        ≤ (k : ℝ) * (Real.exp 1 * (N : ℝ) ^ (k - 1)) *
            (((2 / c + 1) ^ d * L ^ d) * 2 ^ (2 ^ E.card)) := by gcongr
      _ = _ := by ring
  have hE2 : |P * (N : ℝ) ^ k - coprimalityDensity E * (N : ℝ) ^ k| ≤
      K * (1 / c) ^ d * (N : ℝ) ^ (k - 1) * L ^ d := by
    rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) ^ k)]
    calc |coprimalityDensity E - P| * (N : ℝ) ^ k ≤ K / N * (N : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = K * (N : ℝ) ^ (k - 1) := by
          rw [hNk]
          field_simp
      _ ≤ K * (N : ℝ) ^ (k - 1) * ((1 / c) ^ d * L ^ d) :=
          le_mul_of_one_le_right (by positivity) hone
      _ = _ := by ring
  calc |T - coprimalityDensity E * (N : ℝ) ^ k|
      ≤ |T - P * (N : ℝ) ^ k| + |P * (N : ℝ) ^ k - coprimalityDensity E * (N : ℝ) ^ k| :=
        abs_sub_le _ _ _
    _ ≤ _ := add_le_add hE1 hE2
    _ = _ := by ring

private lemma sum_mul_sub_mul {ι : Type*} (s : Finset ι) (a b c : ℝ) (f g : ι → ℝ) :
    a * b * ∑ i ∈ s, f i - a * b * (∑ i ∈ s, g i) * c = a * b * ∑ i ∈ s, (f i - g i * c) := by
  rw [sum_sub_distrib, ← sum_mul]
  ring

end ExactlyCoprimePairsCountAsymp

open ExactlyCoprimePairsCountAsymp in
/-- **Asymptotic count of tuples with exactly $r$ coprime pairs.** Let $k \ge 2$ and $r \ge 0$.
For a set $E$ of pairs $(a, b)$ with $0 \le a < b < k$, let $A_E$ be the coprimality density of
the graph with edge set $E$, and put
$$C_{k,r} = \sum_{j=r}^{k(k-1)/2} (-1)^{j-r} \binom{j}{r} \sum_{|E| = j} A_E,$$
where the inner sum runs over the $j$-element sets $E$ of such pairs. Then there is a real
constant $C$ such that for every integer $N \ge 2$ the number $T_r(N)$ of tuples
$n \in \{1, \dots, N\}^k$ with exactly $r$ coprime pairs satisfies
$$|T_r(N) - C_{k,r} N^k| \le C N^{k-1} (\log N)^{k-1}.$$

Source: László Tóth, *On the Asymptotic Density of k-tuples of Positive
Integers with Pairwise Non-Coprime Components*, Journal of Integer Sequences 27
(2024), Article 24.8.5, Theorem 11 (`jis-2024-24.8.5-thm-11`). -/
public theorem exactly_coprime_pairs_count_asymp {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      |((Fintype.piFinset (fun _ : Fin k => Icc 1 N)).filter
            fun n => coprimePairCount n = r).card -
          (∑ j ∈ Icc r (k * (k - 1) / 2), (-1 : ℝ) ^ (j - r) * (j.choose r : ℝ) *
            ∑ E ∈ (univ.filter fun e : Fin k × Fin k => e.1 < e.2).powersetCard j,
              coprimalityDensity E) * (N : ℝ) ^ k|
        ≤ C * (N : ℝ) ^ (k - 1) * Real.log N ^ (k - 1)
    := by
  have hgraph : ∀ E : Finset (Fin k × Fin k), ∃ C : ℝ,
      E ⊆ univ.filter (fun e : Fin k × Fin k => e.1 < e.2) → ∀ N : ℕ, 2 ≤ N →
        |(∑ n ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), (coprimalityIndicator E n : ℝ)) -
            coprimalityDensity E * (N : ℝ) ^ k| ≤
          C * (N : ℝ) ^ (k - 1) * Real.log N ^ (k - 1) := by
    intro E
    by_cases hE : E ⊆ univ.filter (fun e : Fin k × Fin k => e.1 < e.2)
    · have hE' : ∀ e ∈ E, e.1 < e.2 := fun e he => (mem_filter.mp (hE he)).2
      obtain ⟨C, hC⟩ := coprimality_graph_count_asymp_of_degree_le hk E hE' (card_edges_at_le E hE')
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hE⟩
  choose C hC using hgraph
  refine ⟨∑ j ∈ Icc r (k * (k - 1) / 2), (j.choose r : ℝ) *
    ∑ E ∈ (univ.filter fun e : Fin k × Fin k => e.1 < e.2).powersetCard j, C E,
    fun N hN => ?_⟩
  have hpt : ∀ n : Fin k → ℕ, (if coprimePairCount n = r then (1 : ℝ) else 0) =
      ∑ j ∈ Icc r (k * (k - 1) / 2), (-1 : ℝ) ^ (j - r) * (j.choose r : ℝ) *
        ∑ E ∈ (univ.filter fun e : Fin k × Fin k => e.1 < e.2).powersetCard j,
          (coprimalityIndicator E n : ℝ) := by
    intro n
    have h := congrArg (Int.cast : ℤ → ℝ) (exactly_coprime_pairs_inclusion_exclusion r n)
    push_cast at h
    exact h
  have hcount : (((Fintype.piFinset (fun _ : Fin k => Icc 1 N)).filter
      fun n => coprimePairCount n = r).card : ℝ) =
        ∑ j ∈ Icc r (k * (k - 1) / 2), (-1 : ℝ) ^ (j - r) * (j.choose r : ℝ) *
          ∑ E ∈ (univ.filter fun e : Fin k × Fin k => e.1 < e.2).powersetCard j,
            ∑ n ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), (coprimalityIndicator E n : ℝ) := by
    rw [natCast_card_filter, sum_congr rfl (fun n _ => hpt n), sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum, sum_comm]
  rw [hcount, sum_mul, ← sum_sub_distrib]
  calc _ ≤ ∑ j ∈ Icc r (k * (k - 1) / 2), |(-1 : ℝ) ^ (j - r) * (j.choose r : ℝ) *
          ∑ E ∈ (univ.filter fun e : Fin k × Fin k => e.1 < e.2).powersetCard j,
            ∑ n ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), (coprimalityIndicator E n : ℝ) -
        (-1 : ℝ) ^ (j - r) * (j.choose r : ℝ) *
          (∑ E ∈ (univ.filter fun e : Fin k × Fin k => e.1 < e.2).powersetCard j,
            coprimalityDensity E) * (N : ℝ) ^ k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Icc r (k * (k - 1) / 2), (j.choose r : ℝ) *
          ∑ E ∈ (univ.filter fun e : Fin k × Fin k => e.1 < e.2).powersetCard j,
            C E * (N : ℝ) ^ (k - 1) * Real.log N ^ (k - 1) := by
        apply sum_le_sum
        intro j _
        rw [sum_mul_sub_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          Nat.abs_cast]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun E hE => ?_)
        exact hC E (mem_powersetCard.mp hE).1 N hN
    _ = _ := by
        simp only [mul_sum, sum_mul]
        exact sum_congr rfl fun j _ => sum_congr rfl fun E _ => by ring

end

end MetaMathlibExt
