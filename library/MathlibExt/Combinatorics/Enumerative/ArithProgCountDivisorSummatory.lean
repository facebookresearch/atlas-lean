/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AP.Basic

/-!
# Counting arithmetic progressions in an initial segment

An arithmetic progression in `{1, …, n}` with at least two elements is determined by its first
term `a`, its difference `d ≥ 1` and the number `j ≥ 1` of steps. The parameter triples are
exactly the positive integers `a, d, j` satisfying `a + j * d ≤ n`. The map `(a, d, j) ↦ (a + j * d - 1, d, j)` sends them bijectively onto the
triples `(m, d, j)` with `m < n` and `j * d ≤ m`, whose number for fixed `m` is
`∑_{k = 1}^{m} ⌊m / k⌋`.

## References

* Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29 (2026),
  Article 26.1.8, Theorem 5.
-/

namespace MetaMathlibExt

open Finset

@[expose] public section

/-- The triples `(a, d, j)` of first term, difference and number of steps of the arithmetic
progressions with at least two elements in `{1, …, n}`. -/
private def apData (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Icc 1 n) ×ˢ (Icc 1 n) ×ˢ (Icc 1 n)).filter fun t => t.1 + t.2.2 * t.2.1 ≤ n

/-- The arithmetic progression with first term `a`, difference `d` and `j + 1` terms. -/
private def apSet (t : ℕ × ℕ × ℕ) : Finset ℕ := (range (t.2.2 + 1)).image fun i => t.1 + i * t.2.1

private lemma mem_apSet {t : ℕ × ℕ × ℕ} {x : ℕ} :
    x ∈ apSet t ↔ ∃ i < t.2.2 + 1, t.1 + i * t.2.1 = x := by
  simp [apSet]

private lemma apSet_card {t : ℕ × ℕ × ℕ} (hd : 1 ≤ t.2.1) : (apSet t).card = t.2.2 + 1 := by
  rw [apSet, card_image_of_injective, card_range]
  intro i i' h
  have : i * t.2.1 = i' * t.2.1 := by simpa using h
  exact Nat.eq_of_mul_eq_mul_right hd this

private lemma apSet_injOn {n : ℕ} : Set.InjOn apSet ↑(apData n) := by
  rintro ⟨a, d, j⟩ ht ⟨a', d', j'⟩ ht' h
  simp only [apData, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at ht ht'
  obtain ⟨⟨⟨ha1, han⟩, ⟨hd1, hdn⟩, ⟨hj1, hjn⟩⟩, hle⟩ := ht
  obtain ⟨⟨⟨ha1', han'⟩, ⟨hd1', hdn'⟩, ⟨hj1', hjn'⟩⟩, hle'⟩ := ht'
  have hc := congrArg Finset.card h
  rw [apSet_card (t := (a, d, j)) hd1, apSet_card (t := (a', d', j')) hd1'] at hc
  simp only [add_left_inj] at hc
  have hj : j = j' := hc
  subst hj
  -- The first terms agree since each is the least element.
  have ha : a = a' := by
    have h1 : a ∈ apSet (a', d', j) := h ▸ mem_apSet.mpr ⟨0, by simp, by simp⟩
    have h2 : a' ∈ apSet (a, d, j) := h.symm ▸ mem_apSet.mpr ⟨0, by simp, by simp⟩
    obtain ⟨i, -, hi⟩ := mem_apSet.mp h1
    obtain ⟨i', -, hi'⟩ := mem_apSet.mp h2
    simp only at hi hi'
    have := Nat.zero_le (i * d')
    have := Nat.zero_le (i' * d)
    omega
  subst ha
  have hd : d = d' := by
    have h1 : a + d ∈ apSet (a, d', j) := h ▸ mem_apSet.mpr ⟨1, by dsimp only; omega, by simp⟩
    have h2 : a + d' ∈ apSet (a, d, j) := h.symm ▸ mem_apSet.mpr ⟨1, by dsimp only; omega, by simp⟩
    obtain ⟨i, -, hi⟩ := mem_apSet.mp h1
    obtain ⟨i', -, hi'⟩ := mem_apSet.mp h2
    simp only at hi hi'
    have h3 : d = i * d' := by omega
    have h4 : d' = i' * d := by omega
    have hi1 : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simp at h3
        omega
      · exact hpos
    have hi1' : 1 ≤ i' := by
      rcases Nat.eq_zero_or_pos i' with rfl | hpos
      · simp at h4
        omega
      · exact hpos
    have e1 : d' ≤ d := by
      calc d' = 1 * d' := (one_mul d').symm
        _ ≤ i * d' := Nat.mul_le_mul_right d' hi1
        _ = d := h3.symm
    have e2 : d ≤ d' := by
      calc d = 1 * d := (one_mul d).symm
        _ ≤ i' * d := Nat.mul_le_mul_right d hi1'
        _ = d' := h4.symm
    omega
  subst hd
  rfl

/-- The progressions in `{1, …, n}` with at least two elements are the sets `apSet t` for the
triples `t` in `apData n`. -/
private lemma ap_iff {n : ℕ} (S : Finset ℕ) :
    (S ⊆ Icc 1 n ∧ 2 ≤ S.card ∧
        ∃ a d : ℕ, 1 ≤ d ∧ (S : Set ℕ).IsAPOfLengthWith S.card a d) ↔
      ∃ t ∈ apData n, apSet t = S := by
  constructor
  · rintro ⟨hsub, hcard, a, d, hd, -, hset⟩
    have hmem : ∀ k : ℕ, k < S.card → a + k • d ∈ S := by
      intro k hk
      have : a + k • d ∈ (S : Set ℕ) := by
        rw [hset]
        exact ⟨k, by exact_mod_cast hk, rfl⟩
      exact_mod_cast this
    obtain ⟨j, hj⟩ : ∃ j, S.card = j + 1 := ⟨S.card - 1, by omega⟩
    have hj1 : 1 ≤ j := by omega
    have ha := mem_Icc.mp (hsub (hmem 0 (by omega)))
    have hlast := mem_Icc.mp (hsub (hmem j (by omega)))
    refine ⟨(a, d, j), ?_, ?_⟩
    · simp only [apData, mem_filter, mem_product, mem_Icc, smul_eq_mul] at hlast ⊢
      simp only [zero_smul, add_zero] at ha
      have h1 : d ≤ j * d := Nat.le_mul_of_pos_left d hj1
      have h2 : j ≤ j * d := Nat.le_mul_of_pos_right j hd
      exact ⟨⟨⟨ha.1, ha.2⟩, ⟨hd, by omega⟩, ⟨hj1, by omega⟩⟩, by omega⟩
    · ext x
      rw [mem_apSet]
      constructor
      · rintro ⟨i, hi, rfl⟩
        dsimp only at hi
        have := hmem i (by omega)
        simpa [smul_eq_mul, mul_comm] using this
      · intro hx
        have hx' : x ∈ (S : Set ℕ) := hx
        rw [hset] at hx'
        obtain ⟨k, hk, rfl⟩ := hx'
        have hk' : k < S.card := by exact_mod_cast hk
        exact ⟨k, by dsimp only; omega, by simp [smul_eq_mul, mul_comm]⟩
  · rintro ⟨⟨a, d, j⟩, ht, rfl⟩
    simp only [apData, mem_filter, mem_product, mem_Icc] at ht
    obtain ⟨⟨⟨ha1, han⟩, ⟨hd1, hdn⟩, ⟨hj1, hjn⟩⟩, hle⟩ := ht
    have hcard := apSet_card (t := (a, d, j)) hd1
    refine ⟨?_, by simp only at hcard; omega, a, d, hd1, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_apSet.mp hx
      simp only at hi ⊢
      rw [mem_Icc]
      refine ⟨by omega, ?_⟩
      have : i * d ≤ j * d := Nat.mul_le_mul_right d (by omega)
      omega
    · simp [ENat.card_eq_coe_fintype_card]
    · ext x
      simp only [Finset.mem_coe, mem_apSet, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, hi, rfl⟩
        refine ⟨i, ?_, by simp [smul_eq_mul, mul_comm]⟩
        rw [hcard]
        exact_mod_cast hi
      · rintro ⟨i, hi, rfl⟩
        refine ⟨i, ?_, by simp [smul_eq_mul, mul_comm]⟩
        rw [hcard] at hi
        exact_mod_cast hi

/-- The pairs `(d, j)` of positive integers with `j * d ≤ m`. -/
private def jdPairs (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 m) ×ˢ (Icc 1 m)).filter fun p => p.2 * p.1 ≤ m

/-- Each difference `d` has `⌊m / d⌋` multiples `j * d ≤ m`. -/
private lemma card_jdPairs (m : ℕ) : (jdPairs m).card = ∑ k ∈ Icc 1 m, m / k := by
  rw [jdPairs, card_filter, sum_product]
  refine sum_congr rfl fun d hd => ?_
  rw [← card_filter]
  have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
  have : (Icc 1 m).filter (fun j => j * d ≤ m) = Icc 1 (m / d) := by
    ext j
    simp only [mem_filter, mem_Icc]
    rw [Nat.le_div_iff_mul_le (by omega)]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      have : j ≤ j * d := Nat.le_mul_of_pos_right j hd1
      omega
  rw [this, Nat.card_Icc]
  simp

/-- The triples `(a, d, j)` correspond to the triples `(m, d, j)` with `m < n` and `j * d ≤ m`. -/
private lemma card_apData (n : ℕ) :
    (apData n).card = ∑ m ∈ range n, ∑ k ∈ Icc 1 m, m / k := by
  simp only [← card_jdPairs]
  rw [← card_sigma]
  refine card_nbij' (fun t => (⟨t.1 + t.2.2 * t.2.1 - 1, (t.2.1, t.2.2)⟩ : Σ _ : ℕ, ℕ × ℕ))
    (fun x => (x.1 + 1 - x.2.2 * x.2.1, x.2.1, x.2.2)) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨a, d, j⟩ := t
    simp only [apData, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at ht
    obtain ⟨⟨⟨ha1, han⟩, ⟨hd1, hdn⟩, ⟨hj1, hjn⟩⟩, hle⟩ := ht
    have h1 : d ≤ j * d := Nat.le_mul_of_pos_left d hj1
    have h2 : j ≤ j * d := Nat.le_mul_of_pos_right j hd1
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_range, jdPairs, mem_filter, mem_product,
      mem_Icc]
    omega
  · intro x hx
    obtain ⟨m, d, j⟩ := x
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_range, jdPairs, mem_filter, mem_product,
      mem_Icc] at hx
    simp only [apData, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq]
    omega
  · intro t ht
    obtain ⟨a, d, j⟩ := t
    simp only [apData, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at ht
    simp only [Prod.mk.injEq, and_true]
    omega
  · intro x hx
    obtain ⟨m, d, j⟩ := x
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_range, jdPairs, mem_filter, mem_product,
      mem_Icc] at hx
    simp only
    have : m + 1 - j * d + j * d - 1 = m := by omega
    rw [this]

/-- **Counting arithmetic progressions in $\{1, \dots, n\}$.** For every natural number $n$,
the
number of subsets $S \subseteq \{1, \dots, n\}$ with $|S| \ge 2$ that are arithmetic progressions,
that is, $S = \{a, a + d, \dots, a + (|S| - 1)d\}$ for some natural numbers $a$ and $d \ge 1$,
equals $\sum_{m=0}^{n-1} D(m)$, where $D(m) = \sum_{k=1}^{m} \lfloor m/k \rfloor$ (A078567,
A006218).

Source: Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29
(2026), Article 26.1.8, Theorem 5 (`jis-2026-26.1.8-thm-5`).
The source states it for $n \ge 1$; the case $n = 0$, where both sides are $0$, is derived
here. -/
theorem ncard_arithProg_eq_sum_divisorSummatory (n : ℕ) :
    {S : Finset ℕ | S ⊆ Finset.Icc 1 n ∧ 2 ≤ S.card ∧
        ∃ a d : ℕ, 1 ≤ d ∧ (S : Set ℕ).IsAPOfLengthWith S.card a d}.ncard =
      ∑ m ∈ Finset.range n, ∑ k ∈ Finset.Icc 1 m, m / k := by
  have hset : {S : Finset ℕ | S ⊆ Finset.Icc 1 n ∧ 2 ≤ S.card ∧
        ∃ a d : ℕ, 1 ≤ d ∧ (S : Set ℕ).IsAPOfLengthWith S.card a d} =
      ↑((apData n).image apSet) := by
    ext S
    simp only [Set.mem_ofPred_eq, coe_image, Set.mem_image, mem_coe]
    rw [ap_iff]
  rw [hset, Set.ncard_coe_finset, card_image_of_injOn apSet_injOn, card_apData]

end

end MetaMathlibExt
