/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import MathlibExt.Combinatorics.Additive.MaxMinIndecomposability
public import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityLunarHoeffdingExtremalSetNcardLe
public import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityLunarLevelBound
import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityLunarLevelDecomposableSetNcardLe
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Shitov's theorem on Boolean lunar primes

We prove `MetaMathlibExt.shitov_boolean_prime_density`: among the Boolean polynomials of degree
exactly `n` with nonzero constant term, the proportion of base-`2` lunar primes tends to `1`.

A Boolean polynomial with nonzero constant term that is not a lunar prime factors as a max-min
product of two Boolean polynomials of degree at most `n`, each with at least two nonzero
coefficients, so it lies in the level-decomposable set `lunarLevelDecomposableSet 2 n`. With
`d = n ^ (3 / 4)`, Lemma 24 (`lunarHoeffdingExtremalSet_ncard_le`) bounds the Hoeffding
extremal part of that set, and Lemma 26 (`lunarLevelDecomposableSet_diff_ncard_le`) bounds the
rest. Both bounds are `o(2 ^ (n - 1))`, while there are at least `2 ^ (n - 1)` digit strings with
both end digits equal to one.

## References

* Benjamin Baily, Justine Dell, Henry L. Fleischmann, Faye Jackson, Ethan Pesikoff,
  Steven J. Miller and Luke Reifenberg, *Indecomposability Over the Max-Min Semiring*,
  Journal of Integer Sequences 28 (2025), Article 25.2.7, Theorem 10.
-/

namespace MetaMathlibExt

@[expose] public section

open Pointwise Filter Topology

section Helpers

/-- A nonzero coefficient of one factor pairs with the other factor's nonzero constant term. -/
private lemma factor_index_le {n : ℕ} {a : Fin (n + 1) → Fin 2} {G H : ℕ → ℕ}
    (hprod : ∀ i j, min (G i) (H j) ≤ digitSeq a (i + j)) (hH0 : H 0 ≠ 0) {i : ℕ}
    (hi : G i ≠ 0) : i ≤ n := by
  by_contra hin
  have h1 := hprod i 0
  rw [digitSeq_of_le a (show n + 1 ≤ i + 0 by omega)] at h1
  rcases min_choice (G i) (H 0) with h | h <;> rw [h] at h1 <;> omega

/-- A Boolean factor with nonzero constant term other than the unit has another nonzero
coefficient. -/
private lemma factor_exists_ne_zero {G : ℕ → ℕ} (hG : ∀ i, G i < 2) (hG0 : G 0 ≠ 0)
    (hne : G ≠ lunarUnit 2) : ∃ k, k ≠ 0 ∧ G k ≠ 0 := by
  by_contra hcon
  apply hne
  funext k
  by_cases hk : k = 0
  · subst hk
    have := hG 0
    simp only [lunarUnit, ite_true]
    omega
  · simp only [lunarUnit, hk, ite_false]
    by_contra h
    exact hcon ⟨k, hk, h⟩

/-- A Boolean factor supported in `[0, n]` with two nonzero coefficients is a digit string of
length `n + 1` with level count at least two. -/
private lemma factor_digits {n : ℕ} {G : ℕ → ℕ} (hG : ∀ i, G i < 2) (hG0 : G 0 ≠ 0)
    (hne : G ≠ lunarUnit 2) (hsupp : ∀ i, G i ≠ 0 → i ≤ n) :
    ∃ f : Fin (n + 1) → Fin 2, digitSeq f = G ∧ 2 ≤ lunarLevelCount 1 f := by
  obtain ⟨k, hk0, hk⟩ := factor_exists_ne_zero hG hG0 hne
  have hkn := hsupp k hk
  have hk1 := hG k
  have h01 := hG 0
  refine ⟨fun i => ⟨G i, hG i⟩, ?_, ?_⟩
  · funext i
    by_cases hi : i < n + 1
    · simp [digitSeq, hi]
    · rw [digitSeq_of_le _ (by omega)]
      by_contra hne
      have := hsupp i (Ne.symm hne)
      omega
  · unfold lunarLevelCount
    refine Finset.one_lt_card.mpr ⟨0, ?_, ⟨k, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero]
      omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro h
      have := congrArg Fin.val h
      simp only [Fin.val_zero] at this
      omega

/-- A Boolean digit string with nonzero constant term that is not a lunar prime is
level-decomposable. -/
private lemma mem_levelDecomposable {n : ℕ} {a : Fin (n + 1) → Fin 2}
    (h0 : digitSeq a 0 ≠ 0) (hp : ¬ IsLunarPrime 2 (digitSeq a)) :
    a ∈ lunarLevelDecomposableSet 2 n := by
  simp only [IsLunarPrime, not_forall] at hp
  obtain ⟨g, h, hg, hh, hgh, hne⟩ := hp
  rw [not_or] at hne
  have hprod : ∀ i j, min (g i) (h j) ≤ digitSeq a (i + j) := by
    intro i j
    rw [← hgh]
    unfold maxMinMul
    exact Finset.le_sup (s := Finset.antidiagonal (i + j)) (b := (i, j))
      (f := fun p : ℕ × ℕ => min (g p.1) (h p.2)) (Finset.mem_antidiagonal.mpr rfl)
  have hprod' : ∀ i j, min (h i) (g j) ≤ digitSeq a (i + j) := fun i j => by
    have := hprod j i
    rwa [min_comm, Nat.add_comm j i] at this
  have h00 : min (g 0) (h 0) ≠ 0 := by
    rw [← maxMinMul_zero, hgh]
    exact h0
  have hg0 : g 0 ≠ 0 := fun hz => h00 (by simp [hz])
  have hh0 : h 0 ≠ 0 := fun hz => h00 (by simp [hz])
  obtain ⟨f, hf, hfc⟩ := factor_digits hg hg0 hne.1 (fun i hi => factor_index_le hprod hh0 hi)
  obtain ⟨f', hf', hfc'⟩ :=
    factor_digits hh hh0 hne.2 (fun i hi => factor_index_le hprod' hg0 hi)
  refine ⟨f, f', ?_, ?_, ?_⟩
  · simpa using hfc
  · simpa using hfc'
  · rw [hf, hf']
    exact hgh

/-- At least `2 ^ m` binary digit strings of length `m + 2` have both end digits nonzero. -/
private lemma two_pow_le_ncard (m : ℕ) :
    (2 : ℝ) ^ m ≤ ({a : Fin (m + 1 + 1) → Fin 2 |
      digitSeq a (m + 1) ≠ 0 ∧ digitSeq a 0 ≠ 0}.ncard : ℝ) := by
  let φ : (Fin m → Fin 2) → (Fin (m + 1 + 1) → Fin 2) := fun c k =>
    if h : 1 ≤ k.val ∧ k.val ≤ m then c ⟨k.val - 1, by omega⟩ else 1
  have hinj : Function.Injective φ := by
    intro c c' hcc
    funext j
    have hj : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ m := ⟨by omega, j.isLt⟩
    have := congrFun hcc ⟨j.val + 1, by omega⟩
    simpa [φ, hj] using this
  have hsub : Set.range φ ⊆ {a : Fin (m + 1 + 1) → Fin 2 |
      digitSeq a (m + 1) ≠ 0 ∧ digitSeq a 0 ≠ 0} := by
    rintro _ ⟨c, rfl⟩
    constructor <;> simp [digitSeq, φ]
  have hcard := Set.ncard_le_ncard hsub
  rw [Set.ncard_range_of_injective hinj] at hcard
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] at hcard
  exact_mod_cast hcard

/-- The nonextremal level-decomposable bound with `d = t ^ 6` and `n = t ^ 8`. -/
private lemma decomposable_bound_le {n : ℕ} {t : ℝ} (ht : 100 ≤ t) (hn : t ^ 8 = n) :
    (n : ℝ) ^ (2 * t ^ 6 + 4) * (2 : ℝ) ^ (t ^ 6 / 2 - n / 3) * (2 : ℝ) ^ (n + 1) ≤
      (2 : ℝ) ^ n / 2 * (4 * Real.exp (-t)) := by
  have ht0 : 0 < t := by linarith
  have hkey : (n : ℝ) ^ (2 * t ^ 6 + 4) * (2 : ℝ) ^ (t ^ 6 / 2 - n / 3) ≤ Real.exp (-t) := by
    rw [← hn, Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by norm_num),
      ← Real.exp_add, Real.exp_le_exp, Real.log_pow]
    have hlog : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht0]
    have hl1 : ((8 : ℕ) : ℝ) * Real.log t * (2 * t ^ 6 + 4) ≤ 8 * t * (2 * t ^ 6 + 4) := by
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h5 : 1 ≤ t ^ 5 := one_le_pow₀ (by linarith)
    have h6 : t ≤ t ^ 6 := by nlinarith
    have h7 : 100 * t ^ 6 ≤ t ^ 7 := by nlinarith [pow_pos ht0 6]
    have h8 : 100 * t ^ 7 ≤ t ^ 8 := by nlinarith [pow_pos ht0 7]
    have hlog2 := Real.log_two_gt_d9
    have hneg : 0 ≤ t ^ 8 / 3 - t ^ 6 / 2 := by linarith
    have hl2 := mul_nonneg (sub_nonneg.mpr hlog2.le) hneg
    nlinarith
  calc (n : ℝ) ^ (2 * t ^ 6 + 4) * (2 : ℝ) ^ (t ^ 6 / 2 - n / 3) * (2 : ℝ) ^ (n + 1)
      = (2 : ℝ) ^ n / 2 * 4 * ((n : ℝ) ^ (2 * t ^ 6 + 4) * (2 : ℝ) ^ (t ^ 6 / 2 - n / 3)) := by
        rw [pow_succ]
        ring
    _ ≤ (2 : ℝ) ^ n / 2 * 4 * Real.exp (-t) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = _ := by ring

/-- The Hoeffding extremal bound with `d = t ^ 6` and `n = t ^ 8`. -/
private lemma extremal_bound_le {n : ℕ} {t C : ℝ} (hC : 0 < C) (ht : 100 ≤ t)
    (hn : t ^ 8 = n) :
    C * (n : ℝ) ^ 2 * Real.exp (-(t ^ 6) ^ 2 / (4 * (n + 2))) * (2 : ℝ) ^ n ≤
      (2 : ℝ) ^ n / 2 * (2 * C * (t ^ 16 * Real.exp (-t))) := by
  have ht0 : 0 < t := by linarith
  have hexp : Real.exp (-(t ^ 6) ^ 2 / (4 * (n + 2))) ≤ Real.exp (-t) := by
    rw [Real.exp_le_exp, ← hn, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have h2 : 1 ≤ t ^ 2 := one_le_pow₀ (by linarith)
    have h8 : 1 ≤ t ^ 8 := one_le_pow₀ (by linarith)
    have h3 : 12 ≤ t ^ 3 := by nlinarith
    have h9 : t ≤ t ^ 9 := by nlinarith
    have h12 : 12 * t ^ 9 ≤ (t ^ 6) ^ 2 := by
      have : (t ^ 6) ^ 2 = t ^ 3 * t ^ 9 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    nlinarith
  have hn2 : (n : ℝ) ^ 2 = t ^ 16 := by rw [← hn]; ring
  rw [hn2]
  calc C * t ^ 16 * Real.exp (-(t ^ 6) ^ 2 / (4 * (n + 2))) * (2 : ℝ) ^ n
      ≤ C * t ^ 16 * Real.exp (-t) * (2 : ℝ) ^ n := by
        gcongr
    _ = _ := by ring

end Helpers

/-- **Shitov's theorem: almost all Boolean polynomials with nonzero constant term are prime.**
For $n \in \mathbb{N}$, consider the Boolean polynomials of degree exactly $n$ with nonzero
constant term, that is, the base-$2$ lunar numbers given by digit strings
$(a_0, \dots, a_n) \in \{0, 1\}^{n+1}$ with $a_0 \ne 0$ and $a_n \ne 0$. The proportion of
these which are lunar primes in base $2$ tends to $1$ as $n \to \infty$.

Source: Baily, Dell, Fleischmann, Jackson, Pesikoff, Miller and Reifenberg, *Indecomposability
Over the Max-Min Semiring*, Journal of Integer Sequences 28 (2025), Article 25.2.7, Theorem 10
(`jis-2025-25.2.7-thm-10`), quoting Shitov (2014), Theorem 2.5. -/
public theorem shitov_boolean_prime_density :
    Tendsto (fun n : ℕ =>
      ({a : Fin (n + 1) → Fin 2 | digitSeq a n ≠ 0 ∧ digitSeq a 0 ≠ 0 ∧
          IsLunarPrime 2 (digitSeq a)}.ncard : ℝ) /
        ({a : Fin (n + 1) → Fin 2 | digitSeq a n ≠ 0 ∧ digitSeq a 0 ≠ 0}.ncard : ℝ))
      atTop (𝓝 1)
    := by
  obtain ⟨C, hC, hH⟩ := lunarHoeffdingExtremalSet_ncard_le (b := 2) le_rfl
  have hg : Tendsto (fun t : ℝ => 4 * Real.exp (-t) + 2 * C * (t ^ 16 * Real.exp (-t)))
      atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul 4).add
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 16).const_mul (2 * C))
    simp only [pow_zero, one_mul, mul_zero, add_zero] at h
    exact h
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 8)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlow := (tendsto_const_nhds (x := (1 : ℝ))).sub (hg.comp ht)
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [ht.eventually (eventually_ge_atTop 100), eventually_ge_atTop 1] with n htn hn
    set t := (n : ℝ) ^ ((1 : ℝ) / 8) with ht_def
    have hn8 : t ^ 8 = n := by
      rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    set S := {a : Fin (n + 1) → Fin 2 | digitSeq a n ≠ 0 ∧ digitSeq a 0 ≠ 0} with hS
    set P := {a : Fin (n + 1) → Fin 2 | digitSeq a n ≠ 0 ∧ digitSeq a 0 ≠ 0 ∧
      IsLunarPrime 2 (digitSeq a)} with hP
    set D := lunarLevelDecomposableSet 2 n
    set H := lunarHoeffdingExtremalSet 2 n (t ^ 6)
    have hPS : P ⊆ S := fun a ha => ⟨ha.1, ha.2.1⟩
    have hSPD : S \ P ⊆ (D \ H) ∪ H := by
      rintro a ⟨haS, haP⟩
      have hD : a ∈ D := mem_levelDecomposable haS.2 fun hp => haP ⟨haS.1, haS.2, hp⟩
      by_cases haH : a ∈ H
      · exact Or.inr haH
      · exact Or.inl ⟨hD, haH⟩
    have hcount : S.ncard ≤ P.ncard + ((D \ H).ncard + H.ncard) := by
      rw [← Set.ncard_sdiff_add_ncard_of_subset hPS, add_comm]
      exact Nat.add_le_add_left
        ((Set.ncard_le_ncard hSPD).trans (Set.ncard_union_le _ _)) _
    have hcountR : (S.ncard : ℝ) ≤ P.ncard + ((D \ H).ncard + H.ncard) := by
      exact_mod_cast hcount
    have hdec := lunarLevelDecomposableSet_diff_ncard_le (b := 2) le_rfl n
      (d := t ^ 6) (by positivity)
    simp only [Nat.cast_ofNat] at hdec
    have hext := hH n hn (t ^ 6) (by positivity)
    simp only [Nat.cast_ofNat] at hext
    have hdec' := hdec.trans (decomposable_bound_le htn hn8)
    have hext' := hext.trans (extremal_bound_le hC htn hn8)
    have hSlow : (2 : ℝ) ^ n / 2 ≤ S.ncard := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have := two_pow_le_ncard m
      rw [pow_succ]
      linarith
    have hSpos : (0 : ℝ) < S.ncard := lt_of_lt_of_le (by positivity) hSlow
    have hgnn : 0 ≤ 4 * Real.exp (-t) + 2 * C * (t ^ 16 * Real.exp (-t)) := by positivity
    rw [Function.comp_apply, le_div_iff₀ hSpos]
    have hmul := mul_le_mul_of_nonneg_right hSlow hgnn
    nlinarith
  · filter_upwards with n
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact Nat.cast_le.mpr (Set.ncard_le_ncard fun a ha => ⟨ha.1, ha.2.1⟩)


end

end MetaMathlibExt
