/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import MathlibExt.NumberTheory.SplitThueRecurrenceSplitThueRecurrenceRootsGrowth
import Mathlib.Algebra.Polynomial.Roots

/-!
# Asymptotics of the roots of a split Thue family

This module proves `MetaMathlibExt.splitThue_recurrence_roots_asymptotic`, Lemma 1 of
Tobias Hilgart, *On Split Families of Thue Equations with Linear Recurrence Sequences as
Factors*, INTEGERS 25 (2025), Article A35.

For large `n` the differences `G i n - G k n` (`i ≠ k`) are nonzero integers that grow
at least like `max (γ i) (γ k) ^ n`, or like `‖δ d‖ ^ n` for the pair `{d - 1, d}`. The
intermediate value theorem then gives a real root of `∏ (x - G k n) = 1` within `1 / 4` of each
`G i n`. These `d` distinct roots are all the complex roots of the degree-`d` polynomial. For an
admissible labelling, `α⁽ⁱ⁾ - G i n` is the inverse of `∏_{k ≠ i} (α⁽ⁱ⁾ - G k n)`, which gives the
error term.
-/

namespace MetaMathlibExt

open MetaMathlibExt.SplitThueRecurrence (pos_gamma_of_mem order_of_pair_eq gamma_ne_of_pair_ne
  max_gt_one_of_pair_ne tendsto_G_div_pow tendsto_pair_div_pow tendsto_delta_div_pow
  exp_lower_of_tendsto)

section Helpers

/-- The growth rate of `G i n - G k n`. -/
private noncomputable def pairBase (d : ℕ) (γ : ℕ → ℝ) (δ : ℕ → ℂ) (i k : ℕ) : ℝ :=
  if ({i, k} : Finset ℕ) = {d - 1, d} then ‖δ d‖ else max (γ i) (γ k)

/-- The rate `Γ i` of the error term. -/
private noncomputable def rateBase (d : ℕ) (γ : ℕ → ℝ) (δ : ℕ → ℂ) (i : ℕ) : ℝ :=
  if i ≤ d - 2 then γ i ^ (i - 1) * (∏ k ∈ Finset.Icc (i + 1) (d - 2), γ k) * γ d ^ 2
  else γ d ^ (d - 2) * ‖δ d‖

private theorem pair_ne_of_mem {d i k x : ℕ} (hx : x ∈ ({d - 1, d} : Finset ℕ))
    (hxi : x ≠ i) (hxk : x ≠ k) : ({i, k} : Finset ℕ) ≠ {d - 1, d} := by
  intro h
  rw [← h, Finset.mem_insert, Finset.mem_singleton] at hx
  omega

private theorem pair_ne_of_left {d i k : ℕ} (hi : i ≠ d - 1) (hi' : i ≠ d) :
    ({i, k} : Finset ℕ) ≠ {d - 1, d} := by
  intro h
  have hm : i ∈ ({d - 1, d} : Finset ℕ) := h ▸ Finset.mem_insert_self i {k}
  rw [Finset.mem_insert, Finset.mem_singleton] at hm
  omega

private theorem prod_pairBase {d : ℕ} {γ : ℕ → ℝ} {δ : ℕ → ℂ}
    (hmono : StrictMonoOn γ (Set.Icc 1 (d - 1))) (hγeq : γ (d - 1) = γ d) (hd : 3 ≤ d)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 d) :
    ∏ k ∈ (Finset.Icc 1 d).erase i, pairBase d γ δ i k = rateBase d γ δ i := by
  rw [Finset.mem_Icc] at hi
  have hd1 : d - 1 ∈ Set.Icc 1 (d - 1) := ⟨by omega, le_rfl⟩
  unfold rateBase
  by_cases hid : i ≤ d - 2
  · rw [ite_eq_left hid]
    have hi1 : i ∈ Set.Icc 1 (d - 1) := ⟨hi.1, by omega⟩
    have hbase : ∀ k, pairBase d γ δ i k = max (γ i) (γ k) := fun k => by
      unfold pairBase
      rw [ite_eq_right (pair_ne_of_left (by omega) (by omega))]
    have hset : (Finset.Icc 1 d).erase i =
        insert (d - 1) (insert d (Finset.Ico 1 i ∪ Finset.Icc (i + 1) (d - 2))) := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert, Finset.mem_union,
        Finset.mem_Ico]
      omega
    have hn1 : d - 1 ∉ insert d (Finset.Ico 1 i ∪ Finset.Icc (i + 1) (d - 2)) := by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]
      omega
    have hn2 : d ∉ Finset.Ico 1 i ∪ Finset.Icc (i + 1) (d - 2) := by
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.Ico 1 i) (Finset.Icc (i + 1) (d - 2)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_Ico, Finset.mem_Icc] at ha hb
      omega
    rw [hset, Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_union hdisj]
    have hlow : ∏ k ∈ Finset.Ico 1 i, pairBase d γ δ i k = γ i ^ (i - 1) := by
      rw [Finset.prod_congr rfl (g := fun _ => γ i), Finset.prod_const, Nat.card_Ico]
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [hbase]
      exact max_eq_left (hmono.monotoneOn ⟨hk.1, by omega⟩ hi1 (by omega))
    have hhigh : ∏ k ∈ Finset.Icc (i + 1) (d - 2), pairBase d γ δ i k =
        ∏ k ∈ Finset.Icc (i + 1) (d - 2), γ k := by
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      rw [hbase]
      exact max_eq_right (hmono.monotoneOn hi1 ⟨by omega, by omega⟩ (by omega))
    have hA : pairBase d γ δ i (d - 1) = γ d := by
      rw [hbase, max_eq_right (hmono.monotoneOn hi1 hd1 (by omega)), hγeq]
    have hB : pairBase d γ δ i d = γ d := by
      rw [hbase, ← hγeq, max_eq_right (hmono.monotoneOn hi1 hd1 (by omega))]
    rw [hlow, hhigh, hA, hB]
    ring
  · rw [ite_eq_right hid]
    have hn : ∀ x, x = d - 1 ∨ x = d → x ∉ Finset.Icc 1 (d - 2) := by
      intro x hx
      simp only [Finset.mem_Icc]
      omega
    have hcard : (Finset.Icc 1 (d - 2)).card = d - 2 := by
      rw [Nat.card_Icc]
      omega
    have hlow : ∀ k ∈ Finset.Icc 1 (d - 2), γ k ≤ γ d := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [← hγeq]
      exact hmono.monotoneOn ⟨hk.1, by omega⟩ hd1 (by omega)
    rcases (by omega : i = d - 1 ∨ i = d) with h | h
    · have hset : (Finset.Icc 1 d).erase i = insert d (Finset.Icc 1 (d - 2)) := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hset, Finset.prod_insert (hn d (Or.inr rfl)), Finset.prod_congr rfl (g := fun _ => γ d),
        Finset.prod_const, hcard]
      · unfold pairBase
        rw [h, ite_eq_left rfl]
        ring
      · intro k hk
        have hk' := Finset.mem_Icc.mp hk
        unfold pairBase
        rw [ite_eq_right (pair_ne_of_mem (x := d) (by simp) (by omega) (by omega)), h,
          hγeq, max_eq_left (hlow k hk)]
    · have hset : (Finset.Icc 1 d).erase i = insert (d - 1) (Finset.Icc 1 (d - 2)) := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hset, Finset.prod_insert (hn (d - 1) (Or.inl rfl)),
        Finset.prod_congr rfl (g := fun _ => γ d), Finset.prod_const, hcard]
      · unfold pairBase
        rw [h, ite_eq_left (Finset.pair_comm _ _)]
        ring
      · intro k hk
        have hk' := Finset.mem_Icc.mp hk
        unfold pairBase
        rw [ite_eq_right (pair_ne_of_mem (x := d - 1) (by simp) (by omega) (by omega)), h,
          max_eq_left (hlow k hk)]

private theorem one_lt_prod_of {s : Finset ℕ} {f : ℕ → ℝ} {a : ℕ} (ha : a ∈ s)
    (h1 : ∀ k ∈ s, 1 ≤ f k) (hlt : 1 < f a) : 1 < ∏ k ∈ s, f k := by
  rw [← Finset.mul_prod_erase s f ha]
  have h : 1 ≤ ∏ k ∈ s.erase a, f k :=
    Finset.one_le_prod₀ fun k hk => h1 k (Finset.mem_of_mem_erase hk)
  nlinarith

private theorem uniform_lower {ι : Type*} (s : Finset ι) (P Q : ι → ℕ → ℝ)
    (hP : ∀ x ∈ s, ∀ n, 0 ≤ P x n)
    (h : ∀ x ∈ s, ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N, c * P x n ≤ Q x n) :
    ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ s, c * P x n ≤ Q x n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, 0, fun _ _ x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s _ ih =>
    obtain ⟨c1, hc1, N1, h1⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨c2, hc2, N2, h2⟩ := ih (fun x hx => hP x (Finset.mem_insert_of_mem hx))
      (fun x hx => h x (Finset.mem_insert_of_mem hx))
    refine ⟨min c1 c2, lt_min hc1 hc2, max N1 N2, fun n hn x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · calc min c1 c2 * P x n ≤ c1 * P x n :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (hP x hx n)
        _ ≤ Q x n := h1 n (le_of_max_le_left hn)
    · calc min c1 c2 * P x n ≤ c2 * P x n :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (hP x hx n)
        _ ≤ Q x n := h2 n (le_of_max_le_right hn) x hx'

private theorem pair_lower {d : ℕ} {G : ℕ → ℕ → ℤ} {γ : ℕ → ℝ} {δ : ℕ → ℂ}
    (hF : IsSplitThueRecurrenceFamily d G γ δ) (hγ₁ : 0 < γ 1) :
    (∀ i ∈ Finset.Icc 1 d, ∀ k ∈ Finset.Icc 1 d, i ≠ k → 1 ≤ pairBase d γ δ i k) ∧
    (∀ i ∈ Finset.Icc 1 d, 1 < rateBase d γ δ i) ∧
    (∀ i ∈ Finset.Icc 1 d,
      ∏ k ∈ (Finset.Icc 1 d).erase i, pairBase d γ δ i k = rateBase d γ δ i) ∧
    ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ Finset.Icc 1 d, ∀ k ∈ Finset.Icc 1 d, i ≠ k →
      c * pairBase d γ δ i k ^ n ≤ |(G i n : ℝ) - G k n| := by
  obtain ⟨hd3, R, c, hG, hdom, -, hmono, hγeq, hceq, hδ, hδlt, -, -⟩ := hF
  have hpos : ∀ i ∈ Finset.Icc 1 d, 0 < γ i :=
    fun i hi => pos_gamma_of_mem hγ₁ hmono hγeq hd3 hi
  have hγ1 : ∀ i ∈ Finset.Icc 1 d, 1 ≤ γ i := by
    intro i hi
    have htend := tendsto_G_div_pow hG hdom hi (hpos i hi)
    have hu : ((γ i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos i hi).ne'
    have hL : c i ((γ i : ℝ) : ℂ) ≠ 0 := (hG i hi).1 _ (hdom i hi).1
    have hb := (exp_lower_of_tendsto hu hL htend).2
    rwa [Complex.norm_of_nonneg (hpos i hi).le] at hb
  obtain ⟨Lδ, hLδ0, htendδ⟩ := tendsto_delta_div_pow hG hdom hd3 hγeq hceq hδ hδlt
  have hBpos : (0 : ℝ) < ‖δ d‖ := lt_of_le_of_lt (norm_nonneg _) hδlt
  have huδ : δ d ≠ 0 := norm_pos_iff.mp hBpos
  obtain ⟨⟨Nδ, hNδ⟩, hBge⟩ := exp_lower_of_tendsto huδ hLδ0 htendδ
  have hbase1 : ∀ i ∈ Finset.Icc 1 d, ∀ k ∈ Finset.Icc 1 d, i ≠ k →
      1 ≤ pairBase d γ δ i k := by
    intro i hi k _ _
    unfold pairBase
    split_ifs
    · exact hBge
    · exact le_max_of_le_left (hγ1 i hi)
  have hrate : ∀ i ∈ Finset.Icc 1 d,
      ∏ k ∈ (Finset.Icc 1 d).erase i, pairBase d γ δ i k = rateBase d γ δ i :=
    fun i hi => prod_pairBase hmono hγeq hd3 hi
  have hrate1 : ∀ i ∈ Finset.Icc 1 d, 1 < rateBase d γ δ i := by
    intro i hi
    rw [← hrate i hi]
    have hi' := Finset.mem_Icc.mp hi
    obtain ⟨k0, hk0, hk0i, h1⟩ : ∃ k0 ∈ Finset.Icc 1 d, k0 ≠ i ∧ (k0 = 1 ∨ i = 1) := by
      by_cases h : i = 1
      · exact ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, Or.inr h⟩
      · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega, Or.inl rfl⟩
    have hpair : ({i, k0} : Finset ℕ) ≠ {d - 1, d} := by
      rcases h1 with h1 | h1
      · intro h
        exact pair_ne_of_left (k := i) (d := d) (i := k0) (by omega) (by omega)
          (by rw [Finset.pair_comm]; exact h)
      · exact pair_ne_of_left (by omega) (by omega)
    have hlt : 1 < pairBase d γ δ i k0 := by
      unfold pairBase
      rw [ite_eq_right hpair]
      exact max_gt_one_of_pair_ne hmono hγeq hd3 hγ1 hi hk0 (Ne.symm hk0i) hpair
    exact one_lt_prod_of (Finset.mem_erase.mpr ⟨hk0i, hk0⟩)
      (fun k hk => hbase1 i hi k (Finset.mem_of_mem_erase hk)
        (Finset.ne_of_mem_erase hk).symm) hlt
  have hper : ∀ p ∈ (Finset.Icc 1 d ×ˢ Finset.Icc 1 d).filter (fun p => p.1 ≠ p.2),
      ∃ cc > 0, ∃ N : ℕ, ∀ n ≥ N,
        cc * pairBase d γ δ p.1 p.2 ^ n ≤ |(G p.1 n : ℝ) - G p.2 n| := by
    rintro ⟨i, k⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hi, hk⟩, hik⟩ := hp
    dsimp only
    by_cases hc : ({i, k} : Finset ℕ) = {d - 1, d}
    · unfold pairBase
      rw [ite_eq_left hc]
      have hLpos : (0 : ℝ) < ‖Lδ‖ := norm_pos_iff.mpr hLδ0
      refine ⟨‖Lδ‖ / 2, by linarith, Nδ, fun n hn => ?_⟩
      have hb := (hNδ n hn).1
      rw [Int.cast_sub] at hb
      rcases order_of_pair_eq hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        exact hb
      · rw [h1, h2, abs_sub_comm]
        exact hb
    · unfold pairBase
      rw [ite_eq_right hc]
      have hγne := gamma_ne_of_pair_ne hmono hγeq hd3 hi hk hik hc
      obtain ⟨L, hL0, htend⟩ :=
        tendsto_pair_div_pow hG hdom hi hk (hpos i hi) (hpos k hk) hγne
      have hM0 : 0 < max (γ i) (γ k) := lt_max_iff.mpr (Or.inl (hpos i hi))
      have hu : ((max (γ i) (γ k) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM0.ne'
      obtain ⟨⟨N, hN⟩, -⟩ := exp_lower_of_tendsto hu hL0 htend
      have hLpos : (0 : ℝ) < ‖L‖ := norm_pos_iff.mpr hL0
      refine ⟨‖L‖ / 2, by linarith, N, fun n hn => ?_⟩
      have hb := (hN n hn).1
      rw [Complex.norm_of_nonneg hM0.le, Int.cast_sub] at hb
      exact hb
  obtain ⟨cu, hcu, Nu, hNu⟩ := uniform_lower _
    (fun (p : ℕ × ℕ) (n : ℕ) => pairBase d γ δ p.1 p.2 ^ n)
    (fun (p : ℕ × ℕ) (n : ℕ) => |(G p.1 n : ℝ) - G p.2 n|) (fun p hp n => by
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact pow_nonneg (le_trans zero_le_one (hbase1 _ hp.1.1 _ hp.1.2 hp.2)) n) hper
  refine ⟨hbase1, hrate1, hrate, cu, hcu, Nu, fun n hn i hi k hk hik => ?_⟩
  exact hNu n hn (i, k) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hk⟩, hik⟩)

private theorem exists_root_near (s : Finset ℕ) (D : ℕ → ℝ) (hD : ∀ k ∈ s, 1 ≤ |D k|)
    (hP : 4 * 2 ^ s.card ≤ |∏ k ∈ s, D k|) :
    ∃ t : ℝ, |t| ≤ 1 / 4 ∧ t * ∏ k ∈ s, (t + D k) = 1 := by
  have hDne : ∀ k ∈ s, D k ≠ 0 := fun k hk h => by
    have h1 := hD k hk
    rw [h, abs_zero] at h1
    linarith
  have hfac : ∀ t : ℝ, ∏ k ∈ s, (t + D k) = (∏ k ∈ s, D k) * ∏ k ∈ s, (1 + t / D k) := by
    intro t
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    have h := hDne k hk
    field_simp
    ring
  have hlow : ∀ t : ℝ, |t| ≤ 1 / 4 → (1 / 2 : ℝ) ^ s.card ≤ ∏ k ∈ s, (1 + t / D k) := by
    intro t ht
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun k hk => ?_
    have h2 : |t / D k| ≤ 1 / 4 := by
      rw [abs_div]
      exact (div_le_self (abs_nonneg t) (hD k hk)).trans ht
    have h3 := (abs_le.mp h2).1
    linarith
  have hPne : (∏ k ∈ s, D k) ≠ 0 := Finset.prod_ne_zero_iff.mpr hDne
  obtain ⟨t₀, ht₀abs, ht₀P⟩ : ∃ t₀ : ℝ, |t₀| = 1 / 4 ∧
      t₀ * ∏ k ∈ s, D k = |∏ k ∈ s, D k| / 4 := by
    rcases lt_or_gt_of_ne hPne with h | h
    · refine ⟨-(1 / 4), ?_, ?_⟩
      · rw [abs_neg, abs_of_pos (by norm_num)]
      · rw [abs_of_neg h]
        ring
    · refine ⟨1 / 4, abs_of_pos (by norm_num), ?_⟩
      rw [abs_of_pos h]
      ring
  have hcont : Continuous (fun t : ℝ => t * ∏ k ∈ s, (t + D k)) :=
    continuous_id.mul (continuous_finsetProd _ fun _ _ => continuous_id.add continuous_const)
  have hgt : 1 ≤ t₀ * ∏ k ∈ s, (t₀ + D k) := by
    have hl := hlow t₀ ht₀abs.le
    rw [hfac, ← mul_assoc, ht₀P]
    have hpow : (2 : ℝ) ^ s.card * (1 / 2) ^ s.card = 1 := by
      rw [← mul_pow]
      norm_num
    have h2 : (0 : ℝ) ≤ (1 / 2) ^ s.card := by positivity
    have h3 : (2 : ℝ) ^ s.card ≤ |∏ k ∈ s, D k| / 4 := by linarith
    calc (1 : ℝ) = 2 ^ s.card * (1 / 2) ^ s.card := hpow.symm
      _ ≤ |∏ k ∈ s, D k| / 4 * ∏ k ∈ s, (1 + t₀ / D k) :=
          mul_le_mul h3 hl h2 (by positivity)
  have hmem : (1 : ℝ) ∈ Set.uIcc ((fun t : ℝ => t * ∏ k ∈ s, (t + D k)) 0)
      ((fun t : ℝ => t * ∏ k ∈ s, (t + D k)) t₀) := by
    simp only [zero_mul]
    exact Set.mem_uIcc.mpr (Or.inl ⟨zero_le_one, hgt⟩)
  obtain ⟨t, ht, hft⟩ := intermediate_value_uIcc hcont.continuousOn hmem
  refine ⟨t, ?_, hft⟩
  have hb := abs_le.mp ht₀abs.le
  rw [abs_le]
  rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor <;> linarith
  · constructor <;> linarith

private theorem abs_prod_one_add_sub_one_le {ι : Type*} (s : Finset ι)
    (u : ι → ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hu : ∀ k ∈ s, |u k| ≤ ε) :
    |∏ k ∈ s, (1 + u k) - 1| ≤ 4 ^ s.card * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hε0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hua := hu a (Finset.mem_insert_self a s)
    have ihs := ih (fun k hk => hu k (Finset.mem_insert_of_mem hk))
    have h4 : (1 : ℝ) ≤ 4 ^ s.card := one_le_pow₀ (by norm_num)
    have hP : |∏ k ∈ s, (1 + u k)| ≤ 1 + 4 ^ s.card * ε := by
      have h := abs_sub_abs_le_abs_sub (∏ k ∈ s, (1 + u k)) 1
      rw [abs_one] at h
      linarith
    have e : (1 + u a) * ∏ k ∈ s, (1 + u k) - 1
        = (∏ k ∈ s, (1 + u k) - 1) + u a * ∏ k ∈ s, (1 + u k) := by ring
    have hmul : |u a| * |∏ k ∈ s, (1 + u k)| ≤ ε * (1 + 4 ^ s.card * ε) :=
      mul_le_mul hua hP (abs_nonneg _) hε0
    have a1 : ε ≤ 4 ^ s.card * ε := le_mul_of_one_le_left hε0 h4
    have a2 : 4 ^ s.card * ε * ε ≤ 4 ^ s.card * ε :=
      mul_le_of_le_one_right (by positivity) hε1
    rw [e, pow_succ]
    calc |(∏ k ∈ s, (1 + u k) - 1) + u a * ∏ k ∈ s, (1 + u k)|
        ≤ |∏ k ∈ s, (1 + u k) - 1| + |u a| * |∏ k ∈ s, (1 + u k)| := by
          rw [← abs_mul]
          exact abs_add_le _ _
      _ ≤ 4 ^ s.card * 4 * ε := by nlinarith

private theorem offset_bound (s : Finset ℕ) (D : ℕ → ℝ) (x : ℝ) (hD : ∀ k ∈ s, 1 ≤ |D k|)
    (hx : |x| < 1 / 2) (hprod : x * ∏ k ∈ s, (x + D k) = 1) :
    |x * ∏ k ∈ s, D k - 1| ≤ 4 ^ s.card * 2 * (2 ^ s.card / ∏ k ∈ s, |D k|) := by
  have hA : ∀ k ∈ s, |D k| / 2 ≤ |x + D k| := by
    intro k hk
    have h1 := hD k hk
    have h2 := abs_sub_abs_le_abs_sub (D k) (-x)
    rw [abs_neg, sub_neg_eq_add, add_comm] at h2
    linarith
  have hAne : ∀ k ∈ s, x + D k ≠ 0 := fun k hk h => by
    have h1 := hA k hk
    have h2 := hD k hk
    rw [h, abs_zero] at h1
    linarith
  have hu : ∀ k ∈ s, |-x / (x + D k)| ≤ 2 * |x| := by
    intro k hk
    rw [abs_div, abs_neg, div_le_iff₀ (abs_pos.mpr (hAne k hk))]
    have h1 := hA k hk
    have h2 := hD k hk
    nlinarith [abs_nonneg x]
  have heq : x * ∏ k ∈ s, D k = ∏ k ∈ s, (1 + -x / (x + D k)) := by
    have h1 : (∏ k ∈ s, (1 + -x / (x + D k))) * ∏ k ∈ s, (x + D k) = ∏ k ∈ s, D k := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k hk => ?_
      have h := hAne k hk
      field_simp
      ring
    linear_combination (-x) * h1 + (∏ k ∈ s, (1 + -x / (x + D k))) * hprod
  have hbound := abs_prod_one_add_sub_one_le s (fun k => -x / (x + D k))
    (by positivity) (by linarith) hu
  rw [heq]
  refine hbound.trans ?_
  have hPD : 0 < ∏ k ∈ s, |D k| := Finset.prod_pos fun k hk => by linarith [hD k hk]
  have hlowA : (∏ k ∈ s, |D k|) / 2 ^ s.card ≤ ∏ k ∈ s, |x + D k| := by
    rw [← Finset.prod_const, ← Finset.prod_div_distrib]
    exact Finset.prod_le_prod₀ (fun k _ => by positivity) hA
  have habs : |x| * ∏ k ∈ s, |x + D k| = 1 := by
    rw [← Finset.abs_prod, ← abs_mul, hprod, abs_one]
  have hpos' : 0 < (∏ k ∈ s, |D k|) / 2 ^ s.card := by positivity
  have hne : ∏ k ∈ s, |x + D k| ≠ 0 := fun h => by
    rw [h, mul_zero] at habs
    exact zero_ne_one habs
  have hxe : |x| = 1 / ∏ k ∈ s, |x + D k| := by
    rw [eq_div_iff hne]
    exact habs
  have hxle : |x| ≤ 2 ^ s.card / ∏ k ∈ s, |D k| := by
    rw [hxe]
    calc 1 / ∏ k ∈ s, |x + D k| ≤ 1 / ((∏ k ∈ s, |D k|) / 2 ^ s.card) :=
          one_div_le_one_div_of_le hpos' hlowA
      _ = 2 ^ s.card / ∏ k ∈ s, |D k| := by rw [one_div_div]
  calc 4 ^ s.card * (2 * |x|) = 4 ^ s.card * 2 * |x| := by ring
    _ ≤ 4 ^ s.card * 2 * (2 ^ s.card / ∏ k ∈ s, |D k|) :=
        mul_le_mul_of_nonneg_left hxle (by positivity)

end Helpers

@[expose] public section

/-- **Asymptotics of the roots of a split Thue family.** Let $(d, G, \gamma, \delta)$ be a split
Thue recurrence family with $\gamma_1 > 0$. Call reals $\alpha_i(n)$ ($i, n \in \mathbb{N}$)
an admissible labelling if there is $N$ such that for all $n \ge N$ and $1 \le i \le d$,
$\prod_{k=1}^{d} (\alpha_i(n) - G_k(n)) = 1$ and $|\alpha_i(n) - G_i(n)| < 1/2$. Then, first,
there is $N$ such that for all $n \ge N$ every $z \in \mathbb{C}$ with
$\prod_{k=1}^{d} (z - G_k(n)) = 1$ is real; second, an admissible labelling exists; third, for
every admissible labelling $\alpha$ and every $1 \le i \le d$ there are $C \in \mathbb{R}$ and
$N$ such that for all $n \ge N$
$$|(\alpha_i(n) - G_i(n)) \prod_{k \ne i} (G_i(n) - G_k(n)) - 1| \le C \Gamma_i^{-n},$$
where the product is over $1 \le k \le d$ with $k \ne i$, and
$\Gamma_i = \gamma_i^{i-1} (\prod_{k=i+1}^{d-2} \gamma_k) \gamma_d^2$ if $i \le d - 2$ and
$\Gamma_i = \gamma_d^{d-2} |\delta_d|$ otherwise.

Source: Tobias Hilgart, *On Split Families of Thue Equations with Linear Recurrence Sequences as
Factors*, INTEGERS 25 (2025), Article A35, Lemma 1 (`integers-2025-A35-lem-1`). The `O`-term is
written as
`|(α⁽ⁱ⁾ - G i n) * ∏_{k ≠ i} (G i n - G k n) - 1| ≤ C * γ_ε⁻ⁿ`; `δ d` enters through its
modulus. -/
public theorem splitThue_recurrence_roots_asymptotic {d : ℕ} {G : ℕ → ℕ → ℤ}
    {γ : ℕ → ℝ} {δ : ℕ → ℂ} (hF : IsSplitThueRecurrenceFamily d G γ δ)
    (hγ₁ : 0 < γ 1) :
    (∃ N : ℕ, ∀ n ≥ N, ∀ z : ℂ, ∏ k ∈ Finset.Icc 1 d, (z - G k n) = 1 → z.im = 0) ∧
    (∃ α : ℕ → ℕ → ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ Finset.Icc 1 d,
      ∏ k ∈ Finset.Icc 1 d, (α n i - G k n) = 1 ∧ |α n i - G i n| < 1 / 2) ∧
    ∀ α : ℕ → ℕ → ℝ, (∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ Finset.Icc 1 d,
      ∏ k ∈ Finset.Icc 1 d, (α n i - G k n) = 1 ∧ |α n i - G i n| < 1 / 2) →
      ∀ i ∈ Finset.Icc 1 d, ∃ (C : ℝ) (N : ℕ), ∀ n ≥ N,
        |(α n i - G i n) * ∏ k ∈ (Finset.Icc 1 d).erase i, ((G i n : ℝ) - G k n) - 1| ≤
          C * ((if i ≤ d - 2 then γ i ^ (i - 1) * (∏ k ∈ Finset.Icc (i + 1) (d - 2), γ k) *
            γ d ^ 2 else γ d ^ (d - 2) * ‖δ d‖)⁻¹) ^ n
    := by
  have hd3 : 3 ≤ d := hF.1
  obtain ⟨hbase1, hrate1, hrate, c, hc, N, hN⟩ := pair_lower hF hγ₁
  have hcard : ∀ i ∈ Finset.Icc 1 d, ((Finset.Icc 1 d).erase i).card = d - 1 := by
    intro i hi
    rw [Finset.card_erase_of_mem hi, Nat.card_Icc]
    omega
  have hDge : ∀ n ≥ N, ∀ i ∈ Finset.Icc 1 d, ∀ k ∈ Finset.Icc 1 d, i ≠ k →
      1 ≤ |(G i n : ℝ) - G k n| := by
    intro n hn i hi k hk hik
    have h1 := hN n hn i hi k hk hik
    have h2 : 0 < c * pairBase d γ δ i k ^ n :=
      mul_pos hc (pow_pos (by linarith [hbase1 i hi k hk hik]) n)
    have hne : G i n - G k n ≠ 0 := fun h => by
      have h0 : ((G i n : ℝ) - G k n) = 0 := by rw [← Int.cast_sub, h, Int.cast_zero]
      rw [h0, abs_zero] at h1
      linarith
    have h3 := Int.one_le_abs hne
    rw [← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast h3
  have hprodlow : ∀ n ≥ N, ∀ i ∈ Finset.Icc 1 d,
      c ^ (d - 1) * rateBase d γ δ i ^ n ≤
        ∏ k ∈ (Finset.Icc 1 d).erase i, |(G i n : ℝ) - G k n| := by
    intro n hn i hi
    rw [← hrate i hi, ← Finset.prod_pow, ← hcard i hi, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun k hk => ?_) (fun k hk => hN n hn i hi k
      (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm)
    exact mul_nonneg hc.le (pow_nonneg (le_trans zero_le_one (hbase1 i hi k
      (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm)) n)
  have hlarge : ∀ᶠ n in Filter.atTop, ∀ i ∈ Finset.Icc 1 d,
      4 * 2 ^ (d - 1) ≤ c ^ (d - 1) * rateBase d γ δ i ^ n :=
    (Filter.eventually_all_finset _).mpr fun i hi =>
      ((tendsto_pow_atTop_atTop_of_one_lt (hrate1 i hi)).const_mul_atTop
        (pow_pos hc _)).eventually_ge_atTop _
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hlarge
  have hroot : ∀ n ≥ max N N2, ∀ i ∈ Finset.Icc 1 d, ∃ y : ℝ,
      ∏ k ∈ Finset.Icc 1 d, (y - G k n) = 1 ∧ |y - G i n| ≤ 1 / 4 := by
    intro n hn i hi
    have hn1 : N ≤ n := le_of_max_le_left hn
    have hn2 : N2 ≤ n := le_of_max_le_right hn
    obtain ⟨t, ht, hprod⟩ := exists_root_near ((Finset.Icc 1 d).erase i)
      (fun k => (G i n : ℝ) - G k n)
      (fun k hk => hDge n hn1 i hi k (Finset.mem_of_mem_erase hk)
        (Finset.ne_of_mem_erase hk).symm)
      (by
        rw [hcard i hi, Finset.abs_prod]
        exact (hN2 n hn2 i hi).trans (hprodlow n hn1 i hi))
    refine ⟨(G i n : ℝ) + t, ?_, by simpa using ht⟩
    calc ∏ k ∈ Finset.Icc 1 d, ((G i n : ℝ) + t - G k n)
        = t * ∏ k ∈ (Finset.Icc 1 d).erase i, (t + ((G i n : ℝ) - G k n)) := by
          rw [← Finset.mul_prod_erase _ _ hi]
          congr 1
          · ring
          · exact Finset.prod_congr rfl fun k _ => by ring
      _ = 1 := hprod
  refine ⟨⟨max N N2, fun n hn z hz => ?_⟩,
    ⟨fun n i => Classical.epsilon (fun y : ℝ =>
      ∏ k ∈ Finset.Icc 1 d, (y - G k n) = 1 ∧ |y - G i n| ≤ 1 / 4), max N N2,
      fun n hn i hi => ?_⟩, ?_⟩
  · -- every complex root is real
    have hn1 : N ≤ n := le_of_max_le_left hn
    choose! y hy1 hy2 using hroot n hn
    have hinj : Set.InjOn (fun i => ((y i : ℝ) : ℂ)) (Finset.Icc 1 d : Set ℕ) := by
      intro i hi j hj hij
      simp only [Complex.ofReal_inj] at hij
      by_contra hne
      have h1 := hDge n hn1 i (Finset.mem_coe.mp hi) j (Finset.mem_coe.mp hj) hne
      have h2 := hy2 i (Finset.mem_coe.mp hi)
      have h3 := hy2 j (Finset.mem_coe.mp hj)
      rw [hij] at h2
      have h4 := abs_sub_le (G i n : ℝ) (y j) (G j n)
      rw [abs_sub_comm (G i n : ℝ) (y j)] at h4
      linarith
    let p : Polynomial ℂ :=
      ∏ k ∈ Finset.Icc 1 d, (Polynomial.X - Polynomial.C ((G k n : ℤ) : ℂ)) - 1
    have hq : (∏ k ∈ Finset.Icc 1 d,
        (Polynomial.X - Polynomial.C ((G k n : ℤ) : ℂ))).natDegree = d := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
        Nat.card_Icc]
      omega
    have hpdeg : p.natDegree = d := by
      have hlt : (1 : Polynomial ℂ).natDegree < (∏ k ∈ Finset.Icc 1 d,
          (Polynomial.X - Polynomial.C ((G k n : ℤ) : ℂ))).natDegree := by
        rw [hq, Polynomial.natDegree_one]
        omega
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hq]
    have hp0 : p ≠ 0 := fun h => by
      rw [h, Polynomial.natDegree_zero] at hpdeg
      omega
    have heval : ∀ w : ℂ, p.eval w = ∏ k ∈ Finset.Icc 1 d, (w - G k n) - 1 := by
      intro w
      simp [p, Polynomial.eval_prod]
    have hS : ((Finset.Icc 1 d).image fun i => ((y i : ℝ) : ℂ)).val ≤ p.roots := by
      refine (Multiset.le_iff_subset (Finset.nodup _)).mpr fun w hw => ?_
      rw [Finset.mem_val, Finset.mem_image] at hw
      obtain ⟨i, hi, rfl⟩ := hw
      rw [Polynomial.mem_roots hp0, Polynomial.IsRoot, heval, sub_eq_zero]
      exact_mod_cast hy1 i hi
    have hcardS : Multiset.card
        ((Finset.Icc 1 d).image fun i => ((y i : ℝ) : ℂ)).val = d := by
      rw [Finset.card_val, Finset.card_image_of_injOn hinj, Nat.card_Icc]
      omega
    have hroots := Multiset.eq_of_le_of_card_le hS (by
      rw [hcardS, ← hpdeg]
      exact Polynomial.card_roots' p)
    have hz' : z ∈ p.roots := by
      rw [Polynomial.mem_roots hp0, Polynomial.IsRoot, heval, hz, sub_self]
    rw [← hroots, Finset.mem_val, Finset.mem_image] at hz'
    obtain ⟨i, -, rfl⟩ := hz'
    exact Complex.ofReal_im _
  · -- an admissible labelling exists
    have h := Classical.epsilon_spec (hroot n hn i hi)
    exact ⟨h.1, lt_of_le_of_lt h.2 (by norm_num)⟩
  · -- the error term
    rintro α ⟨Nα, hNα⟩ i hi
    refine ⟨4 ^ (d - 1) * 2 * (2 ^ (d - 1) / c ^ (d - 1)), max Nα N, fun n hn => ?_⟩
    have hn1 : Nα ≤ n := le_of_max_le_left hn
    have hn2 : N ≤ n := le_of_max_le_right hn
    obtain ⟨hprodα, hoff⟩ := hNα n hn1 i hi
    have hsplit : (α n i - G i n) * ∏ k ∈ (Finset.Icc 1 d).erase i,
        ((α n i - G i n) + ((G i n : ℝ) - G k n)) = 1 := by
      refine Eq.trans ?_ hprodα
      rw [← Finset.mul_prod_erase _ _ hi]
      congr 1
      exact Finset.prod_congr rfl fun k _ => by ring
    have hbound := offset_bound _ (fun k => (G i n : ℝ) - G k n) (α n i - G i n)
      (fun k hk => hDge n hn2 i hi k (Finset.mem_of_mem_erase hk)
        (Finset.ne_of_mem_erase hk).symm) hoff hsplit
    rw [hcard i hi] at hbound
    refine hbound.trans ?_
    change _ ≤ _ * ((rateBase d γ δ i)⁻¹) ^ n
    have hrpos : 0 < rateBase d γ δ i := by linarith [hrate1 i hi]
    have hlow := hprodlow n hn2 i hi
    have key : 2 ^ (d - 1) / ∏ k ∈ (Finset.Icc 1 d).erase i, |(G i n : ℝ) - G k n| ≤
        2 ^ (d - 1) / c ^ (d - 1) * ((rateBase d γ δ i)⁻¹) ^ n := by
      rw [inv_pow, ← div_eq_mul_inv, div_div]
      exact div_le_div_of_nonneg_left (by positivity)
        (mul_pos (pow_pos hc _) (pow_pos hrpos _)) hlow
    calc 4 ^ (d - 1) * 2 *
          (2 ^ (d - 1) / ∏ k ∈ (Finset.Icc 1 d).erase i, |(G i n : ℝ) - G k n|)
        ≤ 4 ^ (d - 1) * 2 * (2 ^ (d - 1) / c ^ (d - 1) * ((rateBase d γ δ i)⁻¹) ^ n) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 4 ^ (d - 1) * 2 * (2 ^ (d - 1) / c ^ (d - 1)) * ((rateBase d γ δ i)⁻¹) ^ n := by
          ring

end

end MetaMathlibExt
