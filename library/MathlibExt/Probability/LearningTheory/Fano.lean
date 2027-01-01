/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import MathlibExt.InformationTheory.FiniteEntropy

@[expose] public section

/-! # Fano's inequality

For finitely many hypotheses with pairwise KL divergences at most
`β`, any estimator has average error probability at least
`1 - (β + log 2) / log M`. This is roadmap package ML-30 of the
Atlas TCS canon roadmap, built on the Le Cam two-point bound.

Source: Tsybakov, Introduction to Nonparametric Estimation
(2009), Section 2.3.

`fano_list_finite` extends the bound to list estimators, which answer with a set of at most `k`
hypotheses: their average probability of missing the true hypothesis is at least
`1 - (β + log 2) / log (M / k)`, for `1 ≤ k < M`. Its proof reuses the mutual-information identity
and bound of `fano_finite`; only the bound on the conditional entropy changes.
-/

open Finset

/-! The pairwise-divergence hypothesis below is stated with Mathlib's
`InformationTheory.klDiv` on the PMFs' measures, not with a parallel
finite sum: a bare finite sum totalizes division and `log` at `0`, so
for disjoint point masses it gives `0` where `klDiv` is `∞`. Under
the domination hypothesis `hsupp`, `InformationTheory.toReal_klDiv_toMeasure`
identifies `(klDiv p.toMeasure q.toMeasure).toReal` with that finite
sum, and the proof below rewrites through it where the sum is needed. -/

private lemma pmf_ne_top {α : Type*} [Fintype α] (p : PMF α) (a : α) :
    p a ≠ ⊤ := by
  have h1 : (∑ b, p b) = 1 := by
    have h := p.tsum_coe
    rwa [tsum_fintype] at h
  have hle : p a ≤ ∑ b, p b :=
    Finset.single_le_sum (fun _ _ => zero_le) (mem_univ a)
  rw [h1] at hle
  exact lt_top_iff_ne_top.mp (lt_of_le_of_lt hle ENNReal.one_lt_top)

private lemma pmf_toReal_sum {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a, (p a).toReal = 1 := by
  have h1 : (∑ b, p b) = 1 := by
    have h := p.tsum_coe
    rwa [tsum_fintype] at h
  have h2 : (∑ b, p b).toReal = ∑ b, (p b).toReal :=
    ENNReal.toReal_sum (fun a _ => pmf_ne_top p a)
  rw [h1] at h2
  simpa using h2.symm

private lemma jensen_concave {ι : Type*} (t : Finset ι) (w p : ι → ℝ)
    {f : ℝ → ℝ} {s : Set ℝ} (hf : ConcaveOn ℝ s f)
    (hw0 : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1)
    (hmem : ∀ i ∈ t, p i ∈ s) :
    ∑ i ∈ t, w i * f (p i) ≤ f (∑ i ∈ t, w i * p i) := by
  have h := hf.le_map_sum hw0 hw1 hmem
  simpa [smul_eq_mul] using h

/-- Jensen's inequality with uniform weights: if `f` is concave on `S`, the finset `s`
has positive cardinality and `p i ∈ S` for every `i ∈ s`, then
`∑ i ∈ s, f (p i) ≤ #s * f ((∑ i ∈ s, p i) / #s)`. -/
private lemma uniform_jensen_concave {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    {f : ℝ → ℝ} {S : Set ℝ} (hf : ConcaveOn ℝ S f) (hn : 0 < (s.card : ℝ))
    (hmem : ∀ i ∈ s, p i ∈ S) :
    ∑ i ∈ s, f (p i) ≤ s.card * f ((∑ i ∈ s, p i) / s.card) := by
  have hJ := hf.le_map_centerMass (t := s) (w := fun _ => (1 : ℝ)) (p := p)
    (fun _ _ => zero_le_one) (by simpa using hn) hmem
  simp [Finset.centerMass, inv_mul_eq_div] at hJ
  rw [div_le_iff₀ hn, mul_comm] at hJ
  exact hJ

private lemma entropy_le_log_card {ι : Type*} (s : Finset ι) (t : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ t i) (h1 : ∑ i ∈ s, t i = 1)
    (hn : 1 ≤ (s.card : ℝ)) :
    ∑ i ∈ s, Real.negMulLog (t i) ≤ Real.log s.card := by
  have hn0 : (s.card : ℝ) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hn)
  have hn_pos : 0 < (s.card : ℝ) := lt_of_lt_of_le zero_lt_one hn
  have hJ := uniform_jensen_concave s t Real.concaveOn_negMulLog hn_pos
    (fun i hi => Set.mem_Ici.mpr (h0 i hi))
  rw [h1] at hJ
  set n : ℝ := (s.card : ℝ) with hn_def
  have hval : n * Real.negMulLog (1 / n) = Real.log n := by
    have hrw : Real.negMulLog (1 / n) = -(1 / n) * Real.log (1 / n) := rfl
    rw [hrw, one_div, Real.log_inv]
    field_simp
  rw [hval] at hJ
  exact hJ

private lemma log_sum_jensen {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hpos : ∀ i ∈ s, 0 < r i) (hn : 0 < (s.card : ℝ)) :
    ∑ i ∈ s, Real.log (r i) ≤ s.card * Real.log ((∑ i ∈ s, r i) / s.card) :=
  uniform_jensen_concave s r strictConcaveOn_log_Ioi.concaveOn hn
    (fun i hi => Set.mem_Ioi.mpr (hpos i hi))

/-- Regrouping a sum of `negMulLog` values by its total mass: if `x i ≥ 0` for every
`i ∈ s` and `c = ∑ i ∈ s, x i`, then
`∑ i ∈ s, negMulLog (x i) = c * ∑ i ∈ s, negMulLog (x i / c) + negMulLog c`. -/
private lemma negMulLog_sum_normalize {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, Real.negMulLog (x i) =
      (∑ i ∈ s, x i) * ∑ i ∈ s, Real.negMulLog (x i / ∑ j ∈ s, x j) +
        Real.negMulLog (∑ i ∈ s, x i) := by
  set c := ∑ i ∈ s, x i
  by_cases hc0 : c = 0
  · have hall : ∀ i ∈ s, x i = 0 := (Finset.sum_eq_zero_iff_of_nonneg h0).mp hc0
    rw [hc0, zero_mul, zero_add, Real.negMulLog_zero]
    exact Finset.sum_eq_zero (fun i hi => by rw [hall i hi, Real.negMulLog_zero])
  · have hterm : ∀ i ∈ s, Real.negMulLog (x i) =
        x i / c * Real.negMulLog c + c * Real.negMulLog (x i / c) := fun i _ => by
      rw [← Real.negMulLog_mul, mul_div_cancel₀ (x i) hc0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_div, div_self hc0, one_mul, ← Finset.mul_sum, add_comm]

private lemma per_symbol_entropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → ℝ) (k : ι) (e : ℝ)
    (he : e = ∑ i ∈ Finset.univ.erase k, t i)
    (h0 : ∀ i, 0 ≤ t i) (h1 : ∑ i, t i = 1)
    (hM : 2 ≤ Fintype.card ι) :
    ∑ i, Real.negMulLog (t i) ≤
      Real.binEntropy e + e * Real.log ((Fintype.card ι : ℝ) - 1) := by
  have htk : t k = 1 - e := by
    have h := Finset.add_sum_erase Finset.univ t (Finset.mem_univ k)
    rw [h1, ← he] at h
    linarith
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun i => Real.negMulLog (t i)) (Finset.mem_univ k)
  have he_nonneg : 0 ≤ e := by
    rw [he]
    exact Finset.sum_nonneg (fun i _ => h0 i)
  have hsum_eq := negMulLog_sum_normalize (Finset.univ.erase k) t (fun i _ => h0 i)
  rw [← he] at hsum_eq
  have hB : e * ∑ i ∈ Finset.univ.erase k, Real.negMulLog (t i / e) ≤
      e * Real.log ((Fintype.card ι : ℝ) - 1) := by
    by_cases he0 : e = 0
    · rw [he0, zero_mul, zero_mul]
    · have hepos : 0 < e := lt_of_le_of_ne he_nonneg (Ne.symm he0)
      have hcard : ((Finset.univ.erase k).card : ℝ) =
          (Fintype.card ι : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
          Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one]
      have hcard1 : 1 ≤ ((Finset.univ.erase k).card : ℝ) := by
        rw [hcard]
        have hM' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hM
        linarith
      have hS1 : ∑ i ∈ Finset.univ.erase k, (t i / e) = 1 := by
        rw [← Finset.sum_div, ← he, div_self (ne_of_gt hepos)]
      have hB := entropy_le_log_card (Finset.univ.erase k) (fun i => t i / e)
        (fun i _ => div_nonneg (h0 i) (le_of_lt hepos)) hS1 hcard1
      rw [hcard] at hB
      exact mul_le_mul_of_nonneg_left hB he_nonneg
  rw [← hsplit, htk, hsum_eq, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  linarith [hB]

private noncomputable def fanJ {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ι → PMF α) (i : ι) (a : α) : ℝ :=
  (P i a).toReal / (Fintype.card ι : ℝ)

private noncomputable def fanQ {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ι → PMF α) (a : α) : ℝ :=
  (∑ i, (P i a).toReal) / (Fintype.card ι : ℝ)

private noncomputable def fanE {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (P : ι → PMF α) (est : α → ι) (a : α) : ℝ :=
  (∑ i ∈ Finset.univ.erase (est a), fanJ P i a) / fanQ P a

private lemma fanQ_eq_sum {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ι → PMF α) (a : α) :
    fanQ P a = ∑ i, fanJ P i a := by
  simp only [fanQ, fanJ]
  exact Finset.sum_div Finset.univ (fun i => (P i a).toReal)
    ((Fintype.card ι : ℝ))

private lemma fanQ_sum {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ι → PMF α) (hM : 1 ≤ Fintype.card ι) :
    ∑ a, fanQ P a = 1 := by
  have hM0 : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card ι ≠ 0)
  simp only [fanQ]
  rw [← Finset.sum_div, Finset.sum_comm]
  have h1 : ∀ i, ∑ a, (P i a).toReal = 1 := fun i => pmf_toReal_sum (P i)
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, div_self hM0]

private lemma fanJ_nonneg {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ι → PMF α) (i : ι) (a : α) : 0 ≤ fanJ P i a := by
  simp only [fanJ]
  exact div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

private lemma fanQ_nonneg {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ι → PMF α) (a : α) : 0 ≤ fanQ P a := by
  simp only [fanQ]
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg))
    (Nat.cast_nonneg _)

private lemma fanE_mul {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (P : ι → PMF α) (est : α → ι) (a : α) :
    fanQ P a * fanE P est a = ∑ i ∈ Finset.univ.erase (est a), fanJ P i a := by
  simp only [fanE]
  by_cases hQ : fanQ P a = 0
  · have hsum : ∑ i, fanJ P i a = 0 := by rw [← fanQ_eq_sum P a, hQ]
    have hall : ∀ i, fanJ P i a = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => fanJ_nonneg P i a)).mp hsum
        i (Finset.mem_univ i)
    rw [hQ, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro i _
    exact hall i
  · field_simp

private lemma fanE_mem {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (P : ι → PMF α) (est : α → ι) (a : α) :
    fanE P est a ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [fanE]
  rw [Set.mem_Icc]
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun i _ => fanJ_nonneg P i a))
      (fanQ_nonneg P a)
  · by_cases hQ : fanQ P a = 0
    · rw [hQ, div_zero]
      exact zero_le_one
    · have hQpos : 0 < fanQ P a :=
        lt_of_le_of_ne (fanQ_nonneg P a) (Ne.symm hQ)
      rw [div_le_one hQpos, fanQ_eq_sum P a]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun i _ _ => fanJ_nonneg P i a)

private lemma cond_identity {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ι → PMF α) (a : α) :
    ∑ i, Real.negMulLog (fanJ P i a) - Real.negMulLog (fanQ P a) =
      fanQ P a * ∑ i, Real.negMulLog (fanJ P i a / fanQ P a) := by
  rw [negMulLog_sum_normalize Finset.univ (fun i => fanJ P i a)
    (fun i _ => fanJ_nonneg P i a), ← fanQ_eq_sum P a]
  ring

private lemma cond_bound {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (P : ι → PMF α) (est : α → ι) (a : α)
    (hM : 2 ≤ Fintype.card ι) :
    ∑ i, Real.negMulLog (fanJ P i a) - Real.negMulLog (fanQ P a) ≤
      fanQ P a * (Real.binEntropy (fanE P est a) +
        fanE P est a * Real.log ((Fintype.card ι : ℝ) - 1)) := by
  rw [cond_identity P a]
  by_cases hQ : fanQ P a = 0
  · simp [hQ]
  · have h1 : ∑ i, (fanJ P i a / fanQ P a) = 1 := by
      rw [← Finset.sum_div, ← fanQ_eq_sum P a, div_self hQ]
    have he : fanE P est a =
        ∑ i ∈ Finset.univ.erase (est a), (fanJ P i a / fanQ P a) := by
      simp only [fanE]
      rw [← Finset.sum_div]
    have hPS := per_symbol_entropy (fun i => fanJ P i a / fanQ P a) (est a)
      (fanE P est a) he
      (fun i => div_nonneg (fanJ_nonneg P i a) (fanQ_nonneg P a)) h1 hM
    exact mul_le_mul_of_nonneg_left hPS (fanQ_nonneg P a)

private lemma err_sum {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (P : ι → PMF α) (est : α → ι) :
    ∑ a, ∑ i ∈ Finset.univ.erase (est a), fanJ P i a =
      (∑ i, ∑ a ∈ Finset.univ.filter (fun a => est a ≠ i), (P i a).toReal) /
        (Fintype.card ι : ℝ) := by
  have h1 : ∀ a, ∑ i ∈ Finset.univ.erase (est a), fanJ P i a =
      ∑ i, (if i ≠ est a then fanJ P i a else 0) := by
    intro a
    rw [← Finset.filter_ne' Finset.univ (est a), Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_comm]
  have h2 : ∀ i, (∑ a, (if i ≠ est a then fanJ P i a else 0)) =
      ∑ a ∈ Finset.univ.filter (fun a => est a ≠ i), fanJ P i a := by
    intro i
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h : est a ≠ i
    · simp [h, Ne.symm h]
    · have h2 : ¬ (i ≠ est a) := fun hh => h (Ne.symm hh)
      simp [h, h2]
  rw [Finset.sum_congr rfl (fun i _ => h2 i)]
  simp only [fanJ]
  simp_rw [← Finset.sum_div]

private lemma pe_eq {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (P : ι → PMF α) (est : α → ι) :
    ∑ a, fanQ P a * fanE P est a =
      (∑ i, ∑ a ∈ Finset.univ.filter (fun a => est a ≠ i), (P i a).toReal) /
        (Fintype.card ι : ℝ) := by
  rw [Finset.sum_congr rfl (fun a _ => fanE_mul P est a)]
  exact err_sum P est

private lemma binEnt_le {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (P : ι → PMF α) (est : α → ι) (hM : 1 ≤ Fintype.card ι) :
    ∑ a, fanQ P a * Real.binEntropy (fanE P est a) ≤ Real.log 2 := by
  have hJ := jensen_concave Finset.univ (fun a => fanQ P a) (fun a => fanE P est a)
    Real.strictConcave_binEntropy.concaveOn
    (fun a _ => fanQ_nonneg P a) (fanQ_sum P hM) (fun a _ => fanE_mem P est a)
  exact le_trans hJ Real.binEntropy_le_log_two

private lemma Hcond_le {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (P : ι → PMF α) (est : α → ι)
    (hM : 2 ≤ Fintype.card ι) :
    ∑ a, (∑ i, Real.negMulLog (fanJ P i a) - Real.negMulLog (fanQ P a)) ≤
      Real.log 2 + ((∑ i, ∑ a ∈ Finset.univ.filter (fun a => est a ≠ i),
        (P i a).toReal) / (Fintype.card ι : ℝ)) *
        Real.log ((Fintype.card ι : ℝ) - 1) := by
  have hM1 : 1 ≤ Fintype.card ι := by omega
  have hle : (∑ a, (∑ i, Real.negMulLog (fanJ P i a) - Real.negMulLog (fanQ P a))) ≤
      ∑ a, fanQ P a * (Real.binEntropy (fanE P est a) +
        fanE P est a * Real.log ((Fintype.card ι : ℝ) - 1)) :=
    Finset.sum_le_sum (fun a _ => cond_bound P est a hM)
  have hexpand : ∀ a, fanQ P a * (Real.binEntropy (fanE P est a) +
      fanE P est a * Real.log ((Fintype.card ι : ℝ) - 1)) =
      fanQ P a * Real.binEntropy (fanE P est a) +
        (fanQ P a * fanE P est a) * Real.log ((Fintype.card ι : ℝ) - 1) := by
    intro a; ring
  rw [Finset.sum_congr rfl (fun a _ => hexpand a), Finset.sum_add_distrib,
    ← Finset.sum_mul, pe_eq P est] at hle
  exact le_trans hle (add_le_add_left (binEnt_le P est hM1) _)

private lemma MI_eq {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ι → PMF α) (hM : 2 ≤ Fintype.card ι) :
    Real.log (Fintype.card ι : ℝ) =
      (∑ i, ∑ a, fanJ P i a * Real.log (fanJ P i a / (fanQ P a / (Fintype.card ι : ℝ)))) +
      (∑ a, (∑ i, Real.negMulLog (fanJ P i a) - Real.negMulLog (fanQ P a))) := by
  have hM0 : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card ι ≠ 0)
  have hterm : ∀ i a, fanJ P i a * Real.log (fanJ P i a / (fanQ P a / (Fintype.card ι : ℝ))) =
      fanJ P i a * Real.log (fanJ P i a) -
        fanJ P i a * Real.log (fanQ P a / (Fintype.card ι : ℝ)) := by
    intro i a
    by_cases hJ : fanJ P i a = 0
    · simp [hJ]
    · have hle : fanJ P i a ≤ ∑ j, fanJ P j a :=
        Finset.single_le_sum (fun j _ => fanJ_nonneg P j a) (Finset.mem_univ i)
      have hJpos : 0 < fanJ P i a :=
        lt_of_le_of_ne (fanJ_nonneg P i a) (Ne.symm hJ)
      have hsumpos : 0 < ∑ j, fanJ P j a := lt_of_lt_of_le hJpos hle
      rw [← fanQ_eq_sum P a] at hsumpos
      have hQ : fanQ P a / (Fintype.card ι : ℝ) ≠ 0 :=
        div_ne_zero (ne_of_gt hsumpos) hM0
      rw [Real.log_div hJ hQ, mul_sub]
  have hMI : (∑ i, ∑ a, fanJ P i a * Real.log (fanJ P i a / (fanQ P a / (Fintype.card ι : ℝ)))) =
      (∑ i, ∑ a, fanJ P i a * Real.log (fanJ P i a)) -
        ∑ a, fanQ P a * Real.log (fanQ P a / (Fintype.card ι : ℝ)) := by
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun a _ => hterm i a))]
    simp_rw [Finset.sum_sub_distrib]
    have hY : (∑ i, ∑ a, fanJ P i a * Real.log (fanQ P a / (Fintype.card ι : ℝ))) =
        ∑ a, fanQ P a * Real.log (fanQ P a / (Fintype.card ι : ℝ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.sum_mul, ← fanQ_eq_sum P a]
    rw [hY]
  have hQx : ∀ a, fanQ P a * Real.log (fanQ P a / (Fintype.card ι : ℝ)) =
      fanQ P a * Real.log (fanQ P a) - fanQ P a * Real.log (Fintype.card ι : ℝ) := by
    intro a
    by_cases h0 : fanQ P a = 0
    · simp [h0]
    · rw [Real.log_div h0 hM0, mul_sub]
  have hneg : ∀ x : ℝ, x * Real.log x = -Real.negMulLog x := by
    intro x
    have hrfl : Real.negMulLog x = -x * Real.log x := rfl
    rw [hrfl]; ring
  have hM1 : 1 ≤ Fintype.card ι := by omega
  have hB2 : ∑ a, fanQ P a * Real.log (Fintype.card ι : ℝ) =
      Real.log (Fintype.card ι : ℝ) := by
    rw [← Finset.sum_mul, fanQ_sum P hM1, one_mul]
  have hAC : (∑ i, ∑ a, fanJ P i a * Real.log (fanJ P i a)) +
      (∑ a, ∑ i, Real.negMulLog (fanJ P i a)) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_add_distrib]
    have hzero : ∀ a i, fanJ P i a * Real.log (fanJ P i a) +
        Real.negMulLog (fanJ P i a) = 0 := by
      intro a i
      rw [hneg]
      ring
    simp_rw [hzero]
    simp
  have hBD : (∑ a, fanQ P a * Real.log (fanQ P a)) +
      (∑ a, Real.negMulLog (fanQ P a)) = 0 := by
    simp_rw [← Finset.sum_add_distrib]
    have hzero : ∀ a, fanQ P a * Real.log (fanQ P a) +
        Real.negMulLog (fanQ P a) = 0 := by
      intro a
      rw [hneg]
      ring
    simp_rw [hzero]
    simp
  rw [hMI, Finset.sum_congr rfl (fun a _ => hQx a)]
  simp_rw [Finset.sum_sub_distrib]
  rw [hB2]
  linarith [hAC, hBD]

private lemma kl_mix {ι α : Type*} [Fintype ι] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : ι → PMF α) (hsupp : ∀ i j a, (P j a) = 0 → (P i a) = 0)
    (β : ℝ)
    (hkl : ∀ i j,
      (InformationTheory.klDiv (P i).toMeasure (P j).toMeasure).toReal ≤ β)
    (hM : 2 ≤ Fintype.card ι) (i : ι) :
    ∑ a, ((P i a).toReal * Real.log ((P i a).toReal / fanQ P a)) ≤ β := by
  have hkl' : ∀ i j,
      ∑ a, (P i a).toReal * Real.log ((P i a).toReal / (P j a).toReal) ≤ β := by
    intro i j
    rw [← InformationTheory.toReal_klDiv_toMeasure (fun a => hsupp i j a)]
    exact hkl i j
  have hM0 : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card ι ≠ 0)
  have hMpos : 0 < (Fintype.card ι : ℝ) := by
    have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hM
    linarith
  have hterm : ∀ a, (P i a).toReal * Real.log ((P i a).toReal / fanQ P a) ≤
      (1 / (Fintype.card ι : ℝ)) *
        ∑ j, ((P i a).toReal * Real.log ((P i a).toReal / (P j a).toReal)) := by
    intro a
    by_cases hp : (P i a).toReal = 0
    · simp [hp]
    · have hsupp_pos : ∀ j, 0 < (P j a).toReal := by
        intro j
        refine ENNReal.toReal_pos ?_ (pmf_ne_top (P j) a)
        intro hj0
        have hi0 := hsupp i j a hj0
        rw [hi0, ENNReal.toReal_zero] at hp
        exact absurd rfl hp
      have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨i0⟩ := hne
      have hSpos : 0 < ∑ j, (P j a).toReal :=
        Finset.sum_pos (fun j _ => hsupp_pos j) ⟨i0, Finset.mem_univ i0⟩
      have hQxpos : 0 < fanQ P a := by
        simp only [fanQ]
        exact div_pos hSpos hMpos
      have hJ := log_sum_jensen Finset.univ (fun j => (P j a).toReal)
        (fun j _ => hsupp_pos j) hMpos
      rw [Finset.card_univ] at hJ
      have hQxeq : (∑ j, (P j a).toReal) / (Fintype.card ι : ℝ) = fanQ P a := rfl
      rw [hQxeq] at hJ
      have havg : (1 / (Fintype.card ι : ℝ)) * ∑ j, Real.log (P j a).toReal ≤
          Real.log (fanQ P a) := by
        have h2 := mul_le_mul_of_nonneg_left hJ
          (le_of_lt (one_div_pos.mpr hMpos))
        have h3 : (1 / (Fintype.card ι : ℝ)) *
            ((Fintype.card ι : ℝ) * Real.log (fanQ P a)) =
            Real.log (fanQ P a) := by
          field_simp
        rw [h3] at h2
        exact h2
      have hsplit : Real.log ((P i a).toReal / fanQ P a) =
          Real.log (P i a).toReal - Real.log (fanQ P a) :=
        Real.log_div (hp) (ne_of_gt hQxpos)
      have hperj : ∀ j, Real.log ((P i a).toReal / (P j a).toReal) =
          Real.log (P i a).toReal - Real.log (P j a).toReal := by
        intro j
        exact Real.log_div (hp) (ne_of_gt (hsupp_pos j))
      have hRHS : (1 / (Fintype.card ι : ℝ)) *
            ∑ j, Real.log ((P i a).toReal / (P j a).toReal) =
          Real.log (P i a).toReal -
            (1 / (Fintype.card ι : ℝ)) * ∑ j, Real.log (P j a).toReal := by
        rw [Finset.sum_congr rfl (fun j _ => hperj j), Finset.sum_sub_distrib,
          mul_sub, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcancel : (1 / (Fintype.card ι : ℝ)) *
            ((Fintype.card ι : ℝ) * Real.log (P i a).toReal) =
            Real.log (P i a).toReal := by
          field_simp
        rw [hcancel]
      have hmain : Real.log ((P i a).toReal / fanQ P a) ≤
          (1 / (Fintype.card ι : ℝ)) *
            ∑ j, Real.log ((P i a).toReal / (P j a).toReal) := by
        rw [hsplit, hRHS]
        linarith [havg]
      have hfin : (P i a).toReal * Real.log ((P i a).toReal / fanQ P a) ≤
          (P i a).toReal * ((1 / (Fintype.card ι : ℝ)) *
            ∑ j, Real.log ((P i a).toReal / (P j a).toReal)) :=
        mul_le_mul_of_nonneg_left hmain ENNReal.toReal_nonneg
      have hmul : (1 / (Fintype.card ι : ℝ)) *
            ∑ j, ((P i a).toReal * Real.log ((P i a).toReal / (P j a).toReal)) =
          (P i a).toReal * ((1 / (Fintype.card ι : ℝ)) *
            ∑ j, Real.log ((P i a).toReal / (P j a).toReal)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hmul]
      exact hfin
  have hsum : (∑ a, ((P i a).toReal * Real.log ((P i a).toReal / fanQ P a))) ≤
      ∑ a, ((1 / (Fintype.card ι : ℝ)) *
        ∑ j, ((P i a).toReal * Real.log ((P i a).toReal / (P j a).toReal))) :=
    Finset.sum_le_sum (fun a _ => hterm a)
  have hRHS : (∑ a, ((1 / (Fintype.card ι : ℝ)) *
        ∑ j, ((P i a).toReal * Real.log ((P i a).toReal / (P j a).toReal)))) =
      (1 / (Fintype.card ι : ℝ)) *
        ∑ j, ∑ a, (P i a).toReal * Real.log ((P i a).toReal / (P j a).toReal) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  have hβ : (1 / (Fintype.card ι : ℝ)) *
      ∑ j, ∑ a, (P i a).toReal * Real.log ((P i a).toReal / (P j a).toReal) ≤ β := by
    have hle := Finset.sum_le_card_nsmul Finset.univ _ β (fun j _ => hkl' i j)
    rw [Finset.card_univ, nsmul_eq_mul] at hle
    rw [one_div_mul_eq_div, div_le_iff₀' hMpos]
    exact hle
  rw [hRHS] at hsum
  exact le_trans hsum hβ

private lemma MI_le {ι α : Type*} [Fintype ι] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : ι → PMF α) (hsupp : ∀ i j a, (P j a) = 0 → (P i a) = 0)
    (β : ℝ)
    (hkl : ∀ i j,
      (InformationTheory.klDiv (P i).toMeasure (P j).toMeasure).toReal ≤ β)
    (hM : 2 ≤ Fintype.card ι) :
    (∑ i, ∑ a, fanJ P i a * Real.log (fanJ P i a / (fanQ P a / (Fintype.card ι : ℝ)))) ≤ β := by
  have hM0 : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card ι ≠ 0)
  have hMpos : 0 < (Fintype.card ι : ℝ) := by
    have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hM
    linarith
  have hdiv : ∀ i a, fanJ P i a / (fanQ P a / (Fintype.card ι : ℝ)) =
      (P i a).toReal / fanQ P a := by
    intro i a
    simp only [fanJ]
    field_simp
  have hJeq : ∀ i a, fanJ P i a = (1 / (Fintype.card ι : ℝ)) * (P i a).toReal := by
    intro i a
    simp only [fanJ]
    ring
  have hterm : ∀ i a, fanJ P i a * Real.log (fanJ P i a / (fanQ P a / (Fintype.card ι : ℝ))) =
      (1 / (Fintype.card ι : ℝ)) *
        ((P i a).toReal * Real.log ((P i a).toReal / fanQ P a)) := by
    intro i a
    rw [hdiv, hJeq]
    ring
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun a _ => hterm i a))]
  have hfac : (∑ i, ∑ a, ((1 / (Fintype.card ι : ℝ)) *
        ((P i a).toReal * Real.log ((P i a).toReal / fanQ P a)))) =
      (1 / (Fintype.card ι : ℝ)) *
        ∑ i, ∑ a, ((P i a).toReal * Real.log ((P i a).toReal / fanQ P a)) := by
    simp_rw [← Finset.mul_sum]
  rw [hfac]
  have hle := Finset.sum_le_card_nsmul Finset.univ _ β
    (fun i _ => kl_mix P hsupp β hkl hM i)
  rw [Finset.card_univ, nsmul_eq_mul] at hle
  rw [one_div_mul_eq_div, div_le_iff₀' hMpos]
  exact hle

/-- Fano's inequality (finite form): for distributions `P i` on a
finite type, an estimator `est`, at least two hypotheses, and
pairwise KL divergences (Mathlib's `klDiv` on the PMFs' measures,
in nats via `toReal`) at most `β`, the average error probability
of `est` is at least `1 - (β + log 2) / log M`. -/
theorem fano_finite {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : ι → PMF α) (est : α → ι)
    (hM : 2 ≤ Fintype.card ι)
    (hsupp : ∀ i j a, (P j a) = 0 → (P i a) = 0)
    (β : ℝ)
    (hkl : ∀ i j,
      (InformationTheory.klDiv (P i).toMeasure (P j).toMeasure).toReal ≤ β) :
    1 - (β + Real.log 2) / Real.log (Fintype.card ι) ≤
      (∑ i, (∑ a ∈ Finset.univ.filter (fun a => est a ≠ i), (P i a).toReal)) / Fintype.card ι := by
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hM
  have h1lt : (1 : ℝ) < (Fintype.card ι : ℝ) := by linarith
  have hlogM : 0 < Real.log (Fintype.card ι : ℝ) := Real.log_pos h1lt
  have hMI := MI_eq P hM
  have hMIle := MI_le P hsupp β hkl hM
  have hHle := Hcond_le P est hM
  have hlogle : Real.log ((Fintype.card ι : ℝ) - 1) ≤
      Real.log (Fintype.card ι : ℝ) := by
    apply Real.log_le_log
    · linarith
    · linarith
  have hpe_nonneg : 0 ≤ (∑ i, ∑ a ∈ Finset.univ.filter (fun a => est a ≠ i),
      (P i a).toReal) / (Fintype.card ι : ℝ) := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro a _
    exact ENNReal.toReal_nonneg
  have hpe_le : ((∑ i, ∑ a ∈ Finset.univ.filter (fun a => est a ≠ i),
        (P i a).toReal) / (Fintype.card ι : ℝ)) *
        Real.log ((Fintype.card ι : ℝ) - 1) ≤
      ((∑ i, ∑ a ∈ Finset.univ.filter (fun a => est a ≠ i),
        (P i a).toReal) / (Fintype.card ι : ℝ)) *
        Real.log (Fintype.card ι : ℝ) :=
    mul_le_mul_of_nonneg_left hlogle hpe_nonneg
  have hcomb : (1 - (∑ i, ∑ a ∈ Finset.univ.filter (fun a => est a ≠ i),
      (P i a).toReal) / (Fintype.card ι : ℝ)) * Real.log (Fintype.card ι : ℝ) ≤
      β + Real.log 2 := by
    linarith [hMI, hMIle, hHle, hpe_le]
  have hdiv : 1 - (∑ i, ∑ a ∈ Finset.univ.filter (fun a => est a ≠ i),
      (P i a).toReal) / (Fintype.card ι : ℝ) ≤
      (β + Real.log 2) / Real.log (Fintype.card ι : ℝ) := by
    rw [le_div_iff₀ hlogM]
    linarith [hcomb]
  linarith [hdiv]

-- Grouping a sum of `negMulLog` values: `∑ η(xᵢ) ≤ c log |s| + η(c)` with `c = ∑ xᵢ`, by Jensen's
-- inequality for the concave function `η = negMulLog` with uniform weights.
private theorem sum_negMulLog_le {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, Real.negMulLog (x i) ≤
      (∑ i ∈ s, x i) * Real.log s.card + Real.negMulLog (∑ i ∈ s, x i) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  set n : ℝ := (s.card : ℝ)
  set c := ∑ i ∈ s, x i
  have hn : 0 < n := Nat.cast_pos.2 hs.card_pos
  have hJ := Real.concaveOn_negMulLog.le_map_sum (t := s) (w := fun _ => n⁻¹) (p := x)
    (fun _ _ => inv_nonneg.2 hn.le) (by simp [n, hn.ne']) (fun i hi => Set.mem_Ici.2 (h0 i hi))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
  have hinv : Real.negMulLog n⁻¹ = n⁻¹ * Real.log n := by
    change -n⁻¹ * Real.log n⁻¹ = _
    rw [Real.log_inv]
    ring
  have hval : n * Real.negMulLog (n⁻¹ * c) = c * Real.log n + Real.negMulLog c := by
    rw [mul_comm n⁻¹ c, Real.negMulLog_mul, hinv]
    field_simp
    ring
  have h := mul_le_mul_of_nonneg_left hJ hn.le
  rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul, hval] at h
  exact h

-- The conditional entropy at one observation, for a list estimator.
private theorem cond_entropy_le_list {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (P : ι → PMF α) (L : α → Finset ι) (k : ℕ) (hk : 1 ≤ k) (hL : ∀ a, (L a).card ≤ k)
    (hM : 1 ≤ Fintype.card ι) (a : α) :
    ∑ i, Real.negMulLog (fanJ P i a) - Real.negMulLog (fanQ P a) ≤
      fanQ P a * Real.log 2 +
        (∑ i ∈ univ.filter (fun i => i ∉ L a), fanJ P i a) * Real.log (Fintype.card ι) +
        (fanQ P a - ∑ i ∈ univ.filter (fun i => i ∉ L a), fanJ P i a) * Real.log k := by
  have hJ0 : ∀ i, 0 ≤ fanJ P i a := fun i => div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  set sIn := univ.filter (fun i => i ∈ L a)
  set sOut := univ.filter (fun i => i ∉ L a)
  set S := ∑ i ∈ sIn, fanJ P i a
  set E := ∑ i ∈ sOut, fanJ P i a
  have hQ : fanQ P a = S + E := by
    rw [Finset.sum_filter_add_sum_filter_not, fanQ, Finset.sum_div]
    rfl
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hJ0 i
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun i _ => hJ0 i
  -- the log of a cardinality at most `m`, with `1 ≤ m`, is at most `log m`
  have hlog : ∀ {s : Finset ι} {m : ℕ}, 1 ≤ m → s.card ≤ m →
      Real.log s.card ≤ Real.log m := fun {s m} hm hsm => by
    rcases Nat.eq_zero_or_pos s.card with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast hm)
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hsm)
  have hIn := sum_negMulLog_le sIn (fun i => fanJ P i a) fun i _ => hJ0 i
  have hOut := sum_negMulLog_le sOut (fun i => fanJ P i a) fun i _ => hJ0 i
  have hTwo := sum_negMulLog_le (univ : Finset Bool) (fun b => if b then S else E)
    fun b _ => by cases b <;> simp [hS0, hE0]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, card_univ, Fintype.card_bool,
    Nat.cast_ofNat] at hTwo
  have hInLog : S * Real.log sIn.card ≤ S * Real.log k :=
    mul_le_mul_of_nonneg_left (hlog hk ((card_le_card fun i hi =>
      (mem_filter.1 hi).2).trans (hL a))) hS0
  have hOutLog : E * Real.log sOut.card ≤ E * Real.log (Fintype.card ι) :=
    mul_le_mul_of_nonneg_left (hlog hM (card_le_univ _)) hE0
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => i ∈ L a), hQ]
  rw [show S + E - E = S by ring]
  linarith

-- The conditional entropy summed over the observations, for a list estimator.
private theorem cond_entropy_sum_le_list {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (P : ι → PMF α) (L : α → Finset ι) (k : ℕ) (hk : 1 ≤ k) (hL : ∀ a, (L a).card ≤ k)
    (hM : 1 ≤ Fintype.card ι) :
    ∑ a, (∑ i, Real.negMulLog (fanJ P i a) - Real.negMulLog (fanQ P a)) ≤
      Real.log 2 +
        (∑ i, ∑ a ∈ univ.filter (fun a => i ∉ L a), (P i a).toReal) / Fintype.card ι *
          Real.log (Fintype.card ι) +
        (1 - (∑ i, ∑ a ∈ univ.filter (fun a => i ∉ L a), (P i a).toReal) / Fintype.card ι) *
          Real.log k := by
  have hM0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  -- the mixture `fanQ P` sums to `1`
  have hQ : ∑ a, fanQ P a = 1 := by
    have h1 : ∀ i, ∑ a, (P i a).toReal = 1 := fun i => by
      have h := (P i).tsum_coe
      rw [tsum_fintype] at h
      rw [← ENNReal.toReal_sum fun a _ => PMF.apply_ne_top _ a, h, ENNReal.toReal_one]
    simp only [fanQ]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp [h1, hM0]
  -- the mass outside the lists is the average error probability
  have hE : ∑ a, ∑ i ∈ univ.filter (fun i => i ∉ L a), fanJ P i a =
      (∑ i, ∑ a ∈ univ.filter (fun a => i ∉ L a), (P i a).toReal) / Fintype.card ι := by
    rw [Finset.sum_comm' (t' := univ) (s' := fun i => univ.filter (fun a => i ∉ L a))
      (fun a i => by simp)]
    simp only [fanJ, ← Finset.sum_div]
  refine (Finset.sum_le_sum fun a _ => cond_entropy_le_list P L k hk hL hM a).trans_eq ?_
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hQ, hE]
  ring

/-- **Fano's inequality for list estimators.** Let $P_1, \dots, P_M$ be probability distributions
on a finite set, all with the same support, whose pairwise Kullback–Leibler divergences (in nats)
are at most $\beta$. Let $1 \le k < M$, and let a list estimator assign to each observation $a$ a
set $L(a)$ of at most $k$ hypotheses. Then its average probability of missing the true hypothesis
satisfies
$$\frac1M \sum_{i=1}^M P_i(\{a : i \notin L(a)\}) \ge 1 - \frac{\beta + \log 2}{\log(M/k)}.$$

Source: derived here, except for $k = 1$, which is Fano's inequality as in Tsybakov, Introduction
to Nonparametric Estimation (2009), Section 2.3 (not read; unverified). -/
theorem fano_list_finite {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : ι → PMF α) (L : α → Finset ι) (k : ℕ) (hk : 1 ≤ k) (hkM : k < Fintype.card ι)
    (hL : ∀ a, (L a).card ≤ k)
    (hsupp : ∀ i j a, (P j a) = 0 → (P i a) = 0)
    (β : ℝ)
    (hkl : ∀ i j,
      (InformationTheory.klDiv (P i).toMeasure (P j).toMeasure).toReal ≤ β) :
    1 - (β + Real.log 2) / Real.log ((Fintype.card ι : ℝ) / k) ≤
      (∑ i, ∑ a ∈ univ.filter (fun a => i ∉ L a), (P i a).toReal) / Fintype.card ι := by
  have hM : 2 ≤ Fintype.card ι := by omega
  set pe := (∑ i, ∑ a ∈ univ.filter (fun a => i ∉ L a), (P i a).toReal) / Fintype.card ι
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkM' : (k : ℝ) < Fintype.card ι := by exact_mod_cast hkM
  have hlog : Real.log ((Fintype.card ι : ℝ) / k) = Real.log (Fintype.card ι) - Real.log k :=
    Real.log_div (by positivity) hk0.ne'
  have hlogpos : 0 < Real.log ((Fintype.card ι : ℝ) / k) :=
    Real.log_pos ((one_lt_div hk0).2 hkM')
  have hMI := MI_eq P hM
  have hMIle := MI_le P hsupp β hkl hM
  have hH := cond_entropy_sum_le_list P L k hk hL (by omega)
  have hcomb : (1 - pe) * Real.log ((Fintype.card ι : ℝ) / k) ≤ β + Real.log 2 := by
    rw [hlog]
    nlinarith [hMI, hMIle, hH]
  have hdiv : 1 - pe ≤ (β + Real.log 2) / Real.log ((Fintype.card ι : ℝ) / k) :=
    (le_div_iff₀ hlogpos).2 hcomb
  linarith
