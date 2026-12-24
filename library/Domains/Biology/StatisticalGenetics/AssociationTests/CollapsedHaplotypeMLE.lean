/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import MathlibExt.Probability.Statistics.BernoulliMLE
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Collapsed-data haplotype reconstruction

Proves `WantedExt.Biology.CollapsedHaplotypeMLEWanted.collapsedHaplotypeMLE_spec`:
the collapsed-pool zero-mass power law, the Bernoulli maximum-likelihood property of
the zero-sample proportion, and the existence of an empirical collapsed law together
with a Möbius-inversion haplotype estimate.

Source: A. Y. Kuk, X. Li, J. Xu and J. Xu, "An EM algorithm based on an internal list
for estimating haplotype distributions of rare variants from pooled genotype data",
*BMC Genetics* 14:82 (2013), Methods, Eq. 1,
https://doi.org/10.1186/1471-2156-14-82, PMCID: PMC3847674.
-/

@[expose] public section

namespace WantedExt.Biology.CollapsedHaplotypeMLEWanted

open MathlibExt.Probability.Statistics.BernoulliMLE

abbrev Haplotype (L : ℕ) := Fin L → Bool

/-- The joint law of `K` independent haplotypes with population law `f`. -/
noncomputable def independentDraws {L : ℕ} (f : PMF (Haplotype L)) (K : ℕ) :
    PMF (Fin K → Haplotype L) :=
  PMF.ofFintype (fun ys => ∏ j, f (ys j)) (by
    rw [← Fintype.prod_sum]
    have hf : (∑ y, f y) = 1 := by
      simpa only [tsum_fintype] using f.tsum_coe
    simp only [hf, Finset.prod_const_one])

def poolTotals {L : ℕ} (k : ℕ) (ys : Fin (2 * k) → Haplotype L) (l : Fin L) : ℕ :=
  ∑ j, if ys j l = true then 1 else 0

def collapsed {L : ℕ} (k : ℕ) (ys : Fin (2 * k) → Haplotype L) : Haplotype L :=
  fun l => decide (1 ≤ poolTotals k ys l)

noncomputable def collapsedLaw {L : ℕ} (k : ℕ) (f : PMF (Haplotype L)) :
    PMF (Haplotype L) :=
  (independentDraws f (2 * k)).map (collapsed k)

def zeroOn {L : ℕ} (y : Haplotype L) (Λ : Finset (Fin L)) : Prop :=
  ∀ l ∈ Λ, y l = false

noncomputable def zeroMoment {L : ℕ} (f : Haplotype L → ℝ)
    (Λ : Finset (Fin L)) : ℝ := by
  classical
  exact ∑ y, if zeroOn y Λ then f y else 0

noncomputable def zeroMass {L : ℕ} (f : PMF (Haplotype L))
    (Λ : Finset (Fin L)) : ℝ :=
  zeroMoment (fun y => (f y).toReal) Λ

noncomputable def zeroSample {L n : ℕ} (z : Fin n → Haplotype L)
    (Λ : Finset (Fin L)) : Fin n → Bool := by
  classical
  exact fun i => decide (zeroOn (z i) Λ)

noncomputable def zeroCount {L n : ℕ} (z : Fin n → Haplotype L)
    (Λ : Finset (Fin L)) : ℕ :=
  (Finset.univ.filter (fun i => zeroSample z Λ i = true)).card

def zeroLoci {L : ℕ} (y : Haplotype L) : Finset (Fin L) :=
  Finset.univ.filter (fun l => y l = false)

def oneLoci {L : ℕ} (y : Haplotype L) : Finset (Fin L) :=
  Finset.univ.filter (fun l => y l = true)

/-- A collapsed pool is `false` at `l` iff every haplotype is `false` at `l`. -/
private theorem collapsed_eq_false_iff {L : ℕ} (k : ℕ)
    (ys : Fin (2 * k) → Haplotype L) (l : Fin L) :
    collapsed k ys l = false ↔ ∀ j, ys j l = false := by
  have hdec : ∀ s : ℕ, (decide (1 ≤ s) = false ↔ s = 0) := by
    intro s
    by_cases h : s = 0
    · simp [h]
    · have h1 : 1 ≤ s := by omega
      simp [h, h1]
  have hsum : (∑ j, (if ys j l = true then (1 : ℕ) else 0)) = 0 ↔
      ∀ j, ys j l = false := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le _)]
    constructor
    · intro h j
      have hj := h j (Finset.mem_univ j)
      by_cases hjt : ys j l = true
      · simp [hjt] at hj
      · exact Bool.eq_false_of_not_eq_true hjt
    · intro h j _
      simp [h j]
  simp only [collapsed]
  rw [hdec]
  simp only [poolTotals]
  exact hsum

/-- A collapsed pool is `false` on `Λ` iff every haplotype is `false` on `Λ`. -/
private theorem collapsed_zeroOn_iff {L : ℕ} (k : ℕ)
    (ys : Fin (2 * k) → Haplotype L) (Λ : Finset (Fin L)) :
    zeroOn (collapsed k ys) Λ ↔ ∀ j, zeroOn (ys j) Λ := by
  simp only [zeroOn, collapsed_eq_false_iff]
  constructor
  · intro h j l hl
    exact h l hl j
  · intro h l hl j
    exact h j l hl

/-- An `if` outside a sum pushes inside it. -/
private theorem ite_sum_push {ι : Type*} (s : Finset ι) (c : Prop) [Decidable c]
    (F : ι → ℝ) : (if c then ∑ i ∈ s, F i else 0) = ∑ i ∈ s, if c then F i else 0 := by
  by_cases hc : c <;> simp [hc]

/-- Swap the `zeroOn`/`collapsed`-fiber `if`s, moving `zeroOn` onto the pool. -/
private theorem if_zeroOn_collapsed {L : ℕ} (k : ℕ) (i : Fin (2 * k) → Haplotype L)
    (x : Haplotype L) (Λ : Finset (Fin L)) (G : ℝ)
    [Decidable (zeroOn x Λ)] [Decidable (collapsed k i = x)]
    [Decidable (zeroOn (collapsed k i) Λ)] :
    (if zeroOn x Λ then (if collapsed k i = x then G else 0) else 0)
    = (if collapsed k i = x then (if zeroOn (collapsed k i) Λ then G else 0)
      else 0) := by
  by_cases h1 : collapsed k i = x <;> by_cases h2 : zeroOn x Λ <;> simp [h1, h2]

/-- The `zeroOn`-indicator of one pool's probability factors as the product of the
per-draw `zeroOn`-indicators of the draw probabilities. -/
private theorem prod_ite_zeroOn {L : ℕ} (k : ℕ) (f : PMF (Haplotype L))
    (ys : Fin (2 * k) → Haplotype L) (Λ : Finset (Fin L))
    [Decidable (zeroOn (collapsed k ys) Λ)] [∀ j, Decidable (zeroOn (ys j) Λ)] :
    (if zeroOn (collapsed k ys) Λ then (∏ j, f (ys j)).toReal else 0)
    = ∏ j, (if zeroOn (ys j) Λ then (f (ys j)).toReal else 0) := by
  by_cases h : zeroOn (collapsed k ys) Λ
  · rw [ite_eq_left h]
    rw [collapsed_zeroOn_iff] at h
    rw [ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun j _ => (ite_eq_left (h j)).symm
  · rw [ite_eq_right h]
    rw [collapsed_zeroOn_iff] at h
    obtain ⟨j0, hj0⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ j0) (ite_eq_right hj0)).symm

/-- An `if` does not depend on its `Decidable` instance. -/
private theorem ite_congr_inst {α : Type*} {P : Prop} (d1 d2 : Decidable P) (a b : α) :
    @ite α P d1 a b = @ite α P d2 a b := by
  by_cases h : P
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- `PMF.map` of an `ofFintype`, with a computable fiber sum. -/
private theorem map_ofFintype_filter {α β : Type*} [Fintype α] [Finite β]
    [DecidableEq β] (g : α → ENNReal) (h : ∑ a, g a = 1) (e : α → β) (y : β) :
    ((PMF.ofFintype g h).map e) y
      = ∑ a ∈ Finset.univ.filter (fun a => e a = y), g a := by
  have : Fintype β := Fintype.ofFinite β
  rw [PMF.map_ofFintype]
  simp only [PMF.ofFintype_apply]
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ => ite_congr_inst _ _ _ _

/-- The collapsed-pool zero-mass power law. -/
private theorem zeroMass_collapsedLaw {L : ℕ} (k : ℕ) (f : PMF (Haplotype L))
    (Λ : Finset (Fin L)) :
    zeroMass (collapsedLaw k f) Λ = zeroMass f Λ ^ (2 * k) := by
  classical
  have hne : ∀ ys : Fin (2 * k) → Haplotype L, (∏ j, f (ys j)) ≠ ⊤ :=
    fun ys => ENNReal.prod_ne_top (fun j _ => PMF.apply_ne_top _ _)
  have hpush1 : ∀ t : Finset (Fin (2 * k) → Haplotype L),
      ((∑ ys ∈ t, ∏ j, f (ys j)).toReal) = ∑ ys ∈ t, (∏ j, f (ys j)).toReal :=
    fun t => ENNReal.toReal_sum (fun ys _ => hne ys)
  simp only [zeroMass, zeroMoment, collapsedLaw, independentDraws,
    map_ofFintype_filter, hpush1]
  simp only [ite_sum_push, Finset.sum_filter, if_zeroOn_collapsed]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_congr rfl (fun ys _ => prod_ite_zeroOn k f ys Λ)]
  trans ∏ _j : Fin (2 * k), ∑ y, (if zeroOn y Λ then (f y).toReal else 0)
  · exact (Fintype.prod_sum
      (fun (_ : Fin (2 * k)) (y : Haplotype L) =>
        if zeroOn y Λ then (f y).toReal else 0)).symm
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The zero-sample proportion is the count ratio and maximizes the likelihood. -/
private theorem zeroSample_isMaxOn {L n : ℕ} (z : Fin n → Haplotype L) (hn : 0 < n)
    (Λ : Finset (Fin L)) :
    sampleProportion (zeroSample z Λ) = (zeroCount z Λ : ℝ) / n ∧
      IsMaxOn (bernoulliLikelihood (zeroSample z Λ)) (Set.Icc (0 : ℝ) 1)
        (sampleProportion (zeroSample z Λ)) := by
  constructor
  · rfl
  · intro θ hθ
    exact bernoulliLikelihood_le (zeroSample z Λ) hn hθ

/-- The per-outcome counts sum to the sample size. -/
private theorem count_sum_eq {L n : ℕ} (z : Fin n → Haplotype L) :
    ∑ y : Haplotype L, (Finset.univ.filter (fun i => z i = y)).card = n := by
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := z) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

/-- The empirical law of a sample: outcome `y` gets its observed frequency. -/
private noncomputable def empPMF {L n : ℕ} (z : Fin n → Haplotype L) (hn : 0 < n) :
    PMF (Haplotype L) :=
  PMF.ofFintype
    (fun y => ENNReal.ofReal
      (((Finset.univ.filter (fun i => z i = y)).card : ℝ) / n))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun y _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      have hsum : ∑ y : Haplotype L,
          (((Finset.univ.filter (fun i => z i = y)).card : ℝ) / n) = 1 := by
        rw [← Finset.sum_div]
        have hcard : ∑ y : Haplotype L,
            ((Finset.univ.filter (fun i => z i = y)).card : ℝ) = n := by
          exact_mod_cast count_sum_eq z
        rw [hcard]
        exact div_self (by exact_mod_cast ne_of_gt hn)
      rw [hsum, ENNReal.ofReal_one])

/-- The empirical law takes value `count / n` on each outcome. -/
private theorem empPMF_apply_toReal {L n : ℕ} (z : Fin n → Haplotype L)
    (hn : 0 < n) (y : Haplotype L) :
    ((empPMF z hn : PMF (Haplotype L)) y).toReal
      = ((Finset.univ.filter (fun i => z i = y)).card : ℝ) / n := by
  simp only [empPMF, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- A `PMF`'s real values sum to one. -/
private theorem pmf_toReal_sum {α : Type*} [Fintype α] (Q : PMF α) :
    ∑ y, (Q y).toReal = 1 := by
  have h : (∑ y, Q y) = 1 := by
    simpa only [tsum_fintype] using Q.tsum_coe
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_sum (fun y _ => PMF.apply_ne_top _ _)] at h2
  simpa using h2

/-- A sum over the sample groups by outcome into counts times values. -/
private theorem sum_group_count {L n : ℕ} (z : Fin n → Haplotype L)
    (h : Haplotype L → ℝ) :
    ∑ i, h (z i)
      = ∑ y, ((Finset.univ.filter (fun i => z i = y)).card : ℝ) * h y := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ) (g := z) (fun _ _ => Finset.mem_univ _)
    (fun i : Fin n => h (z i))
  symm
  calc ∑ y, ((Finset.univ.filter (fun i => z i = y)).card : ℝ) * h y
      = ∑ y, ∑ i ∈ Finset.univ.filter (fun i => z i = y), h (z i) := by
        apply Finset.sum_congr rfl
        intro y _
        have hcongr : ∀ i ∈ Finset.univ.filter (fun i => z i = y),
            h (z i) = h y := by
          intro i hi
          rw [(Finset.mem_filter.mp hi).2]
        rw [Finset.sum_congr rfl hcongr]
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ i, h (z i) := hfib

/-- Each outcome's log-likelihood gap is bounded by its linear gap. -/
private theorem log_gap_le {L n : ℕ} (z : Fin n → Haplotype L) (hn : 0 < n)
    (Q : PMF (Haplotype L)) (hQ : ∀ i, Q (z i) ≠ 0) (y : Haplotype L) :
    ((Finset.univ.filter (fun i => z i = y)).card : ℝ)
        * (Real.log ((Q y).toReal)
          - Real.log (((Finset.univ.filter (fun i => z i = y)).card : ℝ) / n))
      ≤ n * (Q y).toReal - (Finset.univ.filter (fun i => z i = y)).card := by
  by_cases hy : (Finset.univ.filter (fun i => z i = y)).card = 0
  · rw [hy]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    exact mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  · have hpos : 0 < (((Finset.univ.filter (fun i => z i = y)).card : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hy
    have hex : ∃ i, z i = y := by
      have hne : (Finset.univ.filter (fun i : Fin n => z i = y)).Nonempty :=
        Finset.card_pos.mp (Nat.pos_of_ne_zero hy)
      obtain ⟨i, hi⟩ := hne
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩
    obtain ⟨i0, hi0⟩ := hex
    have hQy : Q y ≠ 0 := by
      rw [← hi0]
      exact hQ i0
    have hqpos : 0 < (Q y).toReal :=
      ENNReal.toReal_pos hQy (PMF.apply_ne_top _ _)
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hppos : 0 < (((Finset.univ.filter (fun i => z i = y)).card : ℝ) / n) :=
      div_pos hpos hnR
    have hlog : Real.log ((Q y).toReal)
        - Real.log (((Finset.univ.filter (fun i => z i = y)).card : ℝ) / n)
        = Real.log ((Q y).toReal
          / (((Finset.univ.filter (fun i => z i = y)).card : ℝ) / n)) := by
      rw [Real.log_div (ne_of_gt hqpos) (ne_of_gt hppos)]
    have hle : Real.log ((Q y).toReal
          / (((Finset.univ.filter (fun i => z i = y)).card : ℝ) / n))
        ≤ (Q y).toReal / (((Finset.univ.filter (fun i => z i = y)).card : ℝ) / n)
          - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hqpos hppos)
    have hmul : ((Finset.univ.filter (fun i => z i = y)).card : ℝ)
        * (Real.log ((Q y).toReal)
          - Real.log (((Finset.univ.filter (fun i => z i = y)).card : ℝ) / n))
        ≤ ((Finset.univ.filter (fun i => z i = y)).card : ℝ)
          * ((Q y).toReal
            / (((Finset.univ.filter (fun i => z i = y)).card : ℝ) / n) - 1) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hpos)
      rw [hlog]
      exact hle
    have heq : ((Finset.univ.filter (fun i => z i = y)).card : ℝ)
        * ((Q y).toReal
          / (((Finset.univ.filter (fun i => z i = y)).card : ℝ) / n) - 1)
        = n * (Q y).toReal - (Finset.univ.filter (fun i => z i = y)).card := by
      have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
      have hc0 : (((Finset.univ.filter (fun i => z i = y)).card : ℕ) : ℝ) ≠ 0 :=
        ne_of_gt hpos
      have hpn0 : (((Finset.univ.filter (fun i => z i = y)).card : ℝ) / n) ≠ 0 :=
        div_ne_zero hc0 hn0
      field_simp
    rw [heq] at hmul
    exact hmul

/-- The empirical law maximizes the likelihood over all laws. -/
private theorem empPMF_isMaxOn {L n : ℕ} (z : Fin n → Haplotype L) (hn : 0 < n) :
    IsMaxOn (fun g : PMF (Haplotype L) => ∏ i, g (z i)) Set.univ
      (empPMF z hn) := by
  classical
  rw [isMaxOn_univ_iff]
  intro Q
  by_cases h0 : ∃ i, Q (z i) = 0
  · obtain ⟨i0, hi0⟩ := h0
    have hprod : ∏ i, Q (z i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i0) hi0
    rw [hprod]
    exact bot_le
  · have hQ : ∀ i, Q (z i) ≠ 0 := fun i hi => h0 ⟨i, hi⟩
    have hQtop : ∏ i, Q (z i) ≠ ⊤ :=
      ENNReal.prod_ne_top (fun i _ => PMF.apply_ne_top _ _)
    have hGtop : ∏ i, (empPMF z hn : PMF (Haplotype L)) (z i) ≠ ⊤ :=
      ENNReal.prod_ne_top (fun i _ => PMF.apply_ne_top _ _)
    rw [← ENNReal.toReal_le_toReal hQtop hGtop]
    rw [ENNReal.toReal_prod, ENNReal.toReal_prod]
    have hQpos : ∀ i, 0 < (Q (z i)).toReal := fun i =>
      ENNReal.toReal_pos (hQ i) (PMF.apply_ne_top _ _)
    have hGpos : ∀ i,
        0 < (((empPMF z hn : PMF (Haplotype L)) (z i)).toReal) := by
      intro i
      rw [empPMF_apply_toReal]
      have hmem : i ∈ Finset.univ.filter (fun j : Fin n => z j = z i) := by
        simp
      have hcard : 0 < ((Finset.univ.filter
          (fun j : Fin n => z j = z i)).card : ℝ) := by
        have hne : (Finset.univ.filter
            (fun j : Fin n => z j = z i)).Nonempty := ⟨i, hmem⟩
        have hpos := Finset.card_pos.mpr hne
        exact_mod_cast hpos
      exact div_pos hcard (by exact_mod_cast hn)
    have hlogQ : Real.log (∏ i, (Q (z i)).toReal)
        = ∑ i, Real.log ((Q (z i)).toReal) :=
      Real.log_prod (fun i _ => ne_of_gt (hQpos i))
    have hlogG : Real.log
          (∏ i, (((empPMF z hn : PMF (Haplotype L)) (z i)).toReal))
        = ∑ i, Real.log
          (((empPMF z hn : PMF (Haplotype L)) (z i)).toReal) :=
      Real.log_prod (fun i _ => ne_of_gt (hGpos i))
    have hgrpQ : ∑ i, Real.log ((Q (z i)).toReal)
        = ∑ y, ((Finset.univ.filter (fun i => z i = y)).card : ℝ)
          * Real.log ((Q y).toReal) :=
      sum_group_count z (fun y => Real.log ((Q y).toReal))
    have hgrpG : ∑ i, Real.log
          (((empPMF z hn : PMF (Haplotype L)) (z i)).toReal)
        = ∑ y, ((Finset.univ.filter (fun i => z i = y)).card : ℝ)
          * Real.log (((empPMF z hn : PMF (Haplotype L)) y).toReal) :=
      sum_group_count z
        (fun y => Real.log (((empPMF z hn : PMF (Haplotype L)) y).toReal))
    have hrewrite : ∀ y : Haplotype L,
        Real.log (((empPMF z hn : PMF (Haplotype L)) y).toReal)
          = Real.log (((Finset.univ.filter
            (fun i => z i = y)).card : ℝ) / n) := by
      intro y
      rw [empPMF_apply_toReal]
    have hlogle : Real.log (∏ i, (Q (z i)).toReal)
        ≤ Real.log (∏ i,
          (((empPMF z hn : PMF (Haplotype L)) (z i)).toReal)) := by
      rw [hlogQ, hlogG, hgrpQ, hgrpG]
      simp only [hrewrite]
      have hdiff : (∑ y, ((Finset.univ.filter (fun i => z i = y)).card : ℝ)
            * Real.log ((Q y).toReal))
          - (∑ y, ((Finset.univ.filter (fun i => z i = y)).card : ℝ)
            * Real.log (((Finset.univ.filter
              (fun i => z i = y)).card : ℝ) / n)) ≤ 0 := by
        rw [← Finset.sum_sub_distrib]
        calc ∑ y, (((Finset.univ.filter (fun i => z i = y)).card : ℝ)
                * Real.log ((Q y).toReal)
              - ((Finset.univ.filter (fun i => z i = y)).card : ℝ)
                * Real.log (((Finset.univ.filter
                  (fun i => z i = y)).card : ℝ) / n))
            ≤ ∑ y, (n * (Q y).toReal
              - (Finset.univ.filter (fun i => z i = y)).card) := by
              apply Finset.sum_le_sum
              intro y _
              rw [← mul_sub]
              exact log_gap_le z hn Q hQ y
          _ = 0 := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, pmf_toReal_sum]
              have hcardR : ∑ y : Haplotype L,
                  ((Finset.univ.filter (fun i => z i = y)).card : ℝ) = n := by
                exact_mod_cast count_sum_eq z
              rw [hcardR]
              simp
      linarith [hdiff]
    exact (Real.log_le_log_iff
      (Finset.prod_pos (fun i _ => hQpos i))
      (Finset.prod_pos (fun i _ => hGpos i))).mp hlogle

/-- The empirical law has zero-mass `zeroCount / n` on every `Λ`. -/
private theorem zeroMass_empPMF {L n : ℕ} (z : Fin n → Haplotype L) (hn : 0 < n)
    (Λ : Finset (Fin L)) :
    zeroMass (empPMF z hn) Λ = (zeroCount z Λ : ℝ) / n := by
  classical
  have hfib := Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ)
    (t := Finset.univ.filter (fun y => zeroOn y Λ)) (g := z)
  have hLHS : (∑ y ∈ Finset.univ.filter (fun y => zeroOn y Λ),
        (Finset.univ.filter (fun i => z i = y)).card)
      = (Finset.univ.filter
        (fun i => z i ∈ Finset.univ.filter (fun y => zeroOn y Λ))).card :=
    hfib
  have hRHS : (Finset.univ.filter
        (fun i => z i ∈ Finset.univ.filter (fun y => zeroOn y Λ))).card
      = zeroCount z Λ := by
    simp only [zeroCount]
    congr 1
    apply Finset.filter_congr
    intro i _
    constructor
    · intro h
      have hz : zeroOn (z i) Λ := (Finset.mem_filter.mp h).2
      simp only [zeroSample]
      rw [decide_eq_true_iff]
      exact hz
    · intro h
      simp only [zeroSample] at h
      have hz : zeroOn (z i) Λ := decide_eq_true_iff.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
  have hcard : ∑ y ∈ Finset.univ.filter (fun y => zeroOn y Λ),
      (Finset.univ.filter (fun i => z i = y)).card = zeroCount z Λ :=
    hLHS.trans hRHS
  simp only [zeroMass, zeroMoment, empPMF_apply_toReal]
  rw [← Finset.sum_filter, ← Finset.sum_div]
  congr 1
  exact_mod_cast hcard

/-- Being `false` on `Λ` means `Λ` is contained in the false-loci. -/
private theorem zeroOn_subset_zeroLoci {L : ℕ} (y : Haplotype L)
    (Λ : Finset (Fin L)) : zeroOn y Λ ↔ Λ ⊆ zeroLoci y := by
  simp only [zeroOn, zeroLoci, Finset.subset_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- The true-loci are the complement of the false-loci. -/
private theorem oneLoci_eq_sdiff {L : ℕ} (y : Haplotype L) :
    oneLoci y = Finset.univ \ zeroLoci y := by
  ext l
  simp only [oneLoci, zeroLoci, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff]
  constructor
  · intro h
    simp [h]
  · intro h
    cases hy : y l <;> simp_all

/-- Haplotypes are determined by their false-loci. -/
private theorem zeroLoci_injective {L : ℕ} :
    Function.Injective (zeroLoci : Haplotype L → Finset (Fin L)) := by
  intro y1 y2 h
  funext l
  have h1 : y1 l = false ↔ y2 l = false := by
    have m1 : l ∈ zeroLoci y1 ↔ y1 l = false := by simp [zeroLoci]
    have m2 : l ∈ zeroLoci y2 ↔ y2 l = false := by simp [zeroLoci]
    rw [← m1, ← m2, h]
  cases h1l : y1 l <;> cases h2l : y2 l <;> simp_all

/-- Every set of loci is some haplotype's false-loci. -/
private theorem zeroLoci_surjective {L : ℕ} :
    Function.Surjective (zeroLoci : Haplotype L → Finset (Fin L)) := by
  intro Z
  refine ⟨fun l => decide (l ∉ Z), ?_⟩
  ext l
  simp only [zeroLoci, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : l ∈ Z <;> simp [h]

/-- Haplotypes correspond bijectively to sets of loci. -/
private theorem zeroLoci_bijective {L : ℕ} :
    Function.Bijective (zeroLoci : Haplotype L → Finset (Fin L)) :=
  ⟨zeroLoci_injective, zeroLoci_surjective⟩

/-- The `K`-th root of the empirical zero-mass: the target moment function. -/
private noncomputable def rootMass {L n : ℕ} (z : Fin n → Haplotype L) (k : ℕ)
    (Λ : Finset (Fin L)) : ℝ :=
  Real.rpow ((zeroCount z Λ : ℝ) / n) (1 / (2 * k : ℝ))

/-- **Collapsed-data estimate of haplotype frequencies.** Estimate the frequency of haplotype `y`
on `L` biallelic loci from `n` collapsed pool vectors `z`. Each pool contains `k` diploid
individuals, hence `K = 2k` haplotypes. A collapsed vector is `true` at a locus exactly when
some haplotype in the pool carries the variant there. Let `Λ(y)` and `Λ'(y)` be the false and true
loci of `y`. For a set `A` of loci, take the real `K`-th root of the fraction of
pools that are false at every locus in `A`. Start with the root for `Λ(y)`.
For each `r` from `1` to `m = |Λ'(y)|`, add `(-1) ^ r` times the sum of the roots
for `Λ(y) ∪ S` over the `r`-element subsets `S` of `Λ'(y)`.
The sampling interpretation uses `n, k > 0`; the formula itself uses Lean's
conventions `x / 0 = 0` and `x ^ (0 : ℝ) = 1`.

Source: [A. Y. Kuk, X. Li, J. Xu and J. Xu, *An EM algorithm based on an internal list for
estimating haplotype distributions of rare variants from pooled genotype data*
(Methods, Eq. 1) (not read; unverified)][kuk2013internallist]. -/
noncomputable def mobeEst {L n : ℕ} (z : Fin n → Haplotype L) (k : ℕ)
    (y : Haplotype L) : ℝ :=
  let root (Λ : Finset (Fin L)) := Real.rpow ((zeroCount z Λ : ℝ) / n) (1 / (2 * k : ℝ))
  root (zeroLoci y) +
    ∑ r ∈ Finset.Icc 1 (oneLoci y).card,
      (-1 : ℝ) ^ r * ∑ S ∈ (oneLoci y).powersetCard r,
        root (zeroLoci y ∪ S)

/-- The estimate equals the alternating sum over all subsets of true-loci. -/
private theorem mobeEst_eq_powerset {L n : ℕ} (z : Fin n → Haplotype L)
    (k : ℕ) (y : Haplotype L) :
    mobeEst z k y = ∑ S ∈ (oneLoci y).powerset,
      (-1 : ℝ) ^ S.card * rootMass z k (zeroLoci y ∪ S) := by
  classical
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (oneLoci y).powerset) (t := Finset.range ((oneLoci y).card + 1))
    (g := Finset.card)
    (fun S hS => by
      have hsub : S ⊆ oneLoci y := Finset.mem_powerset.mp hS
      have hle : S.card ≤ (oneLoci y).card := Finset.card_le_card hsub
      simp only [Finset.mem_range]
      omega)
    (fun S => (-1 : ℝ) ^ S.card * rootMass z k (zeroLoci y ∪ S))
  have hbridge : ∀ r : ℕ,
      (∑ S ∈ (oneLoci y).powerset.filter (fun S => S.card = r),
        (-1 : ℝ) ^ S.card * rootMass z k (zeroLoci y ∪ S))
      = ∑ S ∈ (oneLoci y).powersetCard r,
        (-1 : ℝ) ^ S.card * rootMass z k (zeroLoci y ∪ S) := by
    intro r
    rw [← Finset.powersetCard_eq_filter]
  have hpart : ∑ S ∈ (oneLoci y).powerset,
        (-1 : ℝ) ^ S.card * rootMass z k (zeroLoci y ∪ S)
      = ∑ r ∈ Finset.range ((oneLoci y).card + 1),
        ∑ S ∈ (oneLoci y).powersetCard r,
          (-1 : ℝ) ^ S.card * rootMass z k (zeroLoci y ∪ S) := by
    calc ∑ S ∈ (oneLoci y).powerset,
            (-1 : ℝ) ^ S.card * rootMass z k (zeroLoci y ∪ S)
          = ∑ r ∈ Finset.range ((oneLoci y).card + 1),
            ∑ S ∈ (oneLoci y).powerset.filter (fun S => S.card = r),
              (-1 : ℝ) ^ S.card * rootMass z k (zeroLoci y ∪ S) := hfib.symm
        _ = ∑ r ∈ Finset.range ((oneLoci y).card + 1),
            ∑ S ∈ (oneLoci y).powersetCard r,
              (-1 : ℝ) ^ S.card * rootMass z k (zeroLoci y ∪ S) :=
          Finset.sum_congr rfl fun r _ => hbridge r
  have hsplit : Finset.range ((oneLoci y).card + 1)
      = insert 0 (Finset.Icc 1 (oneLoci y).card) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hpart, hsplit, Finset.sum_insert (by simp)]
  rw [Finset.powersetCard_zero]
  simp only [Finset.sum_singleton]
  simp only [mobeEst, Finset.card_empty, pow_zero, one_mul, Finset.union_empty]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hr : S.card = r := (Finset.mem_powersetCard.mp hS).2
  rw [hr, rootMass]

/-- The alternating sum over a subset interval detects equality. -/
private theorem alternating_interval_sum {L : ℕ} (Λ T : Finset (Fin L)) :
    (∑ Z ∈ Finset.univ.filter (fun Z => Λ ⊆ Z ∧ Z ⊆ T),
      (-1 : ℝ) ^ (T.card - Z.card)) = if T = Λ then 1 else 0 := by
  classical
  by_cases hsub : Λ ⊆ T
  · have hbij : (∑ Z ∈ Finset.univ.filter (fun Z => Λ ⊆ Z ∧ Z ⊆ T),
          (-1 : ℝ) ^ (T.card - Z.card))
        = ∑ D ∈ (T \ Λ).powerset, (-1 : ℝ) ^ D.card := by
      apply Finset.sum_bij (fun Z _ => T \ Z)
      · intro Z hZ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hZ
        obtain ⟨hΛZ, -⟩ := hZ
        rw [Finset.mem_powerset]
        intro x hx
        have hxT := (Finset.mem_sdiff.mp hx).1
        have hxnZ := (Finset.mem_sdiff.mp hx).2
        have hxnΛ : x ∉ Λ := fun hxΛ => hxnZ (hΛZ hxΛ)
        exact Finset.mem_sdiff.mpr ⟨hxT, hxnΛ⟩
      · intro Z1 h1 Z2 h2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        obtain ⟨-, h1T⟩ := h1
        obtain ⟨-, h2T⟩ := h2
        have e1 : T \ (T \ Z1) = Z1 := Finset.sdiff_sdiff_eq_self h1T
        have e2 : T \ (T \ Z2) = Z2 := Finset.sdiff_sdiff_eq_self h2T
        rw [heq] at e1
        exact e1.symm.trans e2
      · intro D hD
        have hsubD : D ⊆ T \ Λ := Finset.mem_powerset.mp hD
        refine ⟨T \ D, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro x hxΛ
            have hxT : x ∈ T := hsub hxΛ
            have hxnD : x ∉ D := by
              intro hxD
              have hxTL := hsubD hxD
              have hxnΛ := (Finset.mem_sdiff.mp hxTL).2
              exact hxnΛ hxΛ
            exact Finset.mem_sdiff.mpr ⟨hxT, hxnD⟩
          · exact Finset.sdiff_subset
        · have hDT : D ⊆ T := by
            intro x hxD
            have hxTL := hsubD hxD
            exact (Finset.mem_sdiff.mp hxTL).1
          exact Finset.sdiff_sdiff_eq_self hDT
      · intro Z hZ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hZ
        obtain ⟨-, hZT⟩ := hZ
        have hinter : Z ∩ T = Z := by
          ext x
          simp only [Finset.mem_inter]
          constructor
          · intro h
            exact h.1
          · intro hx
            exact ⟨hx, hZT hx⟩
        have hcard : (T \ Z).card = T.card - Z.card := by
          rw [Finset.card_sdiff, hinter]
        rw [hcard]
    have hps : (∑ D ∈ (T \ Λ).powerset, (-1 : ℝ) ^ D.card)
        = if T \ Λ = ∅ then 1 else 0 := by
      have h := Finset.sum_powerset_neg_one_pow_card (x := T \ Λ)
      have hR := congrArg (Int.cast : ℤ → ℝ) h
      push_cast at hR
      exact hR
    rw [hbij, hps]
    by_cases hTL : T \ Λ = ∅
    · by_cases hTΛ : T = Λ
      · rw [ite_eq_left hTL, ite_eq_left hTΛ]
      · have hsub2 : T ⊆ Λ := Finset.sdiff_eq_empty_iff_subset.mp hTL
        exact absurd (le_antisymm hsub2 hsub) hTΛ
    · by_cases hTΛ : T = Λ
      · rw [hTΛ, Finset.sdiff_self] at hTL
        exact absurd rfl hTL
      · rw [ite_eq_right hTL, ite_eq_right hTΛ]
  · have hempty : Finset.univ.filter (fun Z => Λ ⊆ Z ∧ Z ⊆ T) = ∅ := by
      ext Z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hcon
        obtain ⟨h1, h2⟩ := hcon
        exact absurd (h1.trans h2) hsub
      · intro h
        simp at h
    rw [hempty]
    simp only [Finset.sum_empty]
    have hne : T ≠ Λ := fun h => hsub (by rw [h])
    rw [ite_eq_right hne]

/-- For fixed `Z`, the subset sum reindexes by union with `Z`. -/
private theorem mobius_inner {L : ℕ} (Z : Finset (Fin L))
    (F : Finset (Fin L) → ℝ) :
    (∑ S ∈ (Finset.univ \ Z).powerset,
      (-1 : ℝ) ^ S.card * F (Z ∪ S))
    = ∑ T ∈ Finset.univ.powerset.filter (fun T => Z ⊆ T),
      (-1 : ℝ) ^ (T.card - Z.card) * F T := by
  classical
  apply Finset.sum_bij (fun S _ => Z ∪ S)
  · intro S hS
    have hsub : S ⊆ Finset.univ \ Z := Finset.mem_powerset.mp hS
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro x hx
      simp only [Finset.mem_union] at hx
      obtain hx | hx := hx
      · exact Finset.mem_univ x
      · exact (Finset.mem_sdiff.mp (hsub hx)).1
    · exact Finset.subset_union_left
  · intro S1 h1 S2 h2 heq
    have hsub1 : S1 ⊆ Finset.univ \ Z := Finset.mem_powerset.mp h1
    have hsub2 : S2 ⊆ Finset.univ \ Z := Finset.mem_powerset.mp h2
    have d1 : Disjoint Z S1 := by
      rw [Finset.disjoint_left]
      intro x hxZ hxS
      have hnx := (Finset.mem_sdiff.mp (hsub1 hxS)).2
      exact hnx hxZ
    have d2 : Disjoint Z S2 := by
      rw [Finset.disjoint_left]
      intro x hxZ hxS
      have hnx := (Finset.mem_sdiff.mp (hsub2 hxS)).2
      exact hnx hxZ
    have e1 : (Z ∪ S1) \ Z = S1 := Finset.union_sdiff_cancel_left d1
    have e2 : (Z ∪ S2) \ Z = S2 := Finset.union_sdiff_cancel_left d2
    rw [heq] at e1
    exact e1.symm.trans e2
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT
    obtain ⟨-, hZT⟩ := hT
    refine ⟨T \ Z, ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro x hx
      have hxnZ := (Finset.mem_sdiff.mp hx).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxnZ⟩
    · rw [Finset.union_comm]
      exact Finset.sdiff_union_of_subset hZT
  · intro S hS
    have hsub : S ⊆ Finset.univ \ Z := Finset.mem_powerset.mp hS
    have dj : Disjoint Z S := by
      rw [Finset.disjoint_left]
      intro x hxZ hxS
      have hnx := (Finset.mem_sdiff.mp (hsub hxS)).2
      exact hnx hxZ
    have hcard : S.card = (Z ∪ S).card - Z.card := by
      rw [Finset.card_union_of_disjoint dj]
      omega
    rw [hcard]

/-- Nested subset conditions combine into one conjunction. -/
private theorem if_subset_conj {L : ℕ} (Λ Z T : Finset (Fin L)) (c : ℝ) :
    (if Λ ⊆ Z then (if Z ⊆ T then c else 0) else 0)
    = (if Λ ⊆ Z ∧ Z ⊆ T then c else 0) := by
  by_cases h1 : Λ ⊆ Z <;> by_cases h2 : Z ⊆ T <;> simp [h1, h2]

/-- The estimate's zero-moment recovers the target on every `Λ`. -/
private theorem zeroMoment_mobeEst {L n : ℕ} (z : Fin n → Haplotype L)
    (k : ℕ) (Λ : Finset (Fin L)) :
    zeroMoment (mobeEst z k) Λ = rootMass z k Λ := by
  classical
  have hper : ∀ y : Haplotype L,
      (if zeroOn y Λ then mobeEst z k y else 0)
      = (if Λ ⊆ zeroLoci y then
        ∑ S ∈ (Finset.univ \ zeroLoci y).powerset,
          (-1 : ℝ) ^ S.card * rootMass z k (zeroLoci y ∪ S)
      else 0) := by
    intro y
    rw [zeroOn_subset_zeroLoci, mobeEst_eq_powerset, oneLoci_eq_sdiff]
    exact ite_congr_inst _ _ _ _
  have hreindex : (∑ y : Haplotype L,
        (if Λ ⊆ zeroLoci y then
          ∑ S ∈ (Finset.univ \ zeroLoci y).powerset,
            (-1 : ℝ) ^ S.card * rootMass z k (zeroLoci y ∪ S)
        else 0))
      = ∑ Z : Finset (Fin L),
        (if Λ ⊆ Z then
          ∑ S ∈ (Finset.univ \ Z).powerset,
            (-1 : ℝ) ^ S.card * rootMass z k (Z ∪ S)
        else 0) :=
    Function.Bijective.sum_comp zeroLoci_bijective
      (fun Z => if Λ ⊆ Z then
        ∑ S ∈ (Finset.univ \ Z).powerset,
          (-1 : ℝ) ^ S.card * rootMass z k (Z ∪ S)
      else 0)
  have hinner : ∀ Z : Finset (Fin L),
      (∑ S ∈ (Finset.univ \ Z).powerset,
        (-1 : ℝ) ^ S.card * rootMass z k (Z ∪ S))
      = ∑ T ∈ Finset.univ.powerset.filter (fun T => Z ⊆ T),
        (-1 : ℝ) ^ (T.card - Z.card) * rootMass z k T := by
    intro Z
    exact mobius_inner Z (rootMass z k)
  have hperT : ∀ T : Finset (Fin L),
      (∑ Z, if Λ ⊆ Z then
        (if Z ⊆ T then (-1 : ℝ) ^ (T.card - Z.card) * rootMass z k T else 0)
      else 0)
      = rootMass z k T * (if T = Λ then 1 else 0) := by
    intro T
    simp only [if_subset_conj]
    rw [← Finset.sum_filter, ← Finset.sum_mul, alternating_interval_sum]
    ring
  simp only [zeroMoment]
  rw [Finset.sum_congr rfl (fun y _ => hper y), hreindex]
  rw [Finset.sum_congr rfl (fun Z _ => by rw [hinner Z])]
  simp only [Finset.sum_filter]
  simp only [ite_sum_push]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun T _ => hperT T)]
  trans rootMass z k Λ * (if Λ = Λ then 1 else 0)
  · exact Finset.sum_eq_single Λ
      (fun T _ hne => by rw [ite_eq_right hne, mul_zero])
      (fun h => absurd (Finset.mem_powerset.mpr (Finset.subset_univ _)) h)
  · rw [ite_eq_left rfl, mul_one]

/-- **Collapsed-data haplotype reconstruction.** A haplotype on `L` loci is a vector
`y : Fin L → Bool` (`true` marks the variant allele), and `f` is the population law of a
haplotype. A pool of `k` diploid individuals holds `K = 2 * k` independent haplotypes of law
`f`; its collapsed vector is `true` exactly at the loci where at least one of them is `true`.
For a set `Λ` of loci, let `f₀(Λ)` and `g₀(Λ)` be the probabilities that a haplotype, and the
collapsed vector of a pool, are `false` at every locus of `Λ`. Then `g₀(Λ) = f₀(Λ) ^ K` for
every `Λ`.

Let `z₁, …, zₙ`, with `n > 0`, be collapsed vectors, and let `n₀(Λ)` be the number of them
that are `false` at every locus of `Λ`. For every `Λ`, `n₀(Λ) / n` is the sample proportion
of the indicators that `zᵢ` is `false` on `Λ`, and it maximizes their Bernoulli likelihood
over `[0, 1]`. Some law `ĝ` on collapsed vectors maximizes `∏ᵢ g(zᵢ)` over all laws `g` and
is `false` on every `Λ` with probability `n₀(Λ) / n`. Some real-valued function `f̂` on
haplotypes has, for every `Λ`, sum over the haplotypes `false` on `Λ` equal to the `K`-th
root of that probability of `ĝ`, and for every haplotype `y`, with `Λ(y)` and `Λ'(y)` the
loci where `y` is `false` and `true`,
`f̂(y) = (n₀(Λ(y)) / n) ^ (1 / K) +
∑_{r = 1}^{|Λ'(y)|} (-1) ^ r ∑_{S ⊆ Λ'(y), |S| = r} (n₀(Λ(y) ∪ S) / n) ^ (1 / K)`.
The positivity of `n` and `k` supplies the source's nonempty sample and pool.

Source: A. Y. Kuk, X. Li, J. Xu and J. Xu, "An EM algorithm based on an internal list
for estimating haplotype distributions of rare variants from pooled genotype data",
*BMC Genetics* 14:82 (2013), Methods, Eq. 1,
https://doi.org/10.1186/1471-2156-14-82, PMCID: PMC3847674. -/
public theorem collapsedHaplotypeMLE_spec (L n k : ℕ)
    (hn : 0 < n) (hk : 0 < k) (f : PMF (Haplotype L))
    (z : Fin n → Haplotype L) :
    (∀ Λ : Finset (Fin L),
      zeroMass (collapsedLaw k f) Λ = zeroMass f Λ ^ (2 * k)) ∧
    (∀ Λ : Finset (Fin L),
      sampleProportion (zeroSample z Λ) = (zeroCount z Λ : ℝ) / n ∧
      IsMaxOn (bernoulliLikelihood (zeroSample z Λ)) (Set.Icc (0 : ℝ) 1)
        (sampleProportion (zeroSample z Λ))) ∧
    ∃ ĝ : PMF (Haplotype L),
      IsMaxOn (fun g : PMF (Haplotype L) => ∏ i, g (z i)) Set.univ ĝ ∧
      (∀ Λ : Finset (Fin L), zeroMass ĝ Λ = (zeroCount z Λ : ℝ) / n) ∧
      ∃ fhat : Haplotype L → ℝ,
        (∀ Λ : Finset (Fin L),
          zeroMoment fhat Λ = Real.rpow (zeroMass ĝ Λ) (1 / (2 * k : ℝ))) ∧
        (∀ y : Haplotype L,
          fhat y = Real.rpow ((zeroCount z (zeroLoci y) : ℝ) / n)
              (1 / (2 * k : ℝ)) +
            ∑ r ∈ Finset.Icc 1 (oneLoci y).card,
              (-1 : ℝ) ^ r * ∑ S ∈ (oneLoci y).powersetCard r,
                Real.rpow ((zeroCount z (zeroLoci y ∪ S) : ℝ) / n)
                  (1 / (2 * k : ℝ)))
    := by
  have _ : 0 < k := hk
  refine ⟨fun Λ => zeroMass_collapsedLaw k f Λ,
    fun Λ => zeroSample_isMaxOn z hn Λ, ?_⟩
  refine ⟨empPMF z hn, empPMF_isMaxOn z hn, fun Λ => zeroMass_empPMF z hn Λ,
    ?_⟩
  refine ⟨mobeEst z k, ?_, fun y => rfl⟩
  intro Λ
  rw [zeroMass_empPMF z hn Λ]
  exact zeroMoment_mobeEst z k Λ

end WantedExt.Biology.CollapsedHaplotypeMLEWanted
