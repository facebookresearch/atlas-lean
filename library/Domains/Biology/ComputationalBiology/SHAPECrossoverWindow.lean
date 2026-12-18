/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.Probing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Crossover in the SHAPE-directed Nussinov–Jacobson model

Torin Greenwood and Christine E. Heitsch, *Deconvolving RNA Base Pairing Signals*, §4,
equation (2), Lemmas 2–3 and Theorem 1. A profile records the paired status of each
nucleotide, not the identity of its partner. The independent-site model samples approximate
profiles, not noncrossing matchings. Ensemble entries are labeled states: different states
may have the same profile. The list of competitors omits the two distinguished states.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.ComputationalBiology.SHAPECrossoverWindow

open Set Filter MeasureTheory
open Cslib.Bioinformatics.RNA

/-- A length-`n` pairing-status profile; `true` denotes a paired nucleotide. -/
abbrev Profile (n : ℕ) := Fin n → Bool

/-- The endpoint profile of a finite set of base pairs, restricted to the first `n` sites. -/
def endpointProfile (n : ℕ) (P : Finset (ℕ × ℕ)) : Profile n := fun i =>
  decide (∃ e ∈ P, e.1 = i.val ∨ e.2 = i.val)

/-- The noiseless signal of a profile is zero at paired sites and one at unpaired sites. -/
def signal {n : ℕ} (A : Profile n) (i : Fin n) : ℝ := if A i then 0 else 1

/-- For every finite pair set `P` and `i : Fin n`, its endpoint-profile signal at `i`
coincides with the RNA probing model's unpaired indicator. -/
theorem signal_endpointProfile {n : ℕ} (P : Finset (ℕ × ℕ)) (i : Fin n) :
    signal (endpointProfile n P) i = Probing.unpairedIndicator P i := by
  by_cases h : ∃ e ∈ P, e.1 = i.val ∨ e.2 = i.val <;>
    simp [signal, endpointProfile, Probing.unpairedIndicator, h]

/-- Number of paired nucleotides in a profile; each endpoint counts once. -/
def pairedCount {n : ℕ} (A : Profile n) : ℕ := ∑ i, if A i then 1 else 0

/-- Number of sites paired in `A` but not in `B`. -/
def pairedOnly {n : ℕ} (A B : Profile n) : ℕ := ∑ i, if A i && !B i then 1 else 0

/-- Number of sites whose paired status differs in `A` and `B`. -/
def differences {n : ℕ} (A B : Profile n) : ℕ := ∑ i, if A i = B i then 0 else 1

/-- The noiseless mixture of the two signals with respective real weights `p` and `1-p`. -/
noncomputable def mixedData {n : ℕ} (A B : Profile n) (p : ℝ) (i : Fin n) : ℝ :=
  p * signal A i + (1 - p) * signal B i

/-- For any profiles and `p ∈ [0,1]`, every mixed observation lies in `[0,1]`. -/
theorem mixedData_mem_Icc {n : ℕ} (A B : Profile n) {p : ℝ} (hp : p ∈ Icc 0 1) (i : Fin n) :
    mixedData A B p i ∈ Icc 0 1 := by
  obtain ⟨h₀, h₁⟩ := hp
  cases ha : A i <;> cases hb : B i <;> simp [mixedData, signal, ha, hb] <;> grind

/-- Greenwood–Heitsch (2): negative paired-site count plus `C` times the total absolute
signal discrepancy from `M`. The expression is defined for arbitrary real `C` and data. -/
noncomputable def energy {n : ℕ} (C : ℝ) (M : Fin n → ℝ) (A : Profile n) : ℝ :=
  -(pairedCount A : ℝ) + C * ∑ i, |signal A i - M i|

/-- For any profiles, real $C$, and $p \in [0,1]$, the mixed-data energy difference $E(A) - E(B)$ is
$\mathrm{bp}(B) - \mathrm{bp}(A) + C d (1 - 2p)$, where $\mathrm{bp}$ counts paired nucleotides
(each endpoint once) and $d$ counts nucleotides whose paired status differs (Lemma 2). -/
theorem energy_sub {n : ℕ} (A B : Profile n) (C : ℝ) {p : ℝ} (hp : p ∈ Icc 0 1) :
    energy C (mixedData A B p) A - energy C (mixedData A B p) B =
      (pairedCount B : ℝ) - pairedCount A + C * differences A B * (1 - 2 * p) := by
  obtain ⟨h₀, h₁⟩ := hp
  have h : (∑ i, (|signal A i - mixedData A B p i| - |signal B i - mixedData A B p i|)) =
      (differences A B : ℝ) * (1 - 2 * p) := by
    simp only [differences, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    cases ha : A i <;> cases hb : B i <;>
      simp [signal, mixedData, ha, hb, abs_of_nonneg h₀, abs_of_nonneg (sub_nonneg.mpr h₁)] <;>
      grind [abs_of_nonneg, abs_of_nonpos]
  rw [Finset.sum_sub_distrib] at h
  unfold energy
  linear_combination C * h

/-- The algebraic crossover abscissa of Lemma 2, $\frac12 + \frac{1}{2C} - \frac{b}{Cd}$, where $b$
is the number of sites paired in $A$ but not in $B$ and $d$ the number of sites whose paired status
differs; it is not clipped to $[0,1]$ and is used for positive $C$ and positive $d$. -/
noncomputable def crossover {n : ℕ} (C : ℝ) (A B : Profile n) : ℝ :=
  1 / 2 + 1 / (2 * C) - pairedOnly A B / (C * differences A B)

private theorem centered_gap {n : ℕ} (A B : Profile n) {C p : ℝ} (hC : 0 < C)
    (hd : 0 < differences A B) (hp : p ∈ Icc 0 1) :
    energy C (mixedData A B p) A - energy C (mixedData A B p) B =
      2 * C * differences A B * (crossover C A B - p) := by
  have hc : pairedCount B + (pairedOnly A B + pairedOnly A B) =
      pairedCount A + differences A B := by
    simp only [pairedCount, pairedOnly, differences, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases A i <;> cases B i <;> decide
  have hr : (pairedCount B : ℝ) + (pairedOnly A B + (pairedOnly A B : ℝ)) =
      pairedCount A + (differences A B : ℝ) := by exact_mod_cast hc
  have hd' : (differences A B : ℝ) ≠ 0 := by positivity
  rw [energy_sub A B C hp, crossover,
    show (pairedCount B : ℝ) = pairedCount A + (differences A B : ℝ) - 2 * pairedOnly A B by
      linarith]
  field_simp [hC.ne', hd']
  ring

/-- Unnormalized Boltzmann weight at real parameters `C, RT` and data `M`; thermal
interpretation takes `RT > 0`. -/
noncomputable def weight {n : ℕ} (C RT : ℝ) (M : Fin n → ℝ) (A : Profile n) : ℝ :=
  Real.exp (-energy C M A / RT)

/-- The two distinguished probabilities at mixture `p`, normalized over those two states
and every entry of the list `L` of additional states. -/
noncomputable def prediction {n : ℕ} (C RT : ℝ) (A B : Profile n) (p : ℝ)
    (L : List (Profile n)) : ℝ × ℝ :=
  let w := weight C RT (mixedData A B p)
  let Z := w A + w B + (L.map w).sum
  (w A / Z, w B / Z)

private theorem other_nonneg {n : ℕ} (C RT : ℝ) (M : Fin n → ℝ) (L : List (Profile n)) :
    0 ≤ (L.map (weight C RT M)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => exact add_nonneg (Real.exp_pos _).le ih

private theorem odds {n : ℕ} (A B : Profile n) (L : List (Profile n)) {C RT p : ℝ}
    (hC : 0 < C) (hd : 0 < differences A B) (hp : p ∈ Icc 0 1) :
    (prediction C RT A B p L).1 / (prediction C RT A B p L).2 =
      Real.exp (2 * C * differences A B * (p - crossover C A B) / RT) := by
  let w := weight C RT (mixedData A B p)
  have hZ : 0 < w A + w B + (L.map w).sum :=
    add_pos_of_pos_of_nonneg (add_pos (Real.exp_pos _) (Real.exp_pos _)) (other_nonneg ..)
  change (w A / _) / (w B / _) = _
  rw [div_div_div_cancel_right₀ hZ.ne']
  unfold w weight
  rw [← Real.exp_sub]
  congr 1
  linear_combination -(centered_gap A B hC hd hp) / RT

private theorem second_pos {n : ℕ} (A B : Profile n) (L : List (Profile n)) (C RT p : ℝ) :
    0 < (prediction C RT A B p L).2 :=
  div_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg
    (add_pos (Real.exp_pos _) (Real.exp_pos _)) (other_nonneg ..))

/-- For any competitor list, `C, RT > 0`, positive discordant-site count and `p ∈ [0,1]`,
the probabilities tie exactly at the algebraic crossover, and the first state is more
likely exactly above it and less likely exactly below it (Greenwood–Heitsch, Lemma 2). -/
theorem crossover_order {n : ℕ} (A B : Profile n) (L : List (Profile n)) {C RT p : ℝ}
    (hC : 0 < C) (hRT : 0 < RT) (hd : 0 < differences A B) (hp : p ∈ Icc 0 1) :
    let P := prediction C RT A B p L
    (P.1 = P.2 ↔ p = crossover C A B) ∧
      (P.2 < P.1 ↔ crossover C A B < p) ∧ (P.1 < P.2 ↔ p < crossover C A B) := by
  dsimp only
  have h := odds (RT := RT) A B L hC hd hp
  have hb := second_pos A B L C RT p
  have hs : 0 < 2 * C * (differences A B : ℝ) := by positivity
  constructor
  · rw [← div_eq_one_iff_eq hb.ne', h, Real.exp_eq_one_iff]
    simp [hRT.ne', hs.ne', sub_eq_zero]
  constructor
  · rw [← one_lt_div hb, h, Real.one_lt_exp_iff]
    rw [div_pos_iff_of_pos_right hRT, mul_pos_iff_of_pos_left hs, sub_pos]
  · rw [← div_lt_one hb, h, Real.exp_lt_one_iff]
    constructor
    · intro hn
      by_contra! he
      exact (not_lt_of_ge (div_nonneg (mul_nonneg hs.le (sub_nonneg.mpr he)) hRT.le)) hn
    · intro h
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs (sub_neg.mpr h)) hRT

/-- At positive `C, RT` and positive discordance, the odds of `A` against `B` for any
competitor list are strictly increasing on the physical mixture interval `[0,1]`. -/
theorem strictMonoOn_odds {n : ℕ} (A B : Profile n) (L : List (Profile n)) {C RT : ℝ}
    (hC : 0 < C) (hRT : 0 < RT) (hd : 0 < differences A B) :
    StrictMonoOn (fun p => (prediction C RT A B p L).1 / (prediction C RT A B p L).2)
      (Icc 0 1) := by
  intro p hp q hq hpq
  dsimp only
  rw [odds A B L hC hd hp, odds A B L hC hd hq, Real.exp_lt_exp]
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (sub_lt_sub_right hpq _) (by positivity)) hRT

/-- The Greenwood–Heitsch crossover window for `A, B` and any competitor list `L`:
physical ratios at which both normalized probabilities are at least one tenth. -/
noncomputable def window {n : ℕ} (C RT : ℝ) (A B : Profile n) (L : List (Profile n)) : Set ℝ :=
  {p ∈ Icc 0 1 | 1 / 10 ≤ (prediction C RT A B p L).1 ∧ 1 / 10 ≤ (prediction C RT A B p L).2}

/-- For arbitrary real parameters, any profiles and competitor list, $p$ lies in the window if and
only if $p \in [0,1]$ and the competitors' total Boltzmann weight is at most both $9w_A - w_B$ and
$9w_B - w_A$, where $w_A, w_B$ are the Boltzmann weights of $A$ and $B$, all evaluated on the same
mixed data. -/
theorem mem_window_iff {n : ℕ} (A B : Profile n) (L : List (Profile n)) (C RT p : ℝ) :
    let w := weight C RT (mixedData A B p)
    p ∈ window C RT A B L ↔
      p ∈ Icc 0 1 ∧ (L.map w).sum ≤ min (9 * w A - w B) (9 * w B - w A) := by
  dsimp only
  let w := weight C RT (mixedData A B p)
  have hZ : 0 < w A + w B + (L.map w).sum :=
    add_pos_of_pos_of_nonneg (add_pos (Real.exp_pos _) (Real.exp_pos _)) (other_nonneg ..)
  change (_ ∧ (1 / 10 ≤ w A / _ ∧ 1 / 10 ≤ w B / _)) ↔ _
  rw [le_div_iff₀ hZ, le_div_iff₀ hZ, le_min_iff]
  constructor <;> rintro ⟨hp, h₁, h₂⟩ <;> refine ⟨hp, ?_, ?_⟩ <;> linarith

/-- The half-width $RT\ln 9/(2Cd)$ of the odds interval of Lemma 3, where $d$ is the number of sites
whose paired status differs; it is used at positive $C$, $RT$ and $d$. -/
noncomputable def radius {n : ℕ} (C RT : ℝ) (A B : Profile n) : ℝ :=
  RT * Real.log 9 / (2 * C * differences A B)

private theorem odds_band {n : ℕ} (A B : Profile n) {C RT p : ℝ} (hC : 0 < C)
    (hRT : 0 < RT) (hd : 0 < differences A B) (hp : p ∈ Icc 0 1) :
    let w := weight C RT (mixedData A B p)
    (w A ≤ 9 * w B ∧ w B ≤ 9 * w A) ↔
      p ∈ Icc (crossover C A B - radius C RT A B) (crossover C A B + radius C RT A B) := by
  let a := -energy C (mixedData A B p) A / RT
  let b := -energy C (mixedData A B p) B / RT
  have hn : Real.exp (Real.log 9) = 9 := Real.exp_log (by norm_num)
  have h (x y : ℝ) : Real.exp x ≤ 9 * Real.exp y ↔ x - y ≤ Real.log 9 := by
    calc
      _ ↔ Real.exp x ≤ Real.exp (Real.log 9 + y) := by rw [Real.exp_add, hn]
      _ ↔ _ := Real.exp_le_exp.trans (by constructor <;> intro h <;> linarith)
  let s := 2 * C * (differences A B : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hg : (a - b) * RT = s * (p - crossover C A B) := by
    dsimp [a, b, s]
    field_simp [hRT.ne']
    linarith [centered_gap A B hC hd hp]
  change (Real.exp a ≤ 9 * Real.exp b ∧ Real.exp b ≤ 9 * Real.exp a) ↔
    (crossover C A B - RT * Real.log 9 / s ≤ p ∧ p ≤ crossover C A B + RT * Real.log 9 / s)
  have lower : crossover C A B - RT * Real.log 9 / s ≤ p ↔
      (crossover C A B - p) * s ≤ RT * Real.log 9 := by
    rw [← le_div_iff₀ hs]
    constructor <;> intro h <;> linarith
  have upper : p ≤ crossover C A B + RT * Real.log 9 / s ↔
      (p - crossover C A B) * s ≤ RT * Real.log 9 := by
    rw [← le_div_iff₀ hs]
    constructor <;> intro h <;> linarith
  have scale (x : ℝ) : x ≤ Real.log 9 ↔ x * RT ≤ Real.log 9 * RT :=
    (mul_le_mul_iff_of_pos_right hRT).symm
  rw [h, h, lower, upper, scale (a-b), scale (b-a)]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith only [hg, h₁, h₂]

/-- For $C, RT > 0$, positive $d$ (the number of sites whose paired status differs) and any
competitor list, the ten-percent window is contained in the interval of radius $RT\ln 9/(2Cd)$ about
the algebraic crossover. -/
theorem window_subset {n : ℕ} (A B : Profile n) (L : List (Profile n)) {C RT : ℝ}
    (hC : 0 < C) (hRT : 0 < RT) (hd : 0 < differences A B) :
    window C RT A B L ⊆ Icc (crossover C A B - radius C RT A B)
      (crossover C A B + radius C RT A B) := by
  intro p hp
  obtain ⟨hi, hm⟩ := (mem_window_iff A B L C RT p).mp hp
  have h₁ := (le_min_iff.mp hm).1
  have h₂ := (le_min_iff.mp hm).2
  have h₃ := other_nonneg C RT (mixedData A B p) L
  apply (odds_band A B hC hRT hd hi).mp
  constructor <;> linarith

/-- For $C, RT > 0$ and positive $d$ (the number of sites whose paired status differs), with no
other states the window is exactly $[\max(0, p^* - r), \min(1, p^* + r)]$, where $p^*$ is the
algebraic crossover and $r = RT\ln 9/(2Cd)$; both probability thresholds are included. -/
theorem window_nil {n : ℕ} (A B : Profile n) {C RT : ℝ} (hC : 0 < C) (hRT : 0 < RT)
    (hd : 0 < differences A B) : window C RT A B [] =
      Icc (max 0 (crossover C A B - radius C RT A B))
        (min 1 (crossover C A B + radius C RT A B)) := by
  ext p
  rw [← Icc_inter_Icc]
  constructor
  · intro h
    exact ⟨h.1, window_subset A B [] hC hRT hd h⟩
  · rintro ⟨hp, hw⟩
    obtain ⟨h₁, h₂⟩ := (odds_band A B hC hRT hd hp).mpr hw
    apply (mem_window_iff A B [] C RT p).mpr
    exact ⟨hp, le_min (by simpa using sub_nonneg.mpr h₂) (by simpa using sub_nonneg.mpr h₁)⟩

/-- For $C, RT > 0$ and positive $d$ (the number of sites whose paired status differs), the length
of the window in the two-state ensemble is the positive part of
$\min(1, p^* + r) - \max(0, p^* - r)$, where $p^*$ is the algebraic crossover and
$r = RT\ln 9/(2Cd)$; it is zero when the endpoints are reversed. -/
theorem window_length_nil {n : ℕ} (A B : Profile n) {C RT : ℝ} (hC : 0 < C) (hRT : 0 < RT)
    (hd : 0 < differences A B) : volume (window C RT A B []) =
      ENNReal.ofReal (min 1 (crossover C A B + radius C RT A B) -
        max 0 (crossover C A B - radius C RT A B)) := by
  rw [window_nil A B hC hRT hd, Real.volume_Icc]

/-- For $C, RT > 0$, positive $d$ (the number of sites whose paired status differs) and any
competitors, the Lebesgue length of the crossover window is at most $RT\ln 9/(Cd)$
(Greenwood–Heitsch, Lemma 3). -/
theorem window_length_le {n : ℕ} (A B : Profile n) (L : List (Profile n)) {C RT : ℝ}
    (hC : 0 < C) (hRT : 0 < RT) (hd : 0 < differences A B) :
    volume (window C RT A B L) ≤ ENNReal.ofReal (RT * Real.log 9 / (C * differences A B)) := by
  apply (measure_mono (window_subset A B L hC hRT hd)).trans
  rw [Real.volume_Icc]
  apply le_of_eq
  congr 1
  unfold radius
  ring

/-- Total variation from the law assigning masses `p` and `1-p` to the two distinguished
states, for `p ∈ [0,1]`. All remaining states have target mass zero, so their total absolute
discrepancy is their joint predicted mass. The expression is total in the real parameters. -/
noncomputable def ratioTV {n : ℕ} (C RT : ℝ) (A B : Profile n) (p : ℝ)
    (L : List (Profile n)) : ℝ :=
  let P := prediction C RT A B p L
  (|p - P.1| + |1 - p - P.2| + (1 - P.1 - P.2)) / 2

/-- For any profiles, real parameters, mixture ratio and competitor list, the mass left after
subtracting the two distinguished probabilities is the normalized sum of competitor weights. -/
theorem prediction_residual {n : ℕ} (C RT : ℝ) (A B : Profile n) (p : ℝ)
    (L : List (Profile n)) :
    let w := weight C RT (mixedData A B p)
    let P := prediction C RT A B p L
    1 - P.1 - P.2 = (L.map w).sum / (w A + w B + (L.map w).sum) := by
  let w := weight C RT (mixedData A B p)
  let Z := w A + w B + (L.map w).sum
  have hZ : 0 < Z :=
    add_pos_of_pos_of_nonneg (add_pos (Real.exp_pos _) (Real.exp_pos _)) (other_nonneg ..)
  change 1 - w A / Z - w B / Z = (L.map w).sum / Z
  field_simp [hZ.ne']
  dsimp [Z]
  ring

/-- With no competitors, for any profiles, real parameters and ratio, the total variation
expression reduces to the absolute discrepancy of the first probability from the ratio. -/
theorem ratioTV_nil {n : ℕ} (C RT : ℝ) (A B : Profile n) (p : ℝ) :
    ratioTV C RT A B p [] = |p - (prediction C RT A B p []).1| := by
  let P := prediction C RT A B p []
  have hz : 1 - P.1 - P.2 = 0 := by simpa [P] using prediction_residual C RT A B p []
  change (|p - P.1| + |1 - p - P.2| + (1 - P.1 - P.2)) / 2 = _
  rw [hz, show 1 - p - P.2 = -(p - P.1) by linarith, abs_neg]
  ring

/-- At fixed parameters and competitor list, at least one physical mixing ratio has total
variation error at least one quarter. -/
def HasBadRatio {n : ℕ} (C RT : ℝ) (A B : Profile n) (L : List (Profile n)) : Prop :=
  ∃ p ∈ Icc 0 1, 1 / 4 ≤ ratioTV C RT A B p L

private theorem badRatio_of_width_lt {n : ℕ} (A B : Profile n) (L : List (Profile n)) {C RT : ℝ}
    (hC : 0 < C) (hRT : 0 < RT) (hd : 0 < differences A B)
    (hw : RT * Real.log 9 / (C * differences A B) < 3 / 10) : HasBadRatio C RT A B L := by
  by_contra h
  unfold HasBadRatio at h
  push Not at h
  have inside (p : ℝ) (hp : p ∈ Icc (7 / 20) (13 / 20)) : p ∈ window C RT A B L := by
    obtain ⟨hp₀, hp₁⟩ := hp
    have hi : p ∈ Icc 0 1 := ⟨by linarith, by linarith⟩
    have ht := h p hi
    let P := prediction C RT A B p L
    change (|p - P.1| + |1 - p - P.2| + (1 - P.1 - P.2)) / 2 < 1 / 4 at ht
    refine ⟨hi, ?_, ?_⟩
    · change 1 / 10 ≤ P.1
      linarith [le_abs_self (p - P.1), neg_le_abs (1 - p - P.2)]
    · change 1 / 10 ≤ P.2
      linarith [neg_le_abs (p - P.1), le_abs_self (1 - p - P.2)]
  have hlo := (window_subset A B L hC hRT hd (inside (7/20) (by norm_num [mem_Icc]))).1
  have hhi := (window_subset A B L hC hRT hd (inside (13/20) (by norm_num [mem_Icc]))).2
  have hr : 2 * radius C RT A B = RT * Real.log 9 / (C * differences A B) := by
    unfold radius
    ring
  linarith

/-- The one-site Bernoulli average with paired weight `q` and unpaired weight `1-q`,
interpreted as an expectation when `q ∈ [0,1]`. -/
def siteMean (q : ℝ) (f : Bool → ℝ) : ℝ := (1 - q) * f false + q * f true

/-- Finite product expectation for two length-`n` random profiles: at each site two independent
Bernoulli trials pick paired status with probability `q`, independently of the remaining sites.
The recurrence takes any real `q`; it is a probability expectation for `q ∈ [0,1]`. -/
noncomputable def pairMean (q : ℝ) : (n : ℕ) → (Profile n → Profile n → ℝ) → ℝ
  | 0, f => f Fin.elim0 Fin.elim0
  | n + 1, f => siteMean q fun a => siteMean q fun b =>
      pairMean q n fun A B => f (Fin.cons a A) (Fin.cons b B)

private theorem pairMean_const (q c : ℝ) (n : ℕ) : pairMean q n (fun _ _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pairMean, siteMean, ih]; ring

private theorem pairMean_mul (q c : ℝ) (n : ℕ) (f : Profile n → Profile n → ℝ) :
    pairMean q n (fun A B => c * f A B) = c * pairMean q n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pairMean, siteMean, ih]; ring

private theorem siteMean_mono {q : ℝ} (hq : q ∈ Icc 0 1) {f g : Bool → ℝ} (h : ∀ a, f a ≤ g a) :
    siteMean q f ≤ siteMean q g :=
  add_le_add (mul_le_mul_of_nonneg_left (h false) (sub_nonneg.mpr hq.2))
    (mul_le_mul_of_nonneg_left (h true) hq.1)

private theorem pairMean_mono {q : ℝ} (hq : q ∈ Icc 0 1) (n : ℕ)
    (f g : Profile n → Profile n → ℝ) (h : ∀ A B, f A B ≤ g A B) :
    pairMean q n f ≤ pairMean q n g := by
  induction n with
  | zero => exact h _ _
  | succ n ih => exact siteMean_mono hq fun a => siteMean_mono hq fun b => ih _ _ fun A B => h _ _

private theorem differences_cons {n : ℕ} (a b : Bool) (A B : Profile n) :
    differences (Fin.cons a A) (Fin.cons b B) = (if a = b then 0 else 1) + differences A B := by
  unfold differences
  rw [Fin.sum_univ_succ]
  simp

private theorem pairMean_discount (q : ℝ) (n : ℕ) :
    pairMean q n (fun A B => (1/2 : ℝ) ^ differences A B) = (1 - q * (1 - q)) ^ n := by
  induction n with
  | zero => simp [pairMean, differences]
  | succ n ih =>
    have step (a b : Bool) : pairMean q n (fun A B =>
        (1/2 : ℝ) ^ differences (Fin.cons a A) (Fin.cons b B)) =
        (1/2 : ℝ) ^ (if a = b then 0 else 1 : ℕ) * (1 - q * (1-q)) ^ n := by
      simp only [differences_cons, pow_add, pairMean_mul, ih]
    simp only [pairMean, siteMean, step, pow_succ]
    norm_num
    ring

open Classical in
/-- Greenwood–Heitsch's `Pₙ`: the complement of the product probability that **all** physical
ratios have error below one quarter. The two profiles are drawn independently, with pairing
probability `q ∈ [0,1]`; `L A B` lists the competing states for that pair. -/
noncomputable def failureProbability (q C RT : ℝ) (n : ℕ)
    (L : Profile n → Profile n → List (Profile n)) : ℝ :=
  1 - pairMean q n (fun A B => if HasBadRatio C RT A B (L A B) then 0 else 1)

/-- Greenwood–Heitsch, Theorem 1: for fixed `0 < q < 1`, `C > 0`, `RT > 0`, and any
length- and pair-dependent lists of competitors, the probability that some physical ratio
has total variation error at least one quarter tends to one as the length tends to infinity.
Both approximate profiles have mutually independent Bernoulli(`q`) paired sites. -/
theorem asymptotic_nonreconstructibility {q C RT : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hC : 0 < C) (hRT : 0 < RT) (L : (n : ℕ) → Profile n → Profile n → List (Profile n)) :
    Tendsto (fun n => failureProbability q C RT n (L n)) atTop (nhds 1) := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_gt (RT * Real.log 9 / ((3/10) * C))
  have hK' := (div_lt_iff₀ (by positivity : 0 < (3/10 : ℝ) * C)).mp hK
  let r : ℝ := 1 - q * (1-q)
  have hr₀ : 0 ≤ r := by dsimp [r]; nlinarith [sq_nonneg q]
  have hr₁ : r < 1 := by dsimp [r]; nlinarith [mul_pos hq₀ (sub_pos.mpr hq₁)]
  let f (n : ℕ) (A B : Profile n) : ℝ := if HasBadRatio C RT A B (L n A B) then 0 else 1
  have hb (n : ℕ) : pairMean q n (f n) ≤ (1 / (1/2 : ℝ)^K) * r^n := by
    rw [← pairMean_discount q n, ← pairMean_mul]
    apply pairMean_mono ⟨hq₀.le, hq₁.le⟩
    intro A B
    by_cases h : HasBadRatio C RT A B (L n A B)
    · simp only [f, ite_eq_left h]
      positivity
    · have hsmall : differences A B ≤ K := by
        by_contra! hlarge
        have hd : 0 < differences A B := by omega
        have hlarge' : (K : ℝ) < differences A B := by exact_mod_cast hlarge
        apply h (badRatio_of_width_lt A B _ hC hRT hd ?_)
        apply (div_lt_iff₀ (by positivity)).mpr
        nlinarith [mul_lt_mul_of_pos_right hlarge' (show 0 < (3/10 : ℝ) * C by positivity)]
      simp only [f, ite_eq_right h, one_div, ← div_eq_inv_mul]
      apply (one_le_div (by positivity)).mpr
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hsmall
  have hzero : Tendsto (fun n => pairMean q n (f n)) atTop (nhds 0) := by
    apply squeeze_zero (fun n => ?_) hb
    · simpa using (tendsto_const_nhds (x := 1 / (1/2 : ℝ)^K)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁)
    · rw [← pairMean_const q 0 n]
      apply pairMean_mono ⟨hq₀.le, hq₁.le⟩
      intro A B
      simp only [f]
      split <;> norm_num
  simpa [failureProbability, f] using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero

end Domains.Biology.ComputationalBiology.SHAPECrossoverWindow
