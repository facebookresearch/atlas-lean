/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
public import MathlibExt.InformationTheory.ConditionalMutualInformation
public import MathlibExt.InformationTheory.InformationMeasures
public import MathlibExt.InformationTheory.MutualInformation
import MathlibExt.Probability.ProbabilityMassFunction.Marginal

open Real Set
open scoped BigOperators ENNReal

namespace InformationTheory

noncomputable section

private lemma half_entropy : binEntropy (1 / 2 : ℝ) = log 2 := by
  rw [one_div, binEntropy_two_inv]

private lemma entropy_chord_strict {x : ℝ} (hx : 0 < x) (hx' : x < 1 / 2) :
    2*x*log 2 < binEntropy x := by
  have h := strictConcave_binEntropy.2
    (show (1 / 2:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (show (0:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (show (1 / 2:ℝ) ≠ 0 by norm_num)
    (show 0 < 2*x by linarith) (show 0 < 1-2*x by linarith)
    (show 2*x + (1-2*x) = 1 by ring)
  simpa only [smul_eq_mul, half_entropy, binEntropy_zero, mul_zero, add_zero,
    show 2*x*(1 / 2:ℝ) = x by ring] using h

private lemma entropy_chord {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    2*x*log 2 ≤ binEntropy x := by
  rcases eq_or_lt_of_le hx with h | h
  · simp [← h]
  rcases lt_or_eq_of_le hx' with h' | h'
  · exact (entropy_chord_strict h h').le
  · rw [h', half_entropy]
    norm_num

-- Contribution of one output column to the conditional entropy in nats.
private def cell (a b : ℝ) : ℝ := negMulLog a + negMulLog b - negMulLog (a + b)

private lemma cell_formula {a b : ℝ} (hs : 0 < a + b) :
    cell a b = (a + b)*binEntropy (a/(a + b)) := by
  let w := a + b
  have hw : w ≠ 0 := hs.ne'
  have ha : w*(a/w) = a := by field_simp [hw]
  have hb : w*(b/w) = b := by field_simp [hw]
  have hs₁ : a/w + b/w = 1 := by rw [← add_div]; exact div_self hw
  have hc : 1-a/w = b/w := by linarith only [hs₁]
  have h₁ := negMulLog_mul w (a/w)
  have h₂ := negMulLog_mul w (b/w)
  rw [ha] at h₁
  rw [hb] at h₂
  have h₃ := congrArg (fun z : ℝ => z * negMulLog w) hs₁
  change negMulLog a + negMulLog b - negMulLog w = w*binEntropy (a/w)
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, hc]
  change (a/w + b/w)*negMulLog w = 1*negMulLog w at h₃
  linarith only [h₁, h₂, h₃]

private lemma cell_small {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    2*a*log 2 ≤ cell a b := by
  by_cases hz : a + b = 0
  · have h₀ : a = 0 := by linarith
    have h₁ : b = 0 := by linarith
    simp [h₀, h₁, cell, negMulLog]
  have hs : 0 < a + b := lt_of_le_of_ne (add_nonneg ha (ha.trans hab)) (Ne.symm hz)
  have hh : a/(a + b) ≤ 1 / 2 := (div_le_iff₀ hs).2 (by linarith)
  have h := mul_le_mul_of_nonneg_left (entropy_chord (div_nonneg ha hs.le) hh) hs.le
  rw [cell_formula hs]
  calc
    _ = (a + b)*(2*(a/(a + b))*log 2) := by field_simp [hs.ne']
    _ ≤ _ := h

private lemma cell_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * min a b * log 2 ≤ cell a b := by
  rcases le_total a b with h | h
  · simpa only [min_eq_left h] using cell_small ha h
  · rw [min_eq_right h]
    have hc : cell a b = cell b a := by unfold cell; rw [add_comm a b]; ring
    rw [hc]
    exact cell_small hb h

private def guessError {Y : Type*} [Fintype Y] (P : PMF (Bool × Y))
    (g : Y → Bool) : ℝ :=
  ∑ y, if g y then (P (false,y)).toReal else (P (true,y)).toReal

private lemma info_cells {Y : Type*} [Fintype Y] (P : PMF (Bool × Y)) :
    finiteMutualInformation P * log 2 =
      binEntropy ((P.map Prod.fst) true).toReal -
        ∑ y, cell (P (true,y)).toReal (P (false,y)).toReal := by
  classical
  have hl := (log_pos one_lt_two).ne'
  have hX : shannonEntropy (P.map Prod.fst) * log 2 =
      binEntropy ((P.map Prod.fst) true).toReal := by
    rw [shannonEntropy_eq_binEntropy_div_log_two, div_mul_cancel₀ _ hl]
  have hY : shannonEntropy (P.map Prod.snd) * log 2 =
      ∑ y, negMulLog ((P (true,y)).toReal + (P (false,y)).toReal) := by
    rw [shannonEntropy, div_mul_cancel₀ _ hl]
    apply Finset.sum_congr rfl
    intro y _
    rw [PMF.toReal_map_snd_apply, Fintype.sum_bool]
  have hJ : shannonEntropy P * log 2 =
      ∑ y, (negMulLog (P (true,y)).toReal + negMulLog (P (false,y)).toReal) := by
    rw [shannonEntropy, div_mul_cancel₀ _ hl, Fintype.sum_prod_type,
      Fintype.sum_bool, Finset.sum_add_distrib]
  rw [finiteMutualInformation_eq]
  simp only [cell, Finset.sum_sub_distrib]
  linarith only [hX, hY, hJ]

private lemma bounded_info {Y : Type*} [Fintype Y] (P : PMF (Bool × Y)) (δ : ℝ)
    (hp : ((P.map Prod.fst) true).toReal = δ)
    (hr : ∀ g : Y → Bool, δ ≤ guessError P g) :
    finiteMutualInformation P * log 2 ≤ binEntropy δ - 2 * δ*log 2 := by
  classical
  let a (y : Y) := (P (true,y)).toReal
  let b (y : Y) := (P (false,y)).toReal
  let g (y : Y) := decide (b y ≤ a y)
  have hbest : guessError P g = ∑ y, min (a y) (b y) := by
    apply Finset.sum_congr rfl
    intro y _
    change (if g y then b y else a y) = min (a y) (b y)
    by_cases h : b y ≤ a y
    · simp [g, h]
    · simp [g, h, min_eq_left (lt_of_not_ge h).le]
  have he := hr g
  rw [hbest] at he
  have hm : (2*log 2) * (∑ y, min (a y) (b y)) ≤ ∑ y, cell (a y) (b y) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    have h := cell_lower (a := a y) (b := b y)
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    linarith only [h]
  have hscale := mul_le_mul_of_nonneg_left he
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (log_pos one_lt_two).le)
  rw [info_cells, hp]
  change binEntropy δ - ∑ y, cell (a y) (b y) ≤ _
  linarith only [hm, hscale]

-- One report is a posterior tie, the other certifies the common class.
private def tab (δ : ℝ) (z : Bool × Bool) : ℝ :=
  if z.2 then δ else if z.1 then 0 else 1-2 * δ

private lemma tab_nn {δ : ℝ} (h₀ : 0 < δ) (h₁ : δ < 1 / 2) (z : Bool × Bool) :
    0 ≤ tab δ z := by
  unfold tab
  split_ifs <;> linarith

private def experiment (δ : ℝ) (h₀ : 0 < δ) (h₁ : δ < 1 / 2) : PMF (Bool × Bool) :=
  PMF.ofFintype (fun z => ENNReal.ofReal (tab δ z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => tab_nn h₀ h₁ z)]
    have h : (∑ z : Bool × Bool, tab δ z) = 1 := by
      simp [Fintype.sum_prod_type, tab]; ring
    rw [h, ENNReal.ofReal_one])

universe u

/-- **Information without a gain in binary guessing accuracy.**
Fix a
minority probability $\delta$ strictly between zero and one half, and let $h$ be the binary
entropy in nats. Among finite experiments for which no deterministic decoder improves on
always guessing the majority class, the largest mutual information in nats is
$h(\delta)-2\delta\ln 2$. This value is positive, and an observation with
only two possible reports attains it. The error of the best decoder for
that experiment is exactly the minority probability.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024,
Part I, Exercise I.35, final paragraph, p. 181, asks for an observation with positive
conditional total variation and the same minimum guessing error, and gives positive mutual
information as a consequence. This theorem formalises the positive-information property, not
the total-variation clause; the sharp maximum and the explicit attaining experiment are
derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem information_without_guessing_gain {δ : ℝ} (h₀ : 0 < δ) (h₁ : δ < 1 / 2) :
    0 < binEntropy δ - 2 * δ*log 2 ∧
    (∃ W : PMF (Bool × Bool),
      ((W.map Prod.fst) true).toReal = δ ∧
      IsLeast (Set.range (fun g : Bool → Bool =>
        ∑ y, if g y then (W (false,y)).toReal else (W (true,y)).toReal)) δ ∧
      mutualInfo W = binEntropy δ - 2 * δ*log 2) ∧
    (∀ (Y : Type u) [Fintype Y] (P : PMF (Bool × Y)),
      ((P.map Prod.fst) true).toReal = δ →
      (∀ g : Y → Bool, δ ≤ ∑ y, if g y then (P (false,y)).toReal
        else (P (true,y)).toReal) →
      mutualInfo P ≤ binEntropy δ - 2 * δ*log 2) := by
  classical
  simp only [mutualInfo_eq_finiteMutualInformation]
  refine ⟨sub_pos.mpr (entropy_chord_strict h₀ h₁), ?_,
    fun _ _ P hp hr => bounded_info P δ hp hr⟩
  let W := experiment δ h₀ h₁
  have hw (z : Bool × Bool) : (W z).toReal = tab δ z :=
    ENNReal.toReal_ofReal (tab_nn h₀ h₁ z)
  have hprior : ((W.map Prod.fst) true).toReal = δ := by
    rw [PMF.toReal_map_fst_apply, Fintype.sum_bool]
    simp [hw, tab]
  refine ⟨W, hprior, ?_, ?_⟩
  · constructor
    · refine ⟨fun _ => false, ?_⟩
      simp [hw, tab]
    · rintro _ ⟨g, rfl⟩
      cases hf : g false <;> cases ht : g true <;>
        simp [hw, tab, hf, ht] <;> linarith
  · have htie : cell δ δ = 2 * δ*log 2 := by
      rw [cell_formula (show 0 < δ+δ by linarith),
        show δ/(δ+δ) = 1 / 2 by
          apply (div_eq_iff (show δ+δ ≠ 0 by linarith)).2
          ring, half_entropy]
      ring
    have hempty (z : ℝ) : cell 0 z = 0 := by simp [cell, negMulLog]
    rw [info_cells, hprior, Fintype.sum_bool]
    simp [hw, tab, htie, hempty]

end
end InformationTheory
