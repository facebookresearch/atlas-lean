/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Monotone.Defs
import Domains.Biology.PopulationGenetics.PairwiseCompetition

/-!
# Minimal selective concentration and the selective window

For a selection-coefficient function `s` with costly resistance (`s 0 = -δ < 0`), continuous
and strictly increasing on `[0, MIC_susc]` with `0 ≤ MIC_susc`, `0 < s MIC_susc` and
`MIC_susc < MIC_res`,
there is a unique interior zero `MSC`, the minimal selective concentration: `s` is negative
below `MSC` and positive above it up to `MIC_susc`. When `s` is also positive between the two
MICs, the selective concentrations below `MIC_res` are exactly `(MSC, MIC_res)`, strictly
containing `(MIC_susc, MIC_res)`. Under positive abundances at every generation, positive
constant fitnesses with `w_R / w_S = Real.exp (s c)` and the pairwise-competition recurrence of
`Domains.Biology.PopulationGenetics.PairwiseCompetition.selection_coefficient_pairwise_competition`,
the resistant frequency strictly decreases in generation count for `c ∈ [0, MSC)` and strictly
increases for `c ∈ (MSC, MIC_susc]`; when `s` is also positive on `(MIC_susc, MIC_res)`, it strictly
increases for every `c ∈ (MSC, MIC_res)`. An affine model
`s c ≈ -δ + β * c` gives `|MSC - δ / β| ≤ ε / β` from an error bound `ε` on `[0, MIC_susc]`
within some positive radius of `MSC`, for positive slope `β`; exactly `MSC = δ / β` when the
model holds on the interval, and for another affine model with the same slope and cost
`0 < δ' ≤ δ`, its zero is `(δ' / δ) * MSC`.

## Main results

* `WantedExt.Biology.MinimalSelectiveConcentrationWanted.resistantFrequency` defines the
  resistant strain's frequency.
* `WantedExt.Biology.MinimalSelectiveConcentrationWanted.minimal_selective_concentration`
  proves existence and uniqueness of MSC, selection signs, the conditional selective window,
  frequency monotonicity, and the affine approximation and scaling conclusions described above.

The private lemmas `WantedExt.Biology.MinimalSelectiveConcentrationWanted.freq_eq`,
`WantedExt.Biology.MinimalSelectiveConcentrationWanted.strictMono_ratio_of_pos` and
`WantedExt.Biology.MinimalSelectiveConcentrationWanted.strictAnti_ratio_of_neg` express frequency
through the abundance ratio and obtain ratio monotonicity from the affine log-ratio trajectory.
`WantedExt.Biology.MinimalSelectiveConcentrationWanted.strictMono_freq_of_ratio_mono` and
`WantedExt.Biology.MinimalSelectiveConcentrationWanted.strictAnti_freq_of_ratio_anti` transfer
ratio monotonicity to frequency monotonicity.

## References

* E. Gullberg, S. Cao, O. G. Berg, C. Ilbäck, L. Sandegren, D. Hughes and D. I. Andersson,
  *Selection of resistant bacteria at very low antibiotic concentrations*, PLoS Pathogens 7 (2011),
  e1002158, Results, Materials and Methods ("Competition experiments") and Discussion,
  https://doi.org/10.1371/journal.ppat.1002158.
-/

@[expose] public section

namespace WantedExt.Biology.MinimalSelectiveConcentrationWanted

/-- The resistant strain's frequency in a two-strain competition. -/
noncomputable def resistantFrequency (N_R N_S : ℕ → ℝ) (t : ℕ) : ℝ :=
  N_R t / (N_R t + N_S t)

/-- `WantedExt.Biology.MinimalSelectiveConcentrationWanted.freq_eq`.
With `0 < N_S t`, the resistant frequency at `t` equals the abundance ratio over itself
plus one: `resistantFrequency N_R N_S t = (N_R t / N_S t) / (N_R t / N_S t + 1)`. -/
private lemma freq_eq (N_R N_S : ℕ → ℝ) (t : ℕ) (hSt : 0 < N_S t) :
    resistantFrequency N_R N_S t = (N_R t / N_S t) / (N_R t / N_S t + 1) := by
  unfold resistantFrequency
  have hSne : N_S t ≠ 0 := ne_of_gt hSt
  field_simp

/-- `WantedExt.Biology.MinimalSelectiveConcentrationWanted.strictMono_ratio_of_pos`.
If positive abundances give the affine log-ratio trajectory
`log (N_R t / N_S t) = log (N_R 0 / N_S 0) + σ * t` with positive slope `σ`, the abundance
ratio is strictly increasing in the generation count, since `Real.log` is strictly increasing
on positive reals. -/
private lemma strictMono_ratio_of_pos (N_R N_S : ℕ → ℝ) (σ : ℝ)
    (hR : ∀ t, 0 < N_R t) (hS : ∀ t, 0 < N_S t)
    (hlog : ∀ t, Real.log (N_R t / N_S t) =
      Real.log (N_R 0 / N_S 0) + σ * (t : ℝ))
    (hσ : 0 < σ) : StrictMono (fun t : ℕ => N_R t / N_S t) := by
  intro a b hab
  have hpos_a : 0 < N_R a / N_S a := div_pos (hR a) (hS a)
  have hpos_b : 0 < N_R b / N_S b := div_pos (hR b) (hS b)
  rw [← Real.log_lt_log_iff hpos_a hpos_b, hlog a, hlog b]
  have hcast : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  have hmul : σ * (a : ℝ) < σ * (b : ℝ) := mul_lt_mul_of_pos_left hcast hσ
  linarith

/-- `WantedExt.Biology.MinimalSelectiveConcentrationWanted.strictAnti_ratio_of_neg`.
If positive abundances give the affine log-ratio trajectory
`log (N_R t / N_S t) = log (N_R 0 / N_S 0) + σ * t` with negative slope `σ`, the abundance
ratio is strictly decreasing in the generation count, since `Real.log` is strictly increasing
on positive reals. -/
private lemma strictAnti_ratio_of_neg (N_R N_S : ℕ → ℝ) (σ : ℝ)
    (hR : ∀ t, 0 < N_R t) (hS : ∀ t, 0 < N_S t)
    (hlog : ∀ t, Real.log (N_R t / N_S t) =
      Real.log (N_R 0 / N_S 0) + σ * (t : ℝ))
    (hσ : σ < 0) : StrictAnti (fun t : ℕ => N_R t / N_S t) := by
  intro a b hab
  have hpos_a : 0 < N_R a / N_S a := div_pos (hR a) (hS a)
  have hpos_b : 0 < N_R b / N_S b := div_pos (hR b) (hS b)
  rw [← Real.log_lt_log_iff hpos_b hpos_a, hlog b, hlog a]
  have hcast : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  have hmul : σ * (b : ℝ) < σ * (a : ℝ) := mul_lt_mul_of_neg_left hcast hσ
  linarith

/-- `WantedExt.Biology.MinimalSelectiveConcentrationWanted.strictMono_freq_of_ratio_mono`.
The map `x ↦ x / (x + 1)` is strictly increasing on positive reals, so a positive
strictly increasing ratio gives a strictly increasing frequency. -/
private lemma strictMono_freq_of_ratio_mono (R : ℕ → ℝ) (hR : ∀ t, 0 < R t)
    (hmono : StrictMono R) : StrictMono (fun t => R t / (R t + 1)) := by
  intro a b hab
  have h : R a < R b := hmono hab
  have ha : 0 < R a + 1 := by linarith [hR a]
  have hb : 0 < R b + 1 := by linarith [hR b]
  rw [div_lt_div_iff₀ ha hb]
  have hsub : R a * (R b + 1) - R b * (R a + 1) = R a - R b := by ring
  have hneg : R a - R b < 0 := sub_neg.mpr h
  linarith

/-- `WantedExt.Biology.MinimalSelectiveConcentrationWanted.strictAnti_freq_of_ratio_anti`.
The map `x ↦ x / (x + 1)` is strictly increasing on positive reals, so a positive
strictly decreasing ratio gives a strictly decreasing frequency. -/
private lemma strictAnti_freq_of_ratio_anti (R : ℕ → ℝ) (hR : ∀ t, 0 < R t)
    (hanti : StrictAnti R) : StrictAnti (fun t => R t / (R t + 1)) := by
  intro a b hab
  have h : R b < R a := hanti hab
  have ha : 0 < R a + 1 := by linarith [hR a]
  have hb : 0 < R b + 1 := by linarith [hR b]
  rw [div_lt_div_iff₀ hb ha]
  have hsub : R b * (R a + 1) - R a * (R b + 1) = R b - R a := by ring
  have hneg : R b - R a < 0 := sub_neg.mpr h
  linarith

open Domains.Biology.PopulationGenetics.PairwiseCompetition in
/-- **Minimal selective concentration (MSC).** For a resistant strain competing with its
isogenic susceptible strain, assume nonnegative susceptible MIC, strictly larger resistant MIC,
positive resistance cost `δ`, `s 0 = -δ`, continuity and strict increase of `s` on the closed
susceptible-MIC interval, and positive selection at its upper endpoint. There is a unique
interior zero `MSC`. Selection is negative below MSC and positive above it up to and including
the susceptible MIC. Under the positive-abundance, constant-fitness recurrence of
`Domains.Biology.PopulationGenetics.PairwiseCompetition.selection_coefficient_pairwise_competition`,
the resistant frequency strictly decreases or increases, respectively, with generation count.

If selection is also positive between the two MICs, the selective concentrations below the
resistant MIC are exactly `(MSC, MIC_res)`, strictly containing `(MIC_susc, MIC_res)`; competition
frequency increases throughout this extended window. No upper-interval monotonicity is assumed.

The source defines the MSC as the `s = 0` intercept and states qualitatively, in its Discussion,
that lowering the cost lowers the MSC. The `δ / β` approximation and the proportional scaling below
are elementary consequences of the affine model. The approximation is quantified: error at most `ε`
within any positive radius of MSC (restricted to the susceptible-MIC interval), with positive slope
`β`, gives `|MSC - δ / β| ≤ ε / β`. In the exact affine specialization on that interval,
`MSC = δ / β`. For another affine model with the same slope and smaller positive cost `δ'`, its zero
`MSC'` equals `(δ' / δ) * MSC`, and is strictly smaller when the cost is strictly smaller.

Source: E. Gullberg, S. Cao, O. G. Berg, C. Ilbäck, L. Sandegren, D. Hughes and D. I. Andersson,
*Selection of resistant bacteria at very low antibiotic concentrations*, PLoS Pathogens 7 (2011),
e1002158, Results, Materials and Methods ("Competition experiments") and Discussion,
https://doi.org/10.1371/journal.ppat.1002158. -/
public theorem minimal_selective_concentration
    (s : ℝ → ℝ) (MIC_susc MIC_res δ : ℝ)
    (hMIC_susc : 0 ≤ MIC_susc) (hMIC : MIC_susc < MIC_res)
    (hδ : 0 < δ) (hcost : s 0 = -δ)
    (hcontinuous : ContinuousOn s (Set.Icc 0 MIC_susc))
    (hincreasing : StrictMonoOn s (Set.Icc 0 MIC_susc))
    (hendpoint : 0 < s MIC_susc) :
    ∃ MSC : ℝ,
      MSC ∈ Set.Ioo 0 MIC_susc ∧
      s MSC = 0 ∧
      (∀ c ∈ Set.Icc 0 MIC_susc, s c = 0 → c = MSC) ∧
      (∀ c ∈ Set.Ico 0 MSC, s c < 0) ∧
      (∀ c ∈ Set.Ioc MSC MIC_susc, 0 < s c) ∧
      ((∀ c ∈ Set.Ioo MIC_susc MIC_res, 0 < s c) →
        {c | c ∈ Set.Ico 0 MIC_res ∧ 0 < s c} = Set.Ioo MSC MIC_res ∧
        Set.Ioo MIC_susc MIC_res ⊂ Set.Ioo MSC MIC_res) ∧
      (∀ (c : ℝ) (N_R N_S : ℕ → ℝ) (w_R w_S : ℝ),
        (∀ t, 0 < N_R t) → (∀ t, 0 < N_S t) →
        0 < w_R → 0 < w_S → w_R / w_S = Real.exp (s c) →
        (∀ t, N_R (t + 1) / N_S (t + 1) =
          (w_R / w_S) * (N_R t / N_S t)) →
        (c ∈ Set.Ico 0 MSC → StrictAnti (resistantFrequency N_R N_S)) ∧
        (c ∈ Set.Ioc MSC MIC_susc → StrictMono (resistantFrequency N_R N_S)) ∧
        ((∀ c ∈ Set.Ioo MIC_susc MIC_res, 0 < s c) →
          c ∈ Set.Ioo MSC MIC_res → StrictMono (resistantFrequency N_R N_S))) ∧
      (∀ β ε r : ℝ, 0 < β → 0 ≤ ε → 0 < r →
        (∀ c ∈ Set.Icc 0 MIC_susc, |c - MSC| ≤ r →
          |s c - (-δ + β * c)| ≤ ε) →
        |MSC - δ / β| ≤ ε / β) ∧
      (∀ β : ℝ, 0 < β →
        (∀ c ∈ Set.Icc 0 MIC_susc, s c = -δ + β * c) →
        MSC = δ / β ∧
        ∀ δ' MSC' : ℝ, 0 < δ' → δ' ≤ δ → -δ' + β * MSC' = 0 →
          MSC' = δ' / β ∧ MSC' = (δ' / δ) * MSC ∧
          MSC' ≤ MSC ∧ (δ' < δ → MSC' < MSC)) := by
  have h0mem : (0 : ℝ) ∈ Set.Ioo (s 0) (s MIC_susc) := by
    rw [hcost]
    exact ⟨by linarith, hendpoint⟩
  have hsub := intermediate_value_Ioo hMIC_susc hcontinuous
  have himg : (0 : ℝ) ∈ s '' Set.Ioo 0 MIC_susc := hsub h0mem
  obtain ⟨MSC, hMSC_mem, hsMSC⟩ := himg
  have hMSC_Icc : MSC ∈ Set.Icc 0 MIC_susc :=
    ⟨hMSC_mem.1.le, hMSC_mem.2.le⟩
  have hinj := hincreasing.injOn
  have huniq : ∀ c ∈ Set.Icc 0 MIC_susc, s c = 0 → c = MSC := by
    intro c hc hcz
    have heq : s c = s MSC := by rw [hcz, hsMSC]
    exact (hinj.eq_iff hc hMSC_Icc).mp heq
  have hneg : ∀ c ∈ Set.Ico 0 MSC, s c < 0 := by
    intro c hc
    have hc_lt : c < MSC := hc.2
    have hc_Icc : c ∈ Set.Icc 0 MIC_susc :=
      ⟨hc.1, le_trans hc_lt.le hMSC_mem.2.le⟩
    have hlt := hincreasing hc_Icc hMSC_Icc hc_lt
    rw [hsMSC] at hlt
    exact hlt
  have hpos : ∀ c ∈ Set.Ioc MSC MIC_susc, 0 < s c := by
    intro c hc
    have hc_lt : MSC < c := hc.1
    have hc_Icc : c ∈ Set.Icc 0 MIC_susc :=
      ⟨le_trans hMSC_mem.1.le hc_lt.le, hc.2⟩
    have hlt := hincreasing hMSC_Icc hc_Icc hc_lt
    rw [hsMSC] at hlt
    exact hlt
  refine ⟨MSC, hMSC_mem, hsMSC, huniq, hneg, hpos, ?_, ?_, ?_, ?_⟩
  · intro hupper
    constructor
    · ext c
      simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Ioo]
      constructor
      · rintro ⟨⟨hc0, hcR⟩, hsc⟩
        refine ⟨?_, hcR⟩
        by_contra hle
        have hle' : c ≤ MSC := le_of_not_gt hle
        rcases lt_or_eq_of_le hle' with hlt | heq
        · have hscneg := hneg c ⟨hc0, hlt⟩
          linarith
        · subst heq
          rw [hsMSC] at hsc
          exact lt_irrefl 0 hsc
      · rintro ⟨hcM, hcR⟩
        have hc0 : 0 ≤ c := le_trans hMSC_mem.1.le hcM.le
        refine ⟨⟨hc0, hcR⟩, ?_⟩
        by_cases hcS : c ≤ MIC_susc
        · exact hpos c ⟨hcM, hcS⟩
        · have hcS' : MIC_susc < c := lt_of_not_ge hcS
          exact hupper c ⟨hcS', hcR⟩
    · have hMSC_lt : MSC < MIC_susc := hMSC_mem.2
      have hsub2 : Set.Ioo MIC_susc MIC_res ⊆ Set.Ioo MSC MIC_res := by
        intro c hc
        simp only [Set.mem_Ioo] at hc ⊢
        exact ⟨lt_trans hMSC_lt hc.1, hc.2⟩
      rw [Set.ssubset_iff_of_subset hsub2]
      exact ⟨MIC_susc, ⟨hMSC_lt, hMIC⟩, by simp⟩
  · intro c N_R N_S w_R w_S hR hS hwR hwS hfit hsel
    have hpair := selection_coefficient_pairwise_competition
        N_R N_S w_R w_S (s c) hR hS hwR hwS hfit hsel
    have hlog : ∀ t, Real.log (N_R t / N_S t) =
        Real.log (N_R 0 / N_S 0) + (s c) * (t : ℝ) := fun t => (hpair t).1
    have hEq : resistantFrequency N_R N_S =
        (fun t => (N_R t / N_S t) / (N_R t / N_S t + 1)) :=
      funext (fun t => freq_eq N_R N_S t (hS t))
    have hAnti_of_neg : s c < 0 → StrictAnti (resistantFrequency N_R N_S) := by
      intro hsc
      rw [hEq]
      have hRpos : ∀ t, 0 < N_R t / N_S t := fun t => div_pos (hR t) (hS t)
      exact strictAnti_freq_of_ratio_anti _ hRpos
        (strictAnti_ratio_of_neg N_R N_S (s c) hR hS hlog hsc)
    have hMono_of_pos : 0 < s c → StrictMono (resistantFrequency N_R N_S) := by
      intro hsc
      rw [hEq]
      have hRpos : ∀ t, 0 < N_R t / N_S t := fun t => div_pos (hR t) (hS t)
      exact strictMono_freq_of_ratio_mono _ hRpos
        (strictMono_ratio_of_pos N_R N_S (s c) hR hS hlog hsc)
    refine ⟨fun hc => hAnti_of_neg (hneg c hc),
      fun hc => hMono_of_pos (hpos c hc), fun hupper hc => ?_⟩
    have hsc : 0 < s c := by
      by_cases hcS : c ≤ MIC_susc
      · exact hpos c ⟨hc.1, hcS⟩
      · have hcS' : MIC_susc < c := lt_of_not_ge hcS
        exact hupper c ⟨hcS', hc.2⟩
    exact hMono_of_pos hsc
  · intro β ε r hβ hε hr happ
    have hmem : |MSC - MSC| ≤ r := by
      simp
      linarith
    have hle := happ MSC hMSC_Icc hmem
    rw [hsMSC] at hle
    have hβne : β ≠ 0 := ne_of_gt hβ
    rw [le_div_iff₀ hβ]
    have h1 : (MSC - δ / β) * β = MSC * β - δ := by
      field_simp
    have hEq : |MSC - δ / β| * β = |0 - (-δ + β * MSC)| := by
      calc |MSC - δ / β| * β = |MSC - δ / β| * |β| := by rw [abs_of_pos hβ]
        _ = |(MSC - δ / β) * β| := (abs_mul _ _).symm
        _ = |MSC * β - δ| := by rw [h1]
        _ = |δ - β * MSC| := by
          rw [abs_sub_comm]
          congr 1
          ring
        _ = |0 - (-δ + β * MSC)| := by
          congr 1
          ring
    rw [hEq]
    exact hle
  · intro β hβ haff
    have h0 := haff MSC hMSC_Icc
    rw [hsMSC] at h0
    have hβne : β ≠ 0 := ne_of_gt hβ
    have hδne : δ ≠ 0 := ne_of_gt hδ
    have hβMSC : β * MSC = δ := by linarith
    have hMSC_eq : MSC = δ / β := by
      have h2 : MSC * β = δ := by rw [mul_comm]; exact hβMSC
      rw [eq_div_iff_mul_eq hβne]
      exact h2
    refine ⟨hMSC_eq, fun δ' MSC' hδ' hle hzero => ?_⟩
    have hβMSC' : β * MSC' = δ' := by linarith
    have hMSC'_eq : MSC' = δ' / β := by
      have h2 : MSC' * β = δ' := by rw [mul_comm]; exact hβMSC'
      rw [eq_div_iff_mul_eq hβne]
      exact h2
    refine ⟨hMSC'_eq, ?_, ?_, ?_⟩
    · rw [hMSC'_eq, hMSC_eq]
      field_simp
    · rw [hMSC'_eq, hMSC_eq]
      exact div_le_div_of_nonneg_right hle hβ.le
    · intro hlt
      rw [hMSC'_eq, hMSC_eq]
      exact (div_lt_div_iff_of_pos_right hβ).mpr hlt

end WantedExt.Biology.MinimalSelectiveConcentrationWanted
