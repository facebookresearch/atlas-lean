/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ClonalSubclonalPassengers

/-!
# Expected passenger counts as a measure on cell fractions

The sum of the weighted eventual-fraction laws gives finite counts on subclonal tails, the
clonal singleton and diploid allele-frequency windows. On each of these sets the mass agrees
with the one-founder value of every solution of the passenger first-step equations.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Domains.Biology.CancerGenomics.ClonalSubclonalPassengers

open Domains.Biology.CancerGenomics.PassengerMutationFraction

/-- Consider a surviving expansion from one cell in the large-population model. Write `d` and
`b` for the death and birth rates, with `0 ≤ d < b`, and `δ = d/b`. The probability of a new
neutral passenger at each division is `0 ≤ u ≤ 1` (infinitely many alleles). For `z ≥ 1` other
cells, `μ_z = fractionLaw z δ` is the eventual fraction law of a surviving passenger
(`PassengerMutationFraction.eventual_passenger_fraction`). Write `ν = ∑_{z ≥ 1} u μ_z`.
A count `r` on `S` means that `ν(S)` is finite with value `r`, the
first-step equations `IsFirstStepSolution u δ S` admit a solution, and every solution has
one-cell value `r`. This is a statement about the equations, not a derivation of them from a
finite-time process.

* For `0 < α < 1`, the count on `(α, 1)` is the sum of `u ((1 - α (1 - δ))^z - δ^z)`,
  namely `u (1 - α) / ((1 - δ) α)`. The count on `{1}` is the sum of `u δ^z`, namely
  `δ u / (1 - δ)`. Both series start at `z = 1`.
* For a heterozygous passenger in a diploid tumour without copy-number changes, the allele
  frequency is half the cell fraction. For `0 < f < 1/4`, the count in the open allele window
  `(f, 1/4)` is `u / (2 (1 - δ)) (1/f - 1/0.25)`.
* Two admissible pairs give equal masses on all these windows exactly when their ratios
  `u / (1 - δ)` agree. There is always another pair with a larger death-to-birth ratio and
  the same window counts, with a different mutation probability if `u ≠ 0`.

The measure formulation and the alternative parameter pair are derived here.

Source: [I. Bozic, J. M. Gerold and M. A. Nowak, *Quantifying clonal and subclonal passenger
mutations in cancer evolution* (Results, Eqs. (5)–(7) and Fig. 4 caption;
Methods, Eqs. (37)–(46)) (not read; unverified)][bozic2016passengers]. -/
public theorem passenger_count_measure {b d : ℝ} (hd : 0 ≤ d) (hdb : d < b)
    (u : Icc (0 : ℝ) 1) :
    let δ := d / b
    let ν (v ε : ℝ) := Measure.sum fun z : ℕ ↦ ENNReal.ofReal v • fractionLaw (z + 1) ε
    let counts (v ε : ℝ) (S : Set ℝ) (r : ℝ) :=
      ν v ε S ≠ ∞ ∧ (ν v ε).real S = r ∧ (∃ m, IsFirstStepSolution v ε S m) ∧
        ∀ m, IsFirstStepSolution v ε S m → m 1 = r
    let window (f : ℝ) := {x : ℝ | x / 2 ∈ Ioo f (1 / 4)}
    let sameWindows (v ε : ℝ) := ∀ f ∈ Ioo (0 : ℝ) (1 / 4),
      (ν u δ).real (window f) = (ν v ε).real (window f)
    (∀ α ∈ Ioo (0 : ℝ) 1,
      HasSum (fun z : ℕ ↦ (u : ℝ) * ((1 - α * (1 - δ)) ^ (z + 1) - δ ^ (z + 1)))
        ((u : ℝ) * (1 - α) / ((1 - δ) * α)) ∧
      counts u δ (Ioo α 1) ((u : ℝ) * (1 - α) / ((1 - δ) * α))) ∧
    (HasSum (fun z : ℕ ↦ (u : ℝ) * δ ^ (z + 1)) (δ * u / (1 - δ)) ∧
      counts u δ {1} (δ * u / (1 - δ))) ∧
    (∀ f ∈ Ioo (0 : ℝ) (1 / 4),
      counts u δ (window f) ((u : ℝ) / (2 * (1 - δ)) * (1 / f - 1 / 0.25))) ∧
    (∀ v : Icc (0 : ℝ) 1, ∀ ε ∈ Ico (0 : ℝ) 1,
      sameWindows v ε ↔ (u : ℝ) / (1 - δ) = (v : ℝ) / (1 - ε)) ∧
    ∃ v : Icc (0 : ℝ) 1, ∃ ε ∈ Ioo δ 1,
      sameWindows v ε ∧ ((u : ℝ) ≠ 0 → (v : ℝ) ≠ u) := by
  intro δ ν counts window sameWindows
  have hδ : δ ∈ Ico 0 1 := death_div_birth_mem_Ico hd hdb
  -- Use unit weight for summability even when the passenger probability is zero.
  have evaluate (v : Icc (0 : ℝ) 1) {ε : ℝ} (hε : ε ∈ Ico 0 1) (S : Set ℝ) (r : ℝ → ℝ)
      (hs : ∀ w : ℝ, HasSum (fun z : ℕ ↦ w * (fractionLaw (z + 1) ε).real S) (r w)) :
      counts v ε S (r v) := by
    have hS : Summable fun z : ℕ ↦ (fractionLaw (z + 1) ε).real S := by
      simpa only [one_mul] using (hs 1).summable
    have hn (z : ℕ) : 0 ≤ (v : ℝ) * (fractionLaw (z + 1) ε).real S :=
      mul_nonneg v.2.1 measureReal_nonneg
    have hmass : ν v ε S = ENNReal.ofReal (r v) := by
      rw [← (hs v).tsum_eq, ENNReal.ofReal_tsum_of_nonneg hn (hs v).summable,
        Measure.sum_apply_of_countable]
      refine tsum_congr fun z ↦ ?_
      have := isProbabilityMeasure_fractionLaw (z + 1) ⟨hε.1, hε.2.le⟩
      rw [ENNReal.ofReal_mul v.2.1, ofReal_measureReal]
      rfl
    refine ⟨by rw [hmass]; exact ENNReal.ofReal_ne_top, ?_,
      exists_isFirstStepSolution v hε hS, fun _ hm ↦ (hm.hasSum hε hS).unique (hs v)⟩
    rw [measureReal_def, hmass, ENNReal.toReal_ofReal]
    rw [← (hs v).tsum_eq]
    exact tsum_nonneg hn
  have allele (v : Icc (0 : ℝ) 1) {ε : ℝ} (hε : ε ∈ Ico 0 1)
      (f : ℝ) (hf : f ∈ Ioo 0 (1 / 4)) :
      counts v ε (window f) ((v : ℝ) / (2 * (1 - ε)) * (1 / f - 1 / 0.25)) := by
    refine evaluate v hε _ (fun w ↦ w / (2 * (1 - ε)) * (1 / f - 1 / 0.25)) ?_
    intro w
    have hw : window f = Ioo (2 * f) (2 * (1 / 4)) := by
      ext x
      have two : (0 : ℝ) < 2 := two_pos
      simp only [window, mem_ofPred_eq, mem_Ioo, lt_div_iff₀ two, div_lt_iff₀ two,
        mul_comm _ (2 : ℝ)]
    have hinterval (z : ℕ) := fractionLaw_real_Ioo z (δ := ε) ⟨hε.1, hε.2.le⟩
      (a := 2 * f) (c := 2 * (1 / 4)) (by linarith [hf.1]) (by linarith [hf.2]) (by norm_num)
    simp only [hw, hinterval]
    simpa only [show (0.25 : ℝ) = 1 / 4 by norm_num] using
      hasSum_alleleFrequency w hε hf.1 hf.2 (by norm_num)
  have identify (v : Icc (0 : ℝ) 1) (ε : ℝ) (hε : ε ∈ Ico 0 1) :
      sameWindows v ε ↔ (u : ℝ) / (1 - δ) = (v : ℝ) / (1 - ε) := by
    rw [← alleleFrequencyLaw_eq_iff]
    unfold sameWindows
    exact forall_congr' fun f ↦ forall_congr' fun hf ↦ by
      rw [(allele u hδ f hf).2.1, (allele v hε f hf).2.1]
  refine ⟨fun α hα ↦ ⟨hasSum_subclonal u hδ hα, ?_⟩, ⟨hasSum_clonal u hδ, ?_⟩,
    allele u hδ, identify, ?_⟩
  · refine evaluate u hδ _ (fun w ↦ w * (1 - α) / ((1 - δ) * α)) ?_
    intro w
    simp only [fractionLaw_real_Ioo_one _ (δ := δ) ⟨hδ.1, hδ.2.le⟩ (a := α) ⟨hα.1.le, hα.2⟩]
    exact hasSum_subclonal w hδ hα
  · refine evaluate u hδ _ (fun w ↦ δ * w / (1 - δ)) ?_
    intro w
    simp only [fractionLaw_atom _ hδ.1]
    exact hasSum_clonal w hδ
  · -- Halve both the mutation probability and the survival probability.
    let v : Icc (0 : ℝ) 1 := ⟨(u : ℝ) / 2, by linarith [u.2.1], by linarith [u.2.2]⟩
    have hε : (1 + δ) / 2 ∈ Ioo δ 1 := ⟨by linarith [hδ.2], by linarith [hδ.2]⟩
    refine ⟨v, _, hε, (identify v _ ⟨hδ.1.trans hε.1.le, hε.2⟩).2 ?_, ?_⟩
    · change (u : ℝ) / (1 - δ) = (u : ℝ) / 2 / (1 - (1 + δ) / 2)
      rw [div_div, show 2 * (1 - (1 + δ) / 2) = 1 - δ by ring]
    · change (u : ℝ) ≠ 0 → (u : ℝ) / 2 ≠ u
      grind

end Domains.Biology.CancerGenomics.ClonalSubclonalPassengers
