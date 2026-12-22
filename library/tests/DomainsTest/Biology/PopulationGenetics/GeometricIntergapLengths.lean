/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.GeometricIntergapLengths
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

open WantedExt.Biology.GeometricIntergapLengthsWanted

-- The neutral histogram at length zero is its scale.
example (C : ℝ) (ρ : unitInterval) : neutralHistogram C ρ 0 = C := by
  simp [neutralHistogram]

-- The empty histogram has no ungapped mass and, by totalization, zero excess.
example : ungappedMass (fun _ => 0) = 0 := by
  simp [ungappedMass]

example (C : ℝ) (ρ : unitInterval) (ℓmin : ℕ) : intergapExcess (fun _ => 0) C ρ ℓmin = 0 := by
  simp [intergapExcess, ungappedMass]

open MeasureTheory ProbabilityTheory Set Finset
open WantedExt.Biology.GeometricIntergapLengthsWanted

namespace DomainsTest.Biology.PopulationGenetics.GeometricIntergapLaws

private abbrev X (i : ℕ) (ω : ℕ → Bool) := ω i
private noncomputable abbrev flips (p : unitInterval) :=
  Measure.infinitePi (fun _ : ℕ => bernoulliMeasure true false p)
private noncomputable def quarter : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩

private lemma independent (p : unitInterval) : iIndepFun X (flips p) :=
  iIndepFun_infinitePi (P := fun _ : ℕ => bernoulliMeasure true false p)
    (X := fun _ b => b) (fun _ => measurable_id)

private lemma rate (p : unitInterval) (j : ℕ) : (flips p).real {ω | X j ω = true} = p := by
  have law : HasLaw (X j) (bernoulliMeasure true false p) (flips p) :=
    ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ j⟩
  rw [law.measureReal_eq (p := fun b => b = true) (measurableSet_singleton true)]
  change (bernoulliMeasure true false p).real {true} = _
  simp [bernoulliMeasure_real_apply p (measurableSet_singleton true)]

-- A success at site two does not bias the waiting law starting at site three.
example : let P := flips quarter
    P.real {ω | intergapLength X 3 ω = 2} = 9 / 64 ∧
    (cond P {ω | X 2 ω = true}).real {ω | intergapLength X 3 ω = 2} = 9 / 64 ∧
    (∫ ω, (intergapLength X 3 ω : ℝ) ∂P) = 3 ∧
    (∫ ω, (intergapLength X 3 ω : ℝ) + 1 ∂P) = 4 := by
  obtain ⟨_, _, after, pm, means, _⟩ := geometric_intergap_lengths (flips quarter) X quarter
    (by norm_num [quarter]) 7 (by norm_num) measurable_pi_apply (independent _) (rate _)
  have condMass := (after 2).measureReal_eq (p := fun k => k = 2) (measurableSet_singleton _)
  change _ = (geometricMeasure quarter).real {2} at condMass
  rw [geometricMeasure_real_singleton (by intro h; have := congrArg Subtype.val h;
                                          norm_num [quarter] at this)] at condMass
  have p := pm 3 2
  obtain ⟨_, _, e, d⟩ := means 3
  norm_num [quarter] at condMass p e d ⊢
  exact ⟨p, condMass, e, d⟩

example : (flips 1).real {ω | intergapLength X 5 ω = 0} = 1 ∧
    (∫ ω, (intergapLength X 5 ω : ℝ) + 1 ∂flips 1) = 1 := by
  obtain ⟨_, _, _, pm, means, _⟩ := geometric_intergap_lengths (flips 1) X 1
    (by norm_num) 1 zero_lt_one measurable_pi_apply (independent _) (rate _)
  exact ⟨by simpa using pm 5 0, by simpa using (means 5).2.2.2⟩

-- The default length on the all-failure path is zero even though its hitting time is infinite.
example : hittingAfter (fun n => X (8 + n)) {true} 0 (fun _ => false) = ⊤ ∧
    intergapLength X 8 (fun _ => false) = 0 := by
  have h : hittingAfter (fun n => X (8 + n)) {true} 0 (fun _ => false) = ⊤ := by
    rw [hittingAfter_eq_top_iff]; simp [X]
  exact ⟨h, by rw [intergapLength, h]; rfl⟩

private def counts (k : ℕ) : ℝ := if k = 1 then 3 else if k = 2 then 1 else 0

-- The cutoff discards short lengths in the numerator but not in the denominator.
example : ungappedMass counts = 5 ∧ intergapExcess counts 7 1 2 = 2 / 5 := by
  have den : ungappedMass counts = 5 := by
    unfold ungappedMass; rw [tsum_eq_sum (s := range 3) (fun k hk => ?_)]
    · norm_num [sum_range_succ, counts]
    · have h : 3 ≤ k := by simpa using hk
      simp [counts, show k ≠ 1 by omega, show k ≠ 2 by omega]
  refine ⟨den, ?_⟩
  rw [intergapExcess, den, tsum_eq_single 2 (fun k hk => ?_)]
  · norm_num [weightedExcess, counts, neutralHistogram]
  · by_cases h : 2 ≤ k
    · simp [weightedExcess, h, counts, hk, show k ≠ 1 by omega,
        neutralHistogram, zero_pow (by omega : k ≠ 0)]
    · simp [weightedExcess, h]

-- Unnormalized unequal weights and rates give a strictly positive log-convexity gap.
example : let w : Fin 2 → ℝ := ![2, 1]
    let r : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let f := fun k : ℕ => ∑ i, w i * r i * (1 - r i) ^ k
    f 0 * f 2 - f 1 ^ 2 = 3 / 32 := by
  norm_num [Fin.sum_univ_two]

end DomainsTest.Biology.PopulationGenetics.GeometricIntergapLaws
