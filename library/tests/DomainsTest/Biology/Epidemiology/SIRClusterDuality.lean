/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.SIRClusterDuality

/-!
# Tests for cluster duality

The tests instantiate both cluster layers and the trap, a translation-invariant initial
law, and a deterministic initial cluster with nonzero terms at the two binomial endpoints.
-/

open MeasureTheory ProbabilityTheory WantedExt.Biology.SIRClusterDualityWanted
open scoped BigOperators ENNReal NNReal

private def boundedCluster (x : ℤ) : SiteState :=
  if x = -2 ∨ x = 1 then .infectious
  else if x = -1 ∨ x = 0 then .susceptible else .recovered

private def leftRecovered : Configuration := Function.update boundedCluster (-1) .recovered

private def alternating (p x : ℤ) : SiteState :=
  if (x + p) % 2 = 0 then .infectious else .susceptible

private noncomputable def alternatingLaw : Measure Configuration :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (alternating 0) + Measure.dirac (alternating 1))

private theorem alternatingShift (p k : ℤ) :
    (fun x => alternating p (x + k)) = alternating (k % 2 + p) := by
  funext x
  have e : (x + k + p) % 2 = (x + (k % 2 + p)) % 2 := by omega
  simp only [alternating, e]

private theorem alternatingLaw_invariant : IsTranslationInvariant alternatingLaw := by
  intro k
  let shift : Configuration → Configuration := fun η x => η (x + k)
  have hm : Measurable shift := Measurable.of_eval fun x => measurable_pi_apply (x + k)
  refine ⟨hm, ?_⟩
  change Measure.map shift alternatingLaw = alternatingLaw
  simp only [alternatingLaw, Measure.map_smul _ hm.aemeasurable, Measure.map_add _ _ hm,
    Measure.map_dirac' hm]
  dsimp only [shift]
  rw [alternatingShift, alternatingShift]
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hk with hk | hk
  · simp [hk]
  · have e : alternating 2 = alternating 0 := by
      funext x
      simp [alternating, show (x + 2) % 2 = (x + 0) % 2 by omega]
    simp [hk, e, add_comm]

private theorem alternatingLaw_probability : IsProbabilityMeasure alternatingLaw := by
  constructor
  change ((2 : ℝ≥0∞)⁻¹ : ℝ≥0∞) *
    (Measure.dirac (alternating 0) Set.univ + Measure.dirac (alternating 1) Set.univ) = 1
  rw [Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _)]
  rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

section

variable {P : ℝ≥0 → Kernel Configuration Configuration} {Q : ℝ≥0 → Kernel DualState DualState}
variable (hP : IsSIRSemigroup 2 3 P) (hQ : IsDualSemigroup 2 3 Q)

/-- Duality for a nonzero infectious-left cluster of length two. -/
example (t : ℝ) (ht : 0 ≤ t) :
    (∫ ζ, dualityFunction ζ (some (-1, 2, .G)) ∂P t.toNNReal boundedCluster) =
      ∫ ξ, dualityFunction boundedCluster ξ ∂Q t.toNNReal (some (-1, 2, .G)) :=
  (cluster_duality 2 3 (by norm_num) (by norm_num) P Q hP hQ).1
    boundedCluster (some (-1, 2, .G)) t ht

/-- Duality for a recovered-left cluster and the absorbing trap. -/
example (t : ℝ) (ht : 0 ≤ t) :
    (∫ ζ, dualityFunction ζ (some (0, 1, .J)) ∂P t.toNNReal leftRecovered) =
      (∫ ξ, dualityFunction leftRecovered ξ ∂Q t.toNNReal (some (0, 1, .J))) ∧
    (∫ ξ, dualityFunction leftRecovered ξ ∂Q t.toNNReal none) = 0 := by
  have h := (cluster_duality 2 3 (by norm_num) (by norm_num) P Q hP hQ).1
  exact ⟨h leftRecovered (some (0, 1, .J)) t ht,
    by simpa [dualityFunction] using (h leftRecovered none t ht).symm⟩

private theorem initialCluster (hp : IsSIRSemigroup 2 3 P)
    (η : Configuration) (r : ℤ) (n : ℕ+) (i : Layer) :
    clusterFrom P η r n i 0 = dualityFunction η (some (r, n, i)) := by
  simp [clusterFrom, hp.1.2.1, Kernel.id_apply]

private theorem alternatingInitial (hp : IsSIRSemigroup 2 3 P) (r : ℤ) (n : ℕ+) (i : Layer) :
    cluster P alternatingLaw r n i 0 =
      (dualityFunction (alternating 0) (some (r, n, i)) +
        dualityFunction (alternating 1) (some (r, n, i))) / 2 := by
  unfold cluster alternatingLaw
  simp only [initialCluster hp, integral_smul_measure]
  rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  norm_num [ENNReal.toReal_inv, smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem alternatingLong (p : ℤ) (b : ℕ) (hb : b ≠ 0) :
    dualityFunction (alternating p) (some (0, extendLength 1 b, .G)) = 0 := by
  have hlen : (extendLength 1 b : ℕ) = 1 + b := rfl
  have hw : ∃ j : ℕ, j ∈ Finset.range (1 + b) ∧ alternating p (j : ℤ) = .infectious := by
    by_cases hp : p % 2 = 0
    · exact ⟨0, Finset.mem_range.mpr (by omega), by simp [alternating, hp]⟩
    · have hp' : (1 + p) % 2 = 0 := by omega
      exact ⟨1, Finset.mem_range.mpr (by omega), by simp [alternating, hp']⟩
  obtain ⟨j, hj, hj'⟩ := hw
  have hprod : (∏ k ∈ Finset.range (1 + b), siteIndicator (alternating p) (k : ℤ) .susceptible) =
      0 := Finset.prod_eq_zero hj (by simp [siteIndicator, hj'])
  simp [dualityFunction, hlen, hprod]

/-- The alternating law has a single infectious-left length and equal cluster expectations
in the two phases. -/
example (t : ℝ) (ht : 0 ≤ t) :
    cluster P alternatingLaw 1 1 .G t = cluster P alternatingLaw 0 1 .G t ∧
      cluster P alternatingLaw 1 1 .J t = cluster P alternatingLaw 0 1 .J t ∧
      cluster P alternatingLaw 0 1 .G t = Real.exp (-10 * t) / 2 := by
  have h := (cluster_duality 2 3 (by norm_num) (by norm_num) P Q hP hQ).2.1
    alternatingLaw alternatingLaw_probability alternatingLaw_invariant
  refine ⟨h.1 1 0 1 .G t ht, h.1 1 0 1 .J t ht, ?_⟩
  rw [h.2.1 0 1 t ht, tsum_eq_single 0]
  · have hlen : extendLength 1 0 = 1 := rfl
    norm_num [hlen, alternatingInitial hP, dualityFunction, siteIndicator, alternating,
      Finset.prod_range_succ, div_eq_mul_inv]
  · intro b hb
    simp [alternatingInitial hP, alternatingLong _ _ hb]

/-- Recovery at the left border creates recovered-left clusters at rate 3 / 2
under the alternating initial law. -/
example : HasDerivWithinAt (fun t => cluster P alternatingLaw 0 1 .J t)
    (3 / 2) (Set.Ici 0) 0 := by
  have h := (cluster_duality 2 3 (by norm_num) (by norm_num) P Q hP hQ).2.1
    alternatingLaw alternatingLaw_probability alternatingLaw_invariant
  refine (h.2.2 0 1 0 le_rfl).congr_deriv ?_
  norm_num [alternatingInitial hP, extendLength, dualityFunction, siteIndicator,
    alternating, Finset.prod_range_succ]

private theorem boundedCluster_infectious (x : ℤ) :
    boundedCluster x = .infectious ↔ x = -2 ∨ x = 1 := by
  unfold boundedCluster
  split_ifs <;> simp_all

private theorem boundedPattern (r : ℤ) (n : ℕ+) (hr : r ≤ 0) :
    dualityFunction boundedCluster (some (r, n, .G)) =
      if r = -1 ∧ (n : ℕ) = 2 then 1 else 0 := by
  by_cases hl : r = -1
  · subst r
    by_cases hn : (n : ℕ) = 2
    · have e : n = 2 := Subtype.ext hn
      subst n
      norm_num [dualityFunction, boundedCluster, siteIndicator, Finset.prod_range_succ]
    · have hpos := n.pos
      have hright : ¬ (-(1 : ℤ) + ((n : ℕ) : ℤ) = -2 ∨
          -(1 : ℤ) + ((n : ℕ) : ℤ) = 1) := by omega
      have hi : siteIndicator boundedCluster (-(1 : ℤ) + ((n : ℕ) : ℤ)) .infectious = 0 :=
        ite_eq_right (fun e => hright ((boundedCluster_infectious _).mp e))
      simp only [hn, and_false, ite_false, dualityFunction, hi, mul_zero]
  · have hleft : ¬ (r - 1 = -2 ∨ r - 1 = 1) := by omega
    have hi : siteIndicator boundedCluster (r - 1) .infectious = 0 :=
      ite_eq_right (fun e => hleft ((boundedCluster_infectious _).mp e))
    simp only [hl, false_and, ite_false, dualityFunction, hi, zero_mul]

private theorem boundedInitial (a b : ℕ) :
    dualityFunction boundedCluster (some (-(a : ℤ), extendLength 1 b, .G)) =
      if a = 1 ∧ b = 1 then 1 else 0 := by
  rw [boundedPattern _ _ (by omega)]
  have hlen : (extendLength 1 b : ℕ) = 1 + b := rfl
  congr 1
  apply propext
  constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> omega

/-- The only contributing initial cluster has one additional susceptible site on the left. -/
example (t : ℝ) (ht : 0 ≤ t) :
    clusterFrom P boundedCluster 0 1 .G t = 2 * t * Real.exp (-10 * t) := by
  rw [(cluster_duality 2 3 (by norm_num) (by norm_num) P Q hP hQ).2.2
    boundedCluster 0 1 t ht, tsum_eq_single 1]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0 := boundedInitial 0 1
    have h1 := boundedInitial 1 1
    norm_num at h0 h1
    norm_num [initialCluster hP, h0, h1, Nat.choose]
    ring
  · intro b hb
    apply Finset.sum_eq_zero
    intro a _
    simp [initialCluster hP, boundedInitial, hb]

private theorem boundedInitialLeft (a b c : ℕ) :
    dualityFunction boundedCluster (some (-1 - (a : ℤ), extendLength (extendLength 1 c) b, .G)) =
      if a = 0 ∧ c + b = 1 then 1 else 0 := by
  rw [boundedPattern _ _ (by omega)]
  have hlen : (extendLength (extendLength 1 c) b : ℕ) = 1 + c + b := rfl
  congr 1
  apply propext
  constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> omega

/-- At the left endpoint of the initial cluster the length-one query grows to the right,
and the complete cluster contributes at series index zero. -/
example (t : ℝ) (ht : 0 ≤ t) :
    clusterFrom P boundedCluster (-1) 1 .G t = 2 * t * Real.exp (-10 * t) ∧
      clusterFrom P boundedCluster (-1) 2 .G t = Real.exp (-10 * t) := by
  have h := (cluster_duality 2 3 (by norm_num) (by norm_num) P Q hP hQ).2.2
  have hn₀ : extendLength 1 0 = 1 := rfl
  have hn₁ : extendLength 1 1 = 2 := rfl
  constructor
  · rw [h boundedCluster (-1) 1 t ht, tsum_eq_single 1]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      have h0 := boundedInitialLeft 0 1 0
      have h1 := boundedInitialLeft 1 1 0
      norm_num [hn₀] at h0 h1
      norm_num [initialCluster hP, h0, h1, Nat.choose]
      ring
    · intro b hb
      apply Finset.sum_eq_zero
      intro a _
      rw [initialCluster hP, ← hn₀, boundedInitialLeft]
      simp [hb]
  · rw [h boundedCluster (-1) 2 t ht, tsum_eq_single 0]
    · rw [Finset.sum_range_one]
      have h0 := boundedInitialLeft 0 0 1
      norm_num [hn₁] at h0
      norm_num [initialCluster hP, h0]
    · intro b hb
      apply Finset.sum_eq_zero
      intro a _
      rw [initialCluster hP, ← hn₁, boundedInitialLeft]
      simp [hb]

end
