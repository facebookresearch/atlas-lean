/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.AssociationTests.SelectedBenjaminiHochberg

import Mathlib.Tactic.NormNum

/-!
# Selected Benjamini–Hochberg examples

The examples check ambient-family thresholds and FDR control for a comonotone uniform
family with a proper selection and with data-dependent empty and nonempty selections.
-/

@[expose] public section

namespace DomainsTest.Biology.SelectedBenjaminiHochberg

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.MultipleTesting
open MathlibExt.Biology.StatisticalGenetics.AssociationTests.Calibration
open WantedExt.Biology.SelectedBenjaminiHochbergWanted

private theorem bh_constant (n : ℕ) (hn : 0 < n) (q : ℝ) (hq : 0 ≤ q) (u : ℝ) :
    bhRejections q (fun _ : Fin n => u) = if u ≤ q then Finset.univ else ∅ := by
  classical
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  by_cases hu : u ≤ q
  · have hindex : bhIndex q (fun _ : Fin n => u) = n := by
      apply le_antisymm (bhIndex_le _ _) (le_bhIndex le_rfl _)
      simp [numBelow, hu, hn']
    simp [bhRejections, hindex, hu, hn']
  · have hthreshold : q * (bhIndex q (fun _ : Fin n => u) : ℝ) / n ≤ q := by
      apply (div_le_iff₀ (by exact_mod_cast hn)).mpr
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast bhIndex_le q (fun _ : Fin n => u)) hq
    rw [ite_eq_right hu]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hu ((Finset.mem_filter.mp hi).2.trans hthreshold)

private theorem selected_constant (M : ℕ) (q : ℝ) (hq : 0 ≤ q)
    (S : Finset (Fin M)) (hS : 0 < S.card) (u : ℝ) :
    selectedBHRejections M q S (fun _ => u) =
      if u ≤ q * S.card / M then S else ∅ := by
  classical
  rw [selectedBHRejections, bh_constant S.card hS _ (by positivity)]
  split_ifs with hu
  · change (Finset.univ.image (Subtype.val ∘ S.equivFin.symm)) = S
    rw [← Finset.image_image, Finset.image_univ_equiv]
    exact Finset.attach_image_val
  · exact Finset.image_empty _

private def pair : Finset (Fin 3) := {0, 1}

private theorem selected_pair (u : ℝ) :
    selectedBHRejections 3 (1 / 2) pair (fun _ => u) =
      if u ≤ 1 / 3 then pair else ∅ := by
  simpa [pair] using selected_constant 3 (1 / 2) (by norm_num) pair (by norm_num [pair]) u

example : selectedBHRejections 3 (1 / 2) pair (fun _ => (2 / 5 : ℝ)) = ∅ := by
  rw [selected_pair]
  norm_num

example : selectedBHRejections 3 (1 / 2) pair (fun _ => (1 / 4 : ℝ)) = pair := by
  rw [selected_pair]
  norm_num

private instance : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by simp⟩

private theorem uniform_prds : IsPRDSOn (volume.restrict (Set.Icc (0 : ℝ) 1))
    (fun _ : Fin 3 => id) Finset.univ := by
  apply isPRDSOn_of_monotone_comp _ _ (fun _ => measurable_id)
  intro i hi
  exact ⟨fun u _ => u, fun _ _ h _ => h, fun _ => rfl⟩

private noncomputable def count (x : Fin 3 → ℝ) : ℕ := if x 0 ≤ 1 / 3 then 2 else 0

private theorem measurable_count : Measurable count :=
  Measurable.ite (measurableSet_le (measurable_pi_apply 0) measurable_const)
    measurable_const measurable_const

private theorem antitone_count : Antitone count := by
  intro x y hxy
  dsimp only [count]
  split_ifs with hy hx hx
  · rfl
  · exact (hx ((hxy 0).trans hy)).elim
  · norm_num
  · rfl

private noncomputable def adaptiveSelection (u : ℝ) : Finset (Fin 3) :=
  if u ≤ 1 / 3 then pair else ∅

private theorem adaptive_rejections (u : ℝ) :
    selectedBHRejections 3 (1 / 2) (adaptiveSelection u) (fun _ => u) =
      if u ≤ 1 / 3 then pair else ∅ := by
  classical
  change selectedBHRejections 3 (1 / 2) (if u ≤ 1 / 3 then pair else ∅) (fun _ => u) = _
  by_cases hu : u ≤ 1 / 3
  · rw [ite_eq_left hu, selected_pair, ite_eq_left hu]
  · rw [ite_eq_right hu]
    change (bhRejections 0 (fun _ : Fin 0 => u)).image _ = ∅
    rw [Subsingleton.elim (bhRejections 0 (fun _ : Fin 0 => u)) ∅]
    exact Finset.image_empty _

private theorem measurable_pair_event (i : Fin 3) :
    MeasurableSet {u : ℝ | i ∈ if u ≤ 1 / 3 then pair else ∅} := by
  classical
  by_cases hi : i ∈ pair
  · convert (measurableSet_le measurable_id measurable_const :
      MeasurableSet {u : ℝ | u ≤ 1 / 3}) using 1
    ext u
    by_cases hu : u ≤ 1 / 3 <;> simp only [Set.mem_ofPred_eq, hu, ite_true, ite_false,
      hi, Finset.notMem_empty, iff_self]
  · convert (MeasurableSet.empty : MeasurableSet (∅ : Set ℝ)) using 1
    ext u
    by_cases hu : u ≤ 1 / 3 <;> simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      hu, ite_true, ite_false, hi, Finset.notMem_empty, iff_self]

example : (∫ u, falseDiscoveryProportion Finset.univ
    (selectedBHRejections 3 (1 / 2) pair (fun _ => u))
    ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) ≤ 1 / 2 := by
  have h := integral_falseDiscoveryProportion_selectedBHRejections_le ℝ
    (volume.restrict (Set.Icc (0 : ℝ) 1)) 3 (by norm_num)
    (fun _ : Fin 3 => id) (fun _ => measurable_id)
    (fun _ => ae_restrict_mem measurableSet_Icc) Finset.univ
    (fun _ _ => HasLaw.id) uniform_prds (1 / 2) (by norm_num) (by norm_num)
    (fun _ => pair) (fun i => by
      change MeasurableSet {u : ℝ | i ∈ selectedBHRejections 3 (1 / 2) pair (fun _ => u)}
      simpa only [selected_pair] using measurable_pair_event i) count measurable_count
    (Filter.Eventually.of_forall fun u => by
      change (selectedBHRejections 3 (1 / 2) pair (fun _ => u)).card = count (fun _ => u)
      rw [selected_pair]
      dsimp only [count]
      split_ifs <;> norm_num [pair])
    (fun _ _ _ _ hxy => antitone_count hxy)
  simpa using h.1

example : (∫ u, falseDiscoveryProportion Finset.univ
    (selectedBHRejections 3 (1 / 2) (adaptiveSelection u) (fun _ => u))
    ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) ≤ 1 / 2 := by
  have h := integral_falseDiscoveryProportion_selectedBHRejections_le ℝ
    (volume.restrict (Set.Icc (0 : ℝ) 1)) 3 (by norm_num)
    (fun _ : Fin 3 => id) (fun _ => measurable_id)
    (fun _ => ae_restrict_mem measurableSet_Icc) Finset.univ
    (fun _ _ => HasLaw.id) uniform_prds (1 / 2) (by norm_num) (by norm_num)
    adaptiveSelection (fun i => by
      change MeasurableSet {u : ℝ | i ∈
        selectedBHRejections 3 (1 / 2) (adaptiveSelection u) (fun _ => u)}
      simpa only [adaptive_rejections] using measurable_pair_event i) count measurable_count
    (Filter.Eventually.of_forall fun u => by
      change (selectedBHRejections 3 (1 / 2) (adaptiveSelection u) (fun _ => u)).card =
        count (fun _ => u)
      rw [adaptive_rejections]
      dsimp only [count]
      split_ifs <;> norm_num [pair])
    (fun _ _ _ _ hxy => antitone_count hxy)
  simpa using h.1

example : (volume.restrict (Set.Icc (0 : ℝ) 1)) {u | adaptiveSelection u = pair} =
    ENNReal.ofReal (1 / 3) := by
  have hne : pair ≠ ∅ := by norm_num [pair]
  have heq : {u | adaptiveSelection u = pair} = Set.Iic (1 / 3 : ℝ) := by
    ext u
    change (if u ≤ 1 / 3 then pair else ∅) = pair ↔ u ≤ 1 / 3
    by_cases hu : u ≤ 1 / 3 <;> simp only [hu, ite_true, ite_false, hne.symm, eq_self]
  rw [heq, Measure.restrict_apply measurableSet_Iic]
  have hset : Set.Iic (1 / 3 : ℝ) ∩ Set.Icc 0 1 = Set.Icc 0 (1 / 3 : ℝ) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor <;> intro h
    · exact ⟨h.2.1, h.1⟩
    · exact ⟨h.2, h.1, by linarith [h.2]⟩
  rw [hset]
  norm_num

example : (volume.restrict (Set.Icc (0 : ℝ) 1)) {u | adaptiveSelection u = ∅} =
    ENNReal.ofReal (2 / 3) := by
  have hne : pair ≠ ∅ := by norm_num [pair]
  have heq : {u | adaptiveSelection u = ∅} = Set.Ioi (1 / 3 : ℝ) := by
    ext u
    change (if u ≤ 1 / 3 then pair else ∅) = ∅ ↔ 1 / 3 < u
    by_cases hu : u ≤ 1 / 3
    · simp only [ite_eq_left hu, hne, not_lt_of_ge hu]
    · simp only [ite_eq_right hu, eq_self, not_le.mp hu]
  rw [heq, Measure.restrict_apply measurableSet_Ioi]
  have hset : Set.Ioi (1 / 3 : ℝ) ∩ Set.Icc 0 1 = Set.Ioc (1 / 3 : ℝ) 1 := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
    constructor <;> intro h
    · exact ⟨h.1, h.2.2⟩
    · exact ⟨h.1, by linarith [h.1], h.2⟩
  rw [hset]
  norm_num

example : selectedBHRejections 3 0 pair (fun _ => (1 / 4 : ℝ)) = ∅ := by
  rw [selected_constant 3 0 (by norm_num) pair (by norm_num [pair]) (1 / 4)]
  norm_num

example : selectedBHRejections 3 (1 / 2) ∅ (fun _ => (1 / 4 : ℝ)) = ∅ := by
  change (bhRejections 0 (fun _ : Fin 0 => (1 / 4 : ℝ))).image _ = ∅
  rw [Subsingleton.elim (bhRejections 0 (fun _ : Fin 0 => (1 / 4 : ℝ))) ∅]
  exact Finset.image_empty _

end DomainsTest.Biology.SelectedBenjaminiHochberg
