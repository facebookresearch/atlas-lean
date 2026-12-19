/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.PenalizedPairwiseDifferenceClustering

/-! Tests for the CliP estimate set: a selection rule that keeps nothing gives no estimate, and a
one-variant instance with zero penalty has an estimate. -/

namespace DomainsTest.Biology.CancerGenomics.PenalizedPairwiseDifferenceClustering

open Domains.Biology.CancerGenomics.PenalizedPrevalenceClustering
open Domains.Biology.CancerGenomics.PenalizedPrevalenceClustering renaming multiplicity → clipMult
open MathlibExt.Biology.CancerGenomics.Absolute
open WantedExt.Biology.PenalizedPairwiseDifferenceClusteringWanted

-- One variant with one variant read out of four and clonal copy number two.
private def v : Variant := ⟨4, 1, 2, by decide, by decide⟩

-- At purity one the multiplicity is one, so the expected VAF at logit zero is 1/4 = r/n.
private theorem vaf_zero : expectedVAF 1 v 0 = 1 / 4 := by
  norm_num [expectedVAF, clipMult, v, mixCopy, Real.sigmoid_zero, round_eq]

-- The CliP estimates for this variant at purity one, with the single tuning parameter 0, the
-- zero penalty and a given selection rule.
private def est (select : ℝ → (Fin 1 → ℝ) → Prop) :=
  clipEstimates 1 1 (fun _ => v) {0} (fun _ _ => 0) select one_pos ⟨one_pos, le_rfl⟩
    (Finset.singleton_nonempty 0) (by simp) (fun _ _ => rfl) (fun _ _ _ _ => le_rfl)

-- A selection rule that keeps no pair leaves no estimate.
example : (est fun _ _ => False).1 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro ⟨lam, ω, P⟩ h
  exact (((est fun _ _ => False).2 lam ω P).1 h).2.2.1

-- Logit zero fits exactly, it is a single cluster holding all the variants, and keeping every
-- pair gives the estimate (0, 0, its partition).
example : (0, (fun _ => 0 : Fin 1 → ℝ), Setoid.ker (fun _ : Fin 1 => (0 : ℝ))) ∈
    (est fun _ _ => True).1 := by
  have hvaf : expectedVAF 1 v 0 ∈ Set.Ioo 0 1 := by
    rw [vaf_zero]
    constructor <;> norm_num
  have hfit : IsClipFit 1 (fun _ : Fin 1 => v) (fun _ => 0) (fun _ => 0) :=
    (clipFit_zero_iff ⟨one_pos, le_rfl⟩ (fun _ => v) (fun _ => 0) (fun _ => hvaf)
      (fun _ => by rw [vaf_zero]; norm_num [v]) (fun _ => 0) (fun _ => hvaf)).2
      (fun _ => by rw [vaf_zero]; norm_num [v])
  refine ((est fun _ _ => True).2 _ _ _).2 ⟨by simp, hfit, trivial, id, ⟨fun _ _ h => h,
    fun _ _ => rfl, fun i hi => absurd hi ?_⟩, rfl⟩
  have : 0 < (fittedCluster (fun _ : Fin 1 => (0 : ℝ)) i).card :=
    Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  omega

end DomainsTest.Biology.CancerGenomics.PenalizedPairwiseDifferenceClustering
