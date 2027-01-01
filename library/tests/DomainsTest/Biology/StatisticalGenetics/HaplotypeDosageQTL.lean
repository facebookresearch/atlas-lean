/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.HaplotypeDosageQTL

/-! # Boundary cases of the haplotype-dosage identities -/

open WantedExt.Biology.HaplotypeDosageQTLWanted MeasureTheory ProbabilityTheory

variable (d : Diallel) (P : InheritancePosterior d) (b : BayesianSpecification d)
  (y : Observation d → ℝ) (level : ℝ) (hlevel : 0 < level ∧ level < 1)
  (hfit : FitRegularity d P b y)

include hlevel hfit

-- In a diploid the single position pair has a label law equal to the unscaled dosage.
example (h : d.ploidy = 2) (i : Fin d.clones) (j : Fin d.loci) (k : Dip d) :
    (diplotypeLabelLaw d P i j k).toReal = diplotypeDosage d P i j k := by
  have hd := (model_identities d P b y level hlevel hfit).2.1 i j |>.2 k
  rw [h, Nat.choose_self, Nat.cast_one, div_one] at hd
  exact hd

-- A tetraploid has six pairs, regardless of its posterior over genotype multisets.
example (h : d.ploidy = 4) (i : Fin d.clones) (j : Fin d.loci) :
    (∑ k, diplotypeDosage d P i j k) = 6 := by
  have hd := ((model_identities d P b y level hlevel hfit).1 i j).2
  rw [hd, h, show Nat.choose 4 2 = 6 from rfl]
  norm_num

-- The product of posteriors is used even when the two locus arguments coincide.
example (i : Fin d.clones) (j : Fin d.loci) (k : Hap d) :
    epistasisDosage d P i j j k k = haplotypeDosage d P i j k ^ 2 := by
  obtain ⟨_, _, hep, _⟩ := model_identities d P b y level hlevel hfit
  rw [hep, sq]

-- For a selfed population the two parental combining abilities coincide.
example (α : Fin d.loci → Hap d → ℝ) (j : Fin d.loci) (q : Fin d.populations)
    (h : d.sire q = d.dam q) :
    expectedCrossAdditive d α j q = d.ploidy * generalCombiningAbility d α j (d.dam q) := by
  obtain ⟨_, _, _, hcross, _⟩ := model_identities d P b y level hlevel hfit
  rw [hcross, h]
  ring

-- Even on the diagonal, the two draws are independent, not a single shared draw.
example (i : Fin d.clones) (j : Fin d.loci) :
    additiveRelationship d P {j} i i = (d.ploidy : ℝ) *
      labelEqualityProbability (homologLabelLaw d P i j) (homologLabelLaw d P i j) := by
  have ha := (model_identities d P b y level hlevel hfit).2.2.2.2.1 {j}
    (Finset.singleton_nonempty j) |>.2.2 i i |>.1
  simpa [matchingProbability] using ha

-- The two polygenic effects have zero cross covariance, including for the same clone.
example (j : Fin d.loci) (hj : j ∈ d.scan) (i i' : Fin d.clones) :
    covariance (fun u => u.ofLp (false, i)) (fun u => u.ofLp (true, i'))
      (polygenicLaw d P b j) = 0 := by
  have hc := (model_identities d P b y level hlevel hfit).2.2.2.2.2.1 j hj
  rw [hc.2]
  rfl

-- Both choices of fit have the stated density even for an empty set of QTL loci.
example (qtl : Bool) (θ : Parameters d) :
    responseLaw d P b ∅ qtl θ =
      volume.withDensity (fun z => ENNReal.ofReal (likelihood d P b ∅ qtl z θ)) :=
  (model_identities d P b y level hlevel hfit).2.2.2.2.2.2.1 ∅ qtl θ

-- Meeting the CDF bound does not make a tie at the cutoff a detection.
example (j : Fin d.loci) (htie : detectionScore d P b j y = permutationThreshold d P b y level) :
    1 - level ≤ permutationCDF d P b y (permutationThreshold d P b y level) ∧
      ¬ detected d P b y level j := by
  obtain ⟨hcut, hdet⟩ := (model_identities d P b y level hlevel hfit).2.2.2.2.2.2.2
  exact ⟨hcut, fun hj => htie.not_gt ((hdet j).mp hj).2⟩
