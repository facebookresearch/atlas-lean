/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Haplotyping.FuzzyConflictGraph
public import CSLibExt.Bioinformatics.Haplotyping.MECFailure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Examples for inter-fragment distance and fuzzy conflict graphs

The three rows are taken from figure 1 of Mazrouee and Wang (2014), as discussed in section 2.3:
<https://doi.org/10.1093/bioinformatics/btu442>. The finite cut and MEC calculations below
use just those three rows, not the entire matrix in the figure.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Haplotyping.FuzzyConflictGraph

open Finset

-- Joint absence contributes zero; only one-sided missingness contributes the pivot.
private theorem missingCalls : alleleDissim none none = 0 ∧
    alleleDissim none (some true) = 1 / 2 ∧ alleleDissim (some false) none = 1 / 2 := by
  exact ⟨rfl, rfl, rfl⟩

-- Figure 1: keep the five jointly missing sites, not just the 000, 111 and 010 blocks.
private def paperSites : Finset (Fin 8) := {2, 3, 4}

private def rows (i : Fin 3) (j : Fin 8) : Option Bool :=
  if j ∈ paperSites then some (i == 1 || (i == 2 && j == 3)) else none

private theorem paperUnion (i k : Fin 3) : coveredUnion (rows i) (rows k) = paperSites := by
  ext j
  by_cases h : j ∈ paperSites <;> simp [coveredUnion, rows, h]

private theorem paperDistance (i k : Fin 3) : interFragmentDist (rows i) (rows k) =
    (alleleDissim (rows i 2) (rows k 2) + alleleDissim (rows i 3) (rows k 3) +
      alleleDissim (rows i 4) (rows k 4)) / 3 := by
  rw [interFragmentDist, paperUnion]
  have hc : paperSites.card = 3 := by decide
  norm_num [hc, paperSites, add_assoc]

private theorem paperEdges : interFragmentDist (rows 0) (rows 1) = 1 ∧
    interFragmentDist (rows 0) (rows 2) = 1 / 3 ∧ interFragmentDist (rows 1) (rows 2) = 2 / 3 := by
  norm_num [paperDistance, rows, paperSites, alleleDissim]

-- Disjoint, but both rows contain an observation.
private theorem disjointCoverage : interFragmentDist (fun j : Fin 2 => if j = 0 then some false
    else none) (fun j => if j = 1 then some true else none) = 1 / 2 := by
  apply interFragmentDist_of_disjoint
  decide

-- Even two all-missing rows yield the pivot rather than a zero-distance self match.
private theorem emptyCoverage :
    interFragmentDist (fun _ : Fin 2 => none) (fun _ => none) = 1 / 2 := by
  apply interFragmentDist_of_disjoint
  decide

-- The equality characterization applies with no nonempty-union hypothesis.
private theorem emptyPivot : interFragmentDist (fun _ : Fin 0 => none) (fun _ => none) = 1 / 2 :=
  (interFragmentDist_eq_half_iff _ _).2 (by decide)

/-- For every read matrix `D` with `r` reads and `n` sites and every haplotype `h`, the MEC
score against `h` and its pointwise complement equals `D.profiledMEC h`. -/
theorem mecScore_eq_profiledMEC {r n : ℕ} (D : ReadData r n) (h : Fin n → Bool) :
    mecScore D.allele h (fun j => !(h j)) = D.profiledMEC h := by
  simp only [mecScore, ReadData.profiledMEC, coveredHamming, ReadData.rowFlips,
    ReadData.covered, Bool.xor_false, Bool.xor_true]

-- The row minima against the constant haplotypes are 0, 0, and 1.
private theorem paperMEC : mecScore rows (fun _ => false) (fun _ => true) = 1 := by decide

private theorem edgeTable (i k : Fin 3) : fuzzyWeight rows i k =
    (if i = k then 0 else if i ≠ 2 ∧ k ≠ 2 then 1 else if i ≠ 0 ∧ k ≠ 0 then 2 / 3 else 1 / 3) := by
  fin_cases i <;> fin_cases k <;>
    norm_num [fuzzyWeight, paperDistance, rows, paperSites, alleleDissim]

private theorem total : fuzzyTotalEdgeWeight rows = 2 := by
  norm_num [fuzzyTotalEdgeWeight, Fin.sum_univ_three, edgeTable]

-- With all eight vertex subsets equally likely, the mean is 1, half the total edge weight.
private theorem paperAverage : (∑ S : Finset (Fin 3), fuzzyCutWeight rows S) / 8 =
    fuzzyTotalEdgeWeight rows / 2 ∧ (∑ S : Finset (Fin 3), fuzzyCutWeight rows S) / 8 = 1 := by
  have hav := average_fuzzyCutWeight rows
  norm_num at hav
  exact ⟨hav, by rw [hav, total]; norm_num⟩

-- Separating the 111 row from 000 and 010 attains the optimum, 5/3.
private theorem best : fuzzyCutWeight rows {1} = 5 / 3 ∧
    ∀ T : Finset (Fin 3), fuzzyCutWeight rows T ≤ 5 / 3 := by
  constructor
  · norm_num [fuzzyCutWeight, Fin.sum_univ_three, edgeTable]
  · intro T
    by_cases h₀ : (0 : Fin 3) ∈ T <;> by_cases h₁ : (1 : Fin 3) ∈ T <;>
      by_cases h₂ : (2 : Fin 3) ∈ T <;>
      norm_num [fuzzyCutWeight, Fin.sum_univ_three, edgeTable, h₀, h₁, h₂]

-- The nonoptimal cut isolating 010 has weight 1: it beats half of every cut, including OPT.
private theorem halfApprox : fuzzyCutWeight rows {2} = 1 ∧
    ∀ T : Finset (Fin 3), fuzzyCutWeight rows T / 2 ≤ fuzzyCutWeight rows {2} := by
  have hw : fuzzyCutWeight rows {2} = 1 := by
    norm_num [fuzzyCutWeight, Fin.sum_univ_three, edgeTable]
  refine ⟨hw, fun T => ?_⟩
  rw [hw]
  linarith [best.2 T]

end Cslib.Bioinformatics.Haplotyping.FuzzyConflictGraph
