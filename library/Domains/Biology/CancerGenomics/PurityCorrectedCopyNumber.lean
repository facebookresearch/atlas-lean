/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.Absolute
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Purity-corrected integer copy number

A tumour sample of purity `α` (the fraction of malignant cells, `0 < α ≤ 1`) mixes malignant
cells of ploidy `τ > 0` with diploid normal cells. At a locus where the malignant cells carry an
integer number `q` of copies, the observed copy ratio is `R = (α q + 2 (1 - α)) / D`
(`copyRatio α τ q`), where `D = α τ + 2 (1 - α)` (`mixCopy α τ`), which is the average copy
number across all cells of the sample when `τ` is the malignant cells' mean copy number (Carter
et al. 2012, Eq. 1). Zack et al. (2013, Online Methods, section 5) invert this relation,
`q = D R / α - 2 (1 - α) / α`, and, in samples for which ABSOLUTE estimates purity and ploidy,
replace `R` by the copy ratio `R' = q / τ` of the malignant cells (in-silico admixture removal)
before running GISTIC.

`copyRatio_purity_correction` states the inversion and the corrected ratio
`R' = (D R - 2 (1 - α)) / (α τ)`, an affine, strictly increasing function of `R` with slope
`D / (α τ) ≥ 1`: normal admixture contracts copy ratios toward `1` by the factor `α τ / D`, and
the correction dilates them back. Zack et al. print the corrected ratio as
`R / α - 2 (1 - α) / (α τ)`, which is its form when `D = τ`, that is when `τ = 2` or `α = 1`;
the general form is `(D R - 2 (1 - α)) / (α τ)`.

The identities hold for every `τ > 0`: they do not need `τ` to be the genome-wide mean of the
copy numbers, the value that makes the weighted mean of `R` equal to `1`
(`sum_mul_copyRatio_eq_one`).

## Main results

* `copyRatio_purity_correction`: inversion of the observed copy ratio, the corrected ratio and
  its slope, contraction toward `1` by the normal cells, and the diploid-tumour or pure-sample
  case.

## References

* T. I. Zack, S. E. Schumacher, S. L. Carter et al., *Pan-cancer patterns of somatic copy
  number alteration*, Nat. Genet. 45 (2013), 1134–1140 (Online Methods, section 5,
  "Impurity-corrected GISTIC").
* S. L. Carter et al., *Absolute quantification of somatic DNA alterations in human cancer*,
  Nat. Biotechnol. 30 (2012), 413–421 (Eq. 1).
-/

public section

namespace Domains.Biology.CancerGenomics.PurityCorrectedCopyNumber

open MathlibExt.Biology.CancerGenomics.Absolute

/-- **Purity-corrected integer copy number** (Zack et al. 2013, Online Methods, section 5,
"Impurity-corrected GISTIC"; Carter et al. 2012, Eq. 1). Let `0 < α ≤ 1` be the purity and
`0 < τ` the ploidy of the malignant cells, let `D = α τ + 2 (1 - α)` (`mixCopy α τ`), and for an
integer copy number `q ≥ 0` of the malignant cells (`q : ℕ`) let
`R(q) = (α q + 2 (1 - α)) / D` (`copyRatio α τ q`) be the observed copy ratio. Then:

* **Inversion.** The map `q ↦ R(q)` is affine, `R(q) = slope α τ * q + intercept α τ` with
  slope `α / D` and intercept `2 (1 - α) / D`, and injective, and
  `q = D R(q) / α - 2 (1 - α) / α` for every `q`.
* **Corrected ratio.** For every `q`, `q / τ` is the copy ratio `copyRatio 1 τ q` of a pure
  tumour, and `q / τ = (D R(q) - 2 (1 - α)) / (α τ)`. The map
  `R ↦ (D R - 2 (1 - α)) / (α τ)` on `ℝ` equals `R ↦ (D / (α τ)) R - 2 (1 - α) / (α τ)` and is
  strictly increasing, and `D / (α τ) = 1 + 2 (1 - α) / (α τ) ≥ 1`.
* **Contraction.** For every `q`, `R(q) - 1 = (α τ / D) (q / τ - 1)` and
  `q / τ - 1 = (D / (α τ)) (R(q) - 1)`, and `0 < α τ / D ≤ 1`.
* **Diploid tumour or pure sample.** If `τ = 2` or `α = 1`, then `D = τ`,
  `q / τ = R(q) / α - 2 (1 - α) / (α τ)` for every `q` (the form in which Zack et al. print
  the corrected ratio), and `α τ / D = α`. -/
theorem copyRatio_purity_correction {α τ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ) :
    ((∀ q : ℕ, copyRatio α τ q = slope α τ * q + intercept α τ) ∧
      Function.Injective (fun q : ℕ => copyRatio α τ q) ∧
      ∀ q : ℕ, (q : ℝ) = mixCopy α τ * copyRatio α τ q / α - 2 * (1 - α) / α) ∧
    ((∀ q : ℕ, copyRatio 1 τ q = q / τ ∧
        (q : ℝ) / τ = (mixCopy α τ * copyRatio α τ q - 2 * (1 - α)) / (α * τ)) ∧
      (∀ R : ℝ, (mixCopy α τ * R - 2 * (1 - α)) / (α * τ) =
        mixCopy α τ / (α * τ) * R - 2 * (1 - α) / (α * τ)) ∧
      StrictMono (fun R : ℝ => (mixCopy α τ * R - 2 * (1 - α)) / (α * τ)) ∧
      mixCopy α τ / (α * τ) = 1 + 2 * (1 - α) / (α * τ) ∧
      1 ≤ mixCopy α τ / (α * τ)) ∧
    ((∀ q : ℕ, copyRatio α τ q - 1 = α * τ / mixCopy α τ * ((q : ℝ) / τ - 1) ∧
        (q : ℝ) / τ - 1 = mixCopy α τ / (α * τ) * (copyRatio α τ q - 1)) ∧
      0 < α * τ / mixCopy α τ ∧ α * τ / mixCopy α τ ≤ 1) ∧
    (τ = 2 ∨ α = 1 → mixCopy α τ = τ ∧
      (∀ q : ℕ, (q : ℝ) / τ = copyRatio α τ q / α - 2 * (1 - α) / (α * τ)) ∧
      α * τ / mixCopy α τ = α) := by
  have hD : 0 < mixCopy α τ := mixCopy_pos hα0.le hα1 hτ
  have hD0 : mixCopy α τ ≠ 0 := hD.ne'
  have hα00 : α ≠ 0 := hα0.ne'
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hατ : 0 < α * τ := mul_pos hα0 hτ
  have hinv (q : ℕ) :
      (q : ℝ) = mixCopy α τ * copyRatio α τ q / α - 2 * (1 - α) / α := by
    unfold copyRatio
    field_simp
    unfold mixCopy
    ring
  have hcorr (q : ℕ) :
      (q : ℝ) / τ = (mixCopy α τ * copyRatio α τ q - 2 * (1 - α)) / (α * τ) := by
    unfold copyRatio
    field_simp
    unfold mixCopy
    ring
  refine ⟨⟨fun q => copyRatio_eq_slope_mul_add_intercept α τ q, ?_, hinv⟩,
    ⟨fun q => ⟨?_, hcorr q⟩, fun R => by ring, ?_, ?_, ?_⟩,
    ⟨fun q => ⟨?_, ?_⟩, div_pos hατ hD, ?_⟩, ?_⟩
  · intro m n h
    have h' : copyRatio α τ m = copyRatio α τ n := h
    have hmn : (m : ℝ) = n := by rw [hinv m, hinv n, h']
    exact_mod_cast hmn
  · norm_num [copyRatio, mixCopy]
  · intro a b hab
    have := mul_lt_mul_of_pos_left hab hD
    exact div_lt_div_of_pos_right (by linarith) hατ
  · unfold mixCopy
    field_simp
  · rw [one_le_div hατ]
    unfold mixCopy
    linarith
  · unfold copyRatio
    field_simp
    unfold mixCopy
    ring
  · unfold copyRatio
    field_simp
    unfold mixCopy
    ring
  · rw [div_le_one hD]
    unfold mixCopy
    linarith
  · intro hcase
    have hDτ : mixCopy α τ = τ := by
      unfold mixCopy
      rcases hcase with h | h
      · rw [h]
        ring
      · rw [h]
        ring
    refine ⟨hDτ, fun q => ?_, ?_⟩
    · rw [hcorr q, hDτ]
      field_simp
    · rw [hDτ]
      field_simp

end Domains.Biology.CancerGenomics.PurityCorrectedCopyNumber
