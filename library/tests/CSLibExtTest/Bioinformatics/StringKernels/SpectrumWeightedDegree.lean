/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.StringKernels.SpectrumWeightedDegree

/-!
# Spectrum and weighted degree string kernel tests

Over the alphabet `Fin 2`, with `x = 010` and `x' = 100` and `ℓ = 2`: the counts of `2`-mers, the
`1`- and `2`-spectrum kernels, the weighted degree kernel with the weights `2/3, 1/3` of
`weightedDegreeWeight 2`, and the mixed spectrum kernel with the same weights. The sequences `01`
and `10` have the same `1`-spectrum but share no letter at the same position, so the weighted
degree kernel separates them. The weights for `ℓ = 3`, the theorems instantiated, and the memory
holding the instance `ℓ = 2`, `010`, `100` for the real RAM.
-/

namespace Cslib.Bioinformatics.StringKernels.Tests

open Finset Cslib.Bioinformatics.StringKernels
open Cslib.Bioinformatics.Assembly.DeBruijn (kmers)
open Cslib.Bioinformatics.Filtering.KmerSpectrumFilter renaming spectrum → kmerSpectrum

/-- The sequence `010`. -/
private def x₁ : List (Fin 2) := [0, 1, 0]

/-- The sequence `100`. -/
private def x₂ : List (Fin 2) := [1, 0, 0]

-- `010` has the `2`-mers `01` and `10`, once each, and no `00`.
example : kmerSpectrum 2 x₁ ![0, 1] = 1 ∧ kmerSpectrum 2 x₁ ![1, 0] = 1 ∧
    kmerSpectrum 2 x₁ ![0, 0] = 0 := by
  decide

-- The two sequences share only the `2`-mer `10`.
example : spectrumKernel 2 x₁ x₂ = 1 := by
  decide

-- Each has two `0`s and one `1`: `2 · 2 + 1 · 1 = 5`.
example : spectrumKernel 1 x₁ x₂ = 5 := by
  decide

-- The weights for `ℓ = 2` are `2/3` and `1/3`.
example : weightedDegreeWeight 2 1 = 2 / 3 ∧ weightedDegreeWeight 2 2 = 1 / 3 := by
  norm_num [weightedDegreeWeight]

-- The positions of equal substrings: one for length `1` (the last letter), none for length `2`.
private theorem matches_one :
    #{l ∈ range (min x₁.length x₂.length + 1 - 1) | (x₁.drop l).take 1 = (x₂.drop l).take 1} =
      1 := by
  decide

private theorem matches_two :
    #{l ∈ range (min x₁.length x₂.length + 1 - 2) | (x₁.drop l).take 2 = (x₂.drop l).take 2} =
      0 := by
  decide

-- The weighted degree kernel with these weights: `2/3 · 1 + 1/3 · 0 = 2/3`.
example : weightedDegreeKernel 2 (weightedDegreeWeight 2) x₁ x₂ = 2 / 3 := by
  rw [weightedDegreeKernel, show (Icc 1 2 : Finset ℕ) = {1, 2} from by decide,
    sum_insert (by decide), sum_singleton, matches_one, matches_two]
  norm_num [weightedDegreeWeight]

-- The mixed spectrum kernel with the same weights: `2/3 · 5 + 1/3 · 1 = 11/3`.
example : mixedSpectrumKernel 2 (weightedDegreeWeight 2) x₁ x₂ = 11 / 3 := by
  rw [mixedSpectrumKernel, show (Icc 1 2 : Finset ℕ) = {1, 2} from by decide,
    sum_insert (by decide), sum_singleton,
    show spectrumKernel 1 x₁ x₂ = 5 from by decide, show spectrumKernel 2 x₁ x₂ = 1 from by decide]
  norm_num [weightedDegreeWeight]

/-! ### Position matters for the weighted degree kernel only -/

-- `01` and `10` have the same `1`-mers, so the same `1`-spectrum against any sequence.
example (x' : List (Fin 2)) : spectrumKernel 1 [0, 1] x' = spectrumKernel 1 [1, 0] x' :=
  ((weightedDegreeKernel_eq_sum_spectrumKernel 1 fun _ => 1).2 1 [0, 1] [1, 0] x'
    (by decide)).2

-- Against `01`, the weighted degree kernel of order `1` with weight `1` counts the positions with
-- the same letter: two for `01`, none for `10`.
example : weightedDegreeKernel 1 (fun _ => 1) [0, 1] [(0 : Fin 2), 1] = 2 ∧
    weightedDegreeKernel 1 (fun _ => 1) [1, 0] [(0 : Fin 2), 1] = 0 := by
  constructor
  · rw [weightedDegreeKernel, show (Icc 1 1 : Finset ℕ) = {1} from by decide, sum_singleton,
      show #{l ∈ range (min [(0 : Fin 2), 1].length [(0 : Fin 2), 1].length + 1 - 1) |
        ([(0 : Fin 2), 1].drop l).take 1 = ([(0 : Fin 2), 1].drop l).take 1} = 2 from by decide]
    norm_num
  · rw [weightedDegreeKernel, show (Icc 1 1 : Finset ℕ) = {1} from by decide, sum_singleton,
      show #{l ∈ range (min [(1 : Fin 2), 0].length [(0 : Fin 2), 1].length + 1 - 1) |
        ([(1 : Fin 2), 0].drop l).take 1 = ([(0 : Fin 2), 1].drop l).take 1} = 0 from by decide]
    norm_num

/-! ### The theorems instantiated -/

-- The weights for `ℓ = 3`, `1/2, 1/3, 1/6`, add up to `1`.
example : weightedDegreeWeight 3 1 = 1 / 2 ∧ weightedDegreeWeight 3 2 = 1 / 3 ∧
    weightedDegreeWeight 3 3 = 1 / 6 := by
  norm_num [weightedDegreeWeight]

example : ∑ d ∈ Icc 1 3, weightedDegreeWeight 3 d = 1 :=
  (weightedDegreeWeight_sum 3).1 (by decide)

-- The weighted degree kernel with the weights for `ℓ = 3` is positive definite.
example : MathlibExt.Analysis.InnerProductSpace.PositiveDefiniteKernel.IsPosDefKernel
    (weightedDegreeKernel (α := Fin 4) 3 (weightedDegreeWeight 3)) :=
  (isPosDefKernel_spectrum_mixed_weightedDegree 3).2.2.2.1 _ fun d hd =>
    ((weightedDegreeWeight_sum 3).2.1 d hd).le

-- `(k₂ + 1)³` is positive definite on DNA sequences.
example : MathlibExt.Analysis.InnerProductSpace.PositiveDefiniteKernel.IsPosDefKernel
    fun x x' : List (Fin 4) => ((spectrumKernel 2 x x' : ℝ) + 1) ^ 3 :=
  (spectrumKernel_add_pow_eq_inner 2 3 zero_le_one).2

-- Only the `2`-mers of `010` contribute to its spectrum kernel with `100`.
example : spectrumKernel 2 x₁ x₂ = ∑ s ∈ univ.filter (fun s : Fin 2 → Fin 2 => List.ofFn s ∈
    kmers 2 x₁), kmerSpectrum 2 x₁ s * kmerSpectrum 2 x₂ s :=
  ((spectrumKernel_eq_sum_occurring 2).2.2 x₁ x₂).1

/-! ### The instance in the memory of a real RAM -/

/-- The letters of `Fin 2` numbered by themselves. -/
private def num₂ : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := finCongr (by simp)

-- Words `0, …, 3` hold `ℓ = 2`, `|x| = 3`, `|x'| = 3` and the alphabet size `2` ...
example : spectrumInput num₂ 2 x₁ x₂ 0 = 2 ∧ spectrumInput num₂ 2 x₁ x₂ 1 = 3 ∧
    spectrumInput num₂ 2 x₁ x₂ 2 = 3 ∧ spectrumInput num₂ 2 x₁ x₂ 3 = 2 := by
  norm_num [spectrumInput, x₁, x₂]

-- ... words `4, 5, 6` hold the letters of `010`, words `7, 8, 9` those of `100`, and word `10`
-- holds `0`.
example : (List.range 7).map (fun i => spectrumInput num₂ 2 x₁ x₂ (i + 4)) =
    [0, 1, 0, 1, 0, 0, 0] := by
  simp [spectrumInput, x₁, x₂, num₂, List.range_succ]

end Cslib.Bioinformatics.StringKernels.Tests
