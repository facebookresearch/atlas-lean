/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Random.LocalitySensitiveHashing.BandingParameters
import Mathlib.Tactic.NormNum

/-!
# Tests for `CSLibExt.Algorithms.Lean.Random.LocalitySensitiveHashing.BandingParameters`

* MinHash on the nonempty subsets of a finite linearly ordered universe, under a uniformly
  random permutation, with Jaccard thresholds `1/4` and `1/2`, meets the hypotheses of the third
  clause, so banding has parameters for every `δ, δ' > 0`.
* Two bands of one row at `p = 1/2`: `s(p) = 3/4 ≤ L p ^ k = 1`.
* The Jaccard triangle inequality for three subsets of `Fin 4`.
-/

namespace CSLibExtTest.Algorithms.Lean.LocalitySensitiveHashingBandingParameters

open MeasureTheory ProbabilityTheory
open Cslib.Algorithms.Lean.LocalitySensitiveHashing
open Cslib.Bioinformatics.Sketching.MinHash (minHash)

example {U : Type*} [Finite U] [LinearOrder U] (δ δ' : ℝ) (hδ : 0 < δ) (hδ' : 0 < δ') :
    letI : MeasurableSpace (Equiv.Perm U) := ⊤
    ∃ k L : ℕ, L = ⌈Real.log (1 / δ) / (1 - 1 / 4 : ℝ) ^ k⌉₊ ∧
      (∀ A B : {A : Finset U // A.Nonempty},
        1 - ((A.val ∩ B.val).card : ℝ) / (A.val ∪ B.val).card ≤ 1 / 4 →
        1 - δ ≤ (Measure.pi (fun _ : Fin L × Fin k => uniformOn (Set.univ : Set (Equiv.Perm U)))
          (bandCandidate (fun π (S : {A : Finset U // A.Nonempty}) => minHash π S.val) L k A
            B)).toReal) ∧
      (∀ A B : {A : Finset U // A.Nonempty},
        1 / 2 ≤ 1 - ((A.val ∩ B.val).card : ℝ) / (A.val ∪ B.val).card →
        (Measure.pi (fun _ : Fin L × Fin k => uniformOn (Set.univ : Set (Equiv.Perm U)))
          (bandCandidate (fun π (S : {A : Finset U // A.Nonempty}) => minHash π S.val) L k A
            B)).toReal ≤ δ') := by
  let _ : MeasurableSpace (Equiv.Perm U) := ⊤
  exact (banded_lsh_parameters_and_triangle_inequality (Ω := Equiv.Perm U)
    (X := {A : Finset U // A.Nonempty}) (Y := WithTop U) (U := U)).2.2.1 _ _ _ _ _ _ _
    (isLocalitySensitive_minHash (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) δ δ' hδ hδ'

example : bandingProb 2 1 (1 / 2) = 3 / 4 ∧ bandingProb 2 1 (1 / 2) ≤ (2 : ℕ) * (1 / 2) ^ 1 :=
  ⟨by norm_num [bandingProb], (banded_lsh_parameters_and_triangle_inequality (Ω := Unit)
    (X := Unit) (Y := Unit) (U := Unit)).2.1 2 1 (1 / 2) (by norm_num) (by norm_num)⟩

example :
    1 - (((({0, 1} : Finset (Fin 4)) ∩ {2, 3}).card : ℝ) /
        (({0, 1} : Finset (Fin 4)) ∪ {2, 3}).card) ≤
      (1 - (((({0, 1} : Finset (Fin 4)) ∩ {1, 2}).card : ℝ) /
        (({0, 1} : Finset (Fin 4)) ∪ {1, 2}).card)) +
      (1 - (((({1, 2} : Finset (Fin 4)) ∩ {2, 3}).card : ℝ) /
        (({1, 2} : Finset (Fin 4)) ∪ {2, 3}).card)) :=
  (banded_lsh_parameters_and_triangle_inequality (Ω := Unit) (X := Unit) (Y := Unit)
    (U := Fin 4)).2.2.2.2 {0, 1} {1, 2} {2, 3} ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩

end CSLibExtTest.Algorithms.Lean.LocalitySensitiveHashingBandingParameters
