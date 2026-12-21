/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Admixture.SexBiasedAdmixturePulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Topology

namespace DomainsTest.Biology.SexBiasedAdmixturePulse

open WantedExt.Biology.SexBiasedAdmixturePulseWanted
open MathlibExt.Biology.PopulationGenetics.Classical

-- Weighted X-chromosomal mean on a female-biased instance: `(2 * (3/4) + 1/4) / 3 = 7/12`.
example : XLinked.pbar ((3/4 : ℝ), (1/4 : ℝ)) = 7/12 := by
  have h := (sexBiasedAdmixturePulse (3/4 : ℝ) (1/4 : ℝ)).1
  rw [h]
  norm_num

-- The autosomal pair at generation `0` is the founding pair.
example : (autosomalPair (3/4 : ℝ) (1/4 : ℝ) 0).1 = 3/4 :=
  (sexBiasedAdmixturePulse (3/4 : ℝ) (1/4 : ℝ)).2.1

example : (autosomalPair (3/4 : ℝ) (1/4 : ℝ) 0).2 = 1/4 :=
  (sexBiasedAdmixturePulse (3/4 : ℝ) (1/4 : ℝ)).2.2.1

-- From generation `1` on, both sexes have the mean ancestry `(3/4 + 1/4) / 2 = 1/2`.
example : autosomalAncestry (3/4 : ℝ) (1/4 : ℝ) 2 = 1/2 := by
  have h := ((sexBiasedAdmixturePulse (3/4 : ℝ) (1/4 : ℝ)).2.2.2.1 2 (by norm_num)).1
  rw [h]
  norm_num

example : (autosomalPair (3/4 : ℝ) (1/4 : ℝ) 2).2 = 1/2 := by
  have h := ((sexBiasedAdmixturePulse (3/4 : ℝ) (1/4 : ℝ)).2.2.2.1 2 (by norm_num)).2
  rw [h]
  norm_num

-- The X-chromosomal pair at generation `0` is the founding pair.
example : xFemaleAncestry (3/4 : ℝ) (1/4 : ℝ) 0 = 3/4 :=
  (sexBiasedAdmixturePulse (3/4 : ℝ) (1/4 : ℝ)).2.2.2.2.1

example : xMaleAncestry (3/4 : ℝ) (1/4 : ℝ) 0 = 1/4 :=
  (sexBiasedAdmixturePulse (3/4 : ℝ) (1/4 : ℝ)).2.2.2.2.2.1

-- Female deviation from `H̄_X` at generation `2`: `5/8 - 7/12 = (1/4) * (3/4 - 7/12)`.
example : xFemaleAncestry (3/4 : ℝ) (1/4 : ℝ) 2 = 5/8 := by
  have hAll := sexBiasedAdmixturePulse (3/4 : ℝ) (1/4 : ℝ)
  have h7 : XLinked.pbar ((3/4 : ℝ), (1/4 : ℝ)) = 7/12 := by
    rw [hAll.1]
    norm_num
  have h2 := hAll.2.2.2.2.2.2.1 2
  rw [h7] at h2
  norm_num at h2
  linarith

-- Males at generation `3` equal females at generation `2`.
example : xMaleAncestry (3/4 : ℝ) (1/4 : ℝ) 3 = 5/8 := by
  have hAll := sexBiasedAdmixturePulse (3/4 : ℝ) (1/4 : ℝ)
  have h7 : XLinked.pbar ((3/4 : ℝ), (1/4 : ℝ)) = 7/12 := by
    rw [hAll.1]
    norm_num
  have h2 := hAll.2.2.2.2.2.2.1 2
  rw [h7] at h2
  norm_num at h2
  change xMaleAncestry (3/4 : ℝ) (1/4 : ℝ) (2 + 1) = 5/8
  rw [hAll.2.2.2.2.2.2.2.1 2]
  linarith

-- Both sexes converge to `H̄_X = 7/12`.
example : Tendsto (fun t : ℕ => xFemaleAncestry (3/4 : ℝ) (1/4 : ℝ) t) atTop (𝓝 (7/12)) := by
  have hAll := sexBiasedAdmixturePulse (3/4 : ℝ) (1/4 : ℝ)
  have h7 : XLinked.pbar ((3/4 : ℝ), (1/4 : ℝ)) = 7/12 := by
    rw [hAll.1]
    norm_num
  rw [← h7]
  exact hAll.2.2.2.2.2.2.2.2.1

example : Tendsto (fun t : ℕ => xMaleAncestry (3/4 : ℝ) (1/4 : ℝ) t) atTop (𝓝 (7/12)) := by
  have hAll := sexBiasedAdmixturePulse (3/4 : ℝ) (1/4 : ℝ)
  have h7 : XLinked.pbar ((3/4 : ℝ), (1/4 : ℝ)) = 7/12 := by
    rw [hAll.1]
    norm_num
  rw [← h7]
  exact hAll.2.2.2.2.2.2.2.2.2.1

-- Inversion recovers the founding fractions from the two ancestry levels.
example : (3/4 : ℝ) = 3 * XLinked.pbar ((3/4 : ℝ), (1/4 : ℝ)) -
    2 * autosomalAncestry (3/4 : ℝ) (1/4 : ℝ) 2 :=
  (sexBiasedAdmixturePulse (3/4 : ℝ) (1/4 : ℝ)).2.2.2.2.2.2.2.2.2.2.1 2 (by norm_num)

example : (1/4 : ℝ) = 4 * autosomalAncestry (3/4 : ℝ) (1/4 : ℝ) 2 -
    3 * XLinked.pbar ((3/4 : ℝ), (1/4 : ℝ)) :=
  (sexBiasedAdmixturePulse (3/4 : ℝ) (1/4 : ℝ)).2.2.2.2.2.2.2.2.2.2.2.1 2 (by norm_num)

-- `H̄_X > H_A` holds on this female-biased instance, via the comparison iff.
example : XLinked.pbar ((3/4 : ℝ), (1/4 : ℝ)) >
    autosomalAncestry (3/4 : ℝ) (1/4 : ℝ) 2 := by
  have h := (sexBiasedAdmixturePulse (3/4 : ℝ) (1/4 : ℝ)).2.2.2.2.2.2.2.2.2.2.2.2 2
    (by norm_num)
  exact h.mpr (by norm_num)

-- The comparison iff recovers the direction of the sex bias from the ancestry levels.
example : (3/4 : ℝ) > (1/4 : ℝ) := by
  have hAll := sexBiasedAdmixturePulse (3/4 : ℝ) (1/4 : ℝ)
  have h := hAll.2.2.2.2.2.2.2.2.2.2.2.2 2 (by norm_num)
  have h7 : XLinked.pbar ((3/4 : ℝ), (1/4 : ℝ)) = 7/12 := by
    rw [hAll.1]
    norm_num
  have hA : autosomalAncestry (3/4 : ℝ) (1/4 : ℝ) 2 = 1/2 := by
    have g := (hAll.2.2.2.1 2 (by norm_num)).1
    rw [g]
    norm_num
  rw [h7, hA] at h
  exact h.mp (by norm_num)

end DomainsTest.Biology.SexBiasedAdmixturePulse
