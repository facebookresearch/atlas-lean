/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetOddProgressionInverse
import Mathlib.Tactic.NormNum

open MetaMathlibExt

-- The inverse theorem applied through condition (a) to `{1, 3, 5, 7, 9}` with `h = 4`.
example : orderedFinset (fun i : Fin 5 => 2 * ((i : ℕ) : ℤ) + 1) =
    scaleFinset 1 (oddProgression 5) := by
  have hmono : StrictMono (fun i : Fin 5 => 2 * ((i : ℕ) : ℤ) + 1) := by
    intro i j hij
    have : (i : ℕ) < j := hij
    change 2 * ((i : ℕ) : ℤ) + 1 < 2 * ((j : ℕ) : ℤ) + 1
    omega
  have hpos : ∀ i : Fin 5, 0 < 2 * ((i : ℕ) : ℤ) + 1 := fun i => by omega
  have hset : orderedFinset (fun i : Fin 5 => 2 * ((i : ℕ) : ℤ) + 1) = {1, 3, 5, 7, 9} := by
    decide +kernel
  have hcard : ((restrictedSignedSumset 4
      (orderedFinset fun i : Fin 5 => 2 * ((i : ℕ) : ℤ) + 1)).card : ℤ) =
        2 * ((4 : ℕ) : ℤ) * ((5 : ℕ) : ℤ) - ((4 : ℕ) : ℤ) ^ 2 + 1 := by
    rw [hset, show (restrictedSignedSumset 4 {1, 3, 5, 7, 9}).card = 25 by decide +kernel]
    norm_num
  have hap : IsIndexedAP (fun i : Fin 5 => 2 * ((i : ℕ) : ℤ) + 1) 2 := by
    refine ⟨by norm_num, fun i j hij => ?_⟩
    change 2 * ((j : ℕ) : ℤ) + 1 = 2 * ((i : ℕ) : ℤ) + 1 + 2
    omega
  have h := eq_scaled_oddProgression_of_extremal 4 5 (by norm_num) (by norm_num) _ hmono hpos
    hcard (Or.inl ⟨2, hap⟩)
  simpa using h

-- The shortest allowed length, using just the tail progression and the prefix count (e).
example : orderedFinset (fun i : Fin 5 => 3 * ((i : ℕ) : ℤ)) =
    scaleFinset 3 (zeroInterval 5) := by
  let a : Fin 5 → ℤ := fun i => 3 * ((i : ℕ) : ℤ)
  have ha : StrictMono a := by
    intro i j hij
    have : (i : ℕ) < j := hij
    unfold a; omega
  have hcard : (restrictedSignedSumset 4 (orderedFinset a)).card = 21 := by decide +kernel
  have htail : (tailFinset a : Set ℤ).IsAPOfLengthWith (↑(5 : ℕ) - 1) 3 3 := by
    have hlen := ENat.natCast_sub 5 1
    norm_num at hlen
    rw [show tailFinset a = {3, 6, 9, 12} by decide +kernel]
    norm_num [Set.IsAPOfLengthWith, ENat.card_eq_coe_fintype_card, ← hlen]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by norm_num, by norm_num⟩
      · exact ⟨1, by norm_num, by norm_num⟩
      · exact ⟨2, by norm_num, by norm_num⟩
      · exact ⟨3, by norm_num, by norm_num⟩
    · rintro ⟨n, hn, rfl⟩
      have : n < 4 := by exact_mod_cast hn
      omega
  refine eq_scaled_zeroInterval_of_extremal 4 5 (by decide) (by decide) a ha
    (fun i => by unfold a; omega) rfl (by rw [hcard]; norm_num) ?_
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, 3, 3, by norm_num, htail⟩)))
  rw [show initialSegment a 5 = orderedFinset a by decide +kernel, hcard]
  norm_num

-- At the first length allowing (c), the prefix has 21 sums and the full set has 37.
example : orderedFinset (fun i : Fin 7 => ((i : ℕ) : ℤ)) = scaleFinset 1 (zeroInterval 7) := by
  let a : Fin 7 → ℤ := fun i => i.val
  have ha : StrictMono a := fun _ _ hij => Int.ofNat_lt.mpr hij
  refine eq_scaled_zeroInterval_of_extremal 4 7 (by decide) (by decide) a ha
    (fun i => Int.natCast_nonneg _) rfl ?_ (Or.inr (Or.inr (Or.inl ⟨?_, by decide, by decide⟩)))
  · decide +kernel
  · decide +kernel
