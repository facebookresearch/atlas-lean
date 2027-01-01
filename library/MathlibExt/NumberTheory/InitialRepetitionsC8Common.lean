/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Algebra

/-! # Helpers shared by `InitialRepetitionsC8` and `InitialRepetitionsC8Prime` -/

namespace MetaMathlibExt.InitialRepetitionsC8Common

open Finset PowerSeries

/- Possible additional parts of a partition of `N`, each with multiplicity at most one. -/
@[expose] public def optionalParts (N j : ℕ) := Icc 1 j ∪ (Ioc j N).image (fun i => 2 * i)

public theorem mem_optionalParts (a N j : ℕ) :
    a ∈ optionalParts N j ↔ (0 < a ∧ a ≤ j) ∨ (Even a ∧ 2 * j < a ∧ a ≤ 2 * N) := by
  simp only [optionalParts, mem_union, mem_Icc, mem_image, mem_Ioc, Nat.even_iff]
  constructor
  · rintro (h | ⟨i, h, rfl⟩) <;> omega
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨a / 2, by omega⟩

@[expose] public def hasRoot (m c d : ℕ) := ∃ x : ℤ, x % m = 1 ∧ x ^ 2 = c * (d:ℤ) + 1

public theorem coeff_pentagonal_root (d : ℕ) :
    letI := Classical.propDecidable
    coeff d (pentagonalSeries (ZMod 2)) = if hasRoot 6 24 d then 1 else 0 := by
  classical
  have hs (k : ℤ) : 24 * (pentagonal k : ℤ) + 1 = (1 - 6 * k) ^ 2 := by
    linarith [two_mul_natCast_pentagonal k]
  have equiv : hasRoot 6 24 d ↔ d ∈ Set.range pentagonal := by
    constructor
    · rintro ⟨x, hx, he⟩
      let k := (1 - x) / 6
      have hk : 1 - 6 * k = x := by dsimp [k]; norm_num at hx; omega
      have h := hs k
      rw [hk, he] at h
      exact ⟨k, by omega⟩
    · rintro ⟨k, rfl⟩
      exact ⟨1 - 6 * k, by norm_num, (hs _).symm⟩
  split
  · rename_i h
    obtain ⟨k, rfl⟩ := equiv.mp h
    rw [coeff_pentagonalSeries_pentagonal]
    rcases Int.even_or_odd k with he | ho
    · simp [Int.negOnePow_even k he]
    · simp [Int.negOnePow_odd k ho, CharTwo.neg_eq]
  · exact coeff_pentagonalSeries_eq_zero _ (fun h => ‹¬ hasRoot 6 24 d› (equiv.mpr h))

public theorem odd_mod_four {x : ℤ} (h : x % 2 = 1) : x % 4 = 1 ∨ x % 4 = 3 := by
  have he := Int.emod_emod_of_dvd x (by decide : (2 : ℤ) ∣ 4)
  omega

end MetaMathlibExt.InitialRepetitionsC8Common
