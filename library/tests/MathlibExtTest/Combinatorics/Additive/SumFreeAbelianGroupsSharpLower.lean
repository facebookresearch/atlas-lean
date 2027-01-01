/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SumFreeAbelianGroupsSharpLower

/-! # Specializations of the sharp lower bound -/

namespace MathlibExtTest

open MetaMathlibExt

private abbrev Elementary (K : Type) :=
  ((i : Fin 0) → ZMod (2 ^ (2 : ℕ))) × (Fin 1 → ZMod 2) × K

-- With only one elementary factor, the leading coefficient vanishes and the exponent is shifted
-- by `-1/2` (reflecting `2^(1 - 2) = 1/2`).
example : ∃ C : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ (K : Type) [AddCommGroup K] [Fintype K],
    Odd (Fintype.card K) → N ≤ Fintype.card (Elementary K) →
    (C : ℝ) ≤ (Fintype.card (Elementary K) : ℝ) / 2 →
    (1 - η) * 2 ^ ((Fintype.card (Elementary K) : ℝ) / 4 - 1 / 2) ≤
      (maxDistinctSumFreeCount (Elementary K) : ℝ) := by
  obtain ⟨C, h⟩ := le_maxDistinctSumFreeCount_sharp
  refine ⟨C, fun η hη => ?_⟩
  obtain ⟨N, hN⟩ := h η hη
  refine ⟨N, fun K _ _ hK hn hc => ?_⟩
  have bound := hN 0 1 (fun _ => 2) K (by decide) (fun _ => le_rfl) hK hn (by simpa using hc)
  norm_num only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.cast_zero, Nat.cast_one,
    zero_add, pow_zero, pow_one, Real.rpow_neg_one] at bound
  convert bound using 1
  norm_num [Elementary, Real.rpow_neg_one]

private abbrev CyclicPower (a : ℕ) (K : Type) :=
  ((i : Fin 1) → ZMod (2 ^ a)) × (Fin 0 → ZMod 2) × K

-- A cyclic two-primary part of order at least four contributes to the unshifted main term.
example : ∃ C : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ (a : ℕ) (K : Type) [AddCommGroup K] [Fintype K],
    2 ≤ a → Odd (Fintype.card K) → N ≤ Fintype.card (CyclicPower a K) →
    (C : ℝ) ≤ (Fintype.card (CyclicPower a K) : ℝ) / 2 →
    2 * 2 ^ ((Fintype.card (CyclicPower a K) : ℝ) / 4) -
        η * 2 ^ ((Fintype.card (CyclicPower a K) : ℝ) / 4 - 1 / 2) ≤
      (maxDistinctSumFreeCount (CyclicPower a K) : ℝ) := by
  obtain ⟨C, h⟩ := le_maxDistinctSumFreeCount_sharp
  refine ⟨C, fun η hη => ?_⟩
  obtain ⟨N, hN⟩ := h η hη
  refine ⟨N, fun a K _ _ ha hK hn hc => ?_⟩
  have bound := hN 1 0 (fun _ => a) K (by decide) (fun _ => ha) hK hn (by simpa using hc)
  convert bound using 1
  norm_num [CyclicPower, Real.rpow_neg_one, sub_eq_add_neg]

private abbrev RankTwo (a : ℕ) (K : Type) :=
  ((i : Fin 1) → ZMod (2 ^ a)) × (Fin 1 → ZMod 2) × K

-- With rank two (`r₁ = 1, r₂ = 1`), both the unshifted term and the `n/4 - 1` secondary term
-- appear with positive leading coefficients.
example : ∃ C : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ (a : ℕ) (K : Type) [AddCommGroup K] [Fintype K],
    2 ≤ a → Odd (Fintype.card K) → N ≤ Fintype.card (RankTwo a K) →
    (C : ℝ) ≤ (Fintype.card (RankTwo a K) : ℝ) / 4 →
    6 * 2 ^ ((Fintype.card (RankTwo a K) : ℝ) / 4) +
        (2 - η) * 2 ^ ((Fintype.card (RankTwo a K) : ℝ) / 4 - 1) ≤
      (maxDistinctSumFreeCount (RankTwo a K) : ℝ) := by
  obtain ⟨C, h⟩ := le_maxDistinctSumFreeCount_sharp
  refine ⟨C, fun η hη => ?_⟩
  obtain ⟨N, hN⟩ := h η hη
  refine ⟨N, fun a K _ _ ha hK hn hc => ?_⟩
  have bound := hN 1 1 (fun _ => a) K (by decide) (fun _ => ha) hK hn
    (by norm_num [RankTwo] at hc ⊢; exact hc)
  convert bound using 1
  norm_num [RankTwo, Real.rpow_zero]

end MathlibExtTest
