/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.RestrictedSignedSumsetCardRestrictedSignedSumsetFourFiveGe

/-!
# Restricted signed fourfold sumsets with exactly one exceptional gap

Let $a_1 < a_2 < a_3 < a_4 < a_5$ be integers with $a_1 > 0$ and $A = \{a_1, \dots, a_5\}$. If
exactly one of the four gaps $a_{i+1} - a_i$ differs from $2a_1$, then the restricted signed
fourfold sumset $4^{\wedge}_{\pm} A$ has at least $26$ elements
(`card_restrictedSignedSumset_four_ge_of_one_exceptional_gap`).
-/

namespace MetaMathlibExt

-- This follows from `card_restrictedSignedSumset_four_five_ge`: a set with exactly 25 sums is
-- `a 0 • {1, 3, 5, 7, 9}`, all of whose gaps equal `2 * a 0`.
/-- **Restricted signed 4-fold sumsets when exactly one gap differs from twice the minimum.**
Let $a_1 < a_2 < a_3 < a_4 < a_5$ be integers with $a_1 > 0$, let $A = \{a_1, \dots, a_5\}$,
and write $4^{\wedge}_{\pm} A$ for the restricted signed 4-fold sumset of $A$. If exactly one
of the four gaps $a_{i+1} - a_i$ with $i \in \{1, 2, 3, 4\}$ differs from $2a_1$, then
$|4^{\wedge}_{\pm} A| \ge 26$.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Lemma 3. -/
public theorem card_restrictedSignedSumset_four_ge_of_one_exceptional_gap
    (a : Fin 5 → ℤ) (ha : StrictMono a) (hpos : 0 < a 0)
    (hgaps : (Finset.univ.filter fun i : Fin 4 =>
      a i.succ - a i.castSucc ≠ 2 * a 0).card = 1) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  -- The set `{a 0, …, a 4}` has five positive elements.
  have hcard : (orderedFinset a).card = 5 := by
    rw [orderedFinset, Finset.card_image_of_injective _ ha.injective, Finset.card_univ,
      Fintype.card_fin]
  have hposA : ∀ x ∈ orderedFinset a, 0 < x := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hpos.trans_le (ha.monotone (Fin.zero_le i))
  obtain ⟨hge, heq⟩ := card_restrictedSignedSumset_four_five_ge _ hcard hposA
  -- Some gap differs from `2 * a 0`.
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, a j.succ - a j.castSucc ≠ 2 * a 0 := by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (hgaps ▸ Nat.one_pos)
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  by_contra hlt
  obtain ⟨m, hm, -, hA⟩ := heq.mp (by omega)
  have hm0 : 0 < m := hposA m hm
  -- Exactly 25 sums would make `a` the increasing enumeration of `m • {1, 3, 5, 7, 9}`.
  set b : Fin 5 → ℤ := fun i => m * (2 * (i : ℤ) + 1) with hb
  have hbmono : StrictMono b := by
    intro i k hik
    have : (i : ℤ) < k := by exact_mod_cast hik
    simp only [hb]
    nlinarith
  have hbA : ∀ i, b i ∈ orderedFinset a := by
    intro i
    rw [hA, scaleFinset, oddProgression]
    exact Finset.mem_image.mpr ⟨2 * (i : ℤ) + 1,
      Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr i.isLt, rfl⟩, rfl⟩
  have haA : ∀ i, a i ∈ orderedFinset a := fun i => Finset.mem_image_of_mem a (Finset.mem_univ i)
  have hab : a = b := by
    rw [Finset.orderEmbOfFin_unique hcard haA ha, Finset.orderEmbOfFin_unique hcard hbA hbmono]
  -- Then every gap equals `2 * m = 2 * a 0`.
  apply hj
  rw [hab]
  simp only [hb, Fin.val_succ, Fin.val_castSucc, Fin.val_zero]
  push_cast
  ring

end MetaMathlibExt
