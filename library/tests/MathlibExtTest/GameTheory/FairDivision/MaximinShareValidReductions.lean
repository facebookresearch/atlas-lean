/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.FairDivision.MaximinShareValidReductions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the valid reductions of the maximin share

Ordered instances with values `m - g` for the good `g : Fin m`, the same for every agent:

* three agents and seven goods, agent `0` receiving `{g₃, g₄} = {gₙ, gₙ₊₁}` (the goods `2` and
  `3`), and agent `1`'s maximin share does not drop;
* two agents and five goods, agent `0` receiving `{g₃, g₄, g₅} = {g₂ₙ₋₁, g₂ₙ, g₂ₙ₊₁}`;
* two agents and three goods, agent `0` receiving `{g₁}`;
* the general block with `s = 3` for two agents and seven goods (the goods `3` to `6`);
* the `α`-MMS consequence for `α = 1/2`, from its two hypotheses.
-/

namespace MathlibExtTest.GameTheory.FairDivision.MaximinShareValidReductions

open MathlibExt.GameTheory.FairDivision.Indivisible

-- The values `m - g`, the same for every agent: nonnegative and nonincreasing.
private noncomputable def linearValues (ι : Type) (m : ℕ) : ι → Fin m → ℝ :=
  fun _ g => (m : ℝ) - ((g : ℕ) : ℝ)

private theorem linearValues_nonneg (ι : Type) (m : ℕ) (k : ι) (g : Fin m) :
    0 ≤ linearValues ι m k g := by
  have h : ((g : ℕ) : ℝ) ≤ m := by exact_mod_cast g.isLt.le
  simp only [linearValues]
  linarith

private theorem linearValues_antitone (ι : Type) (m : ℕ) (k : ι) :
    Antitone (linearValues ι m k) := by
  intro a b hab
  have h : ((a : ℕ) : ℝ) ≤ ((b : ℕ) : ℝ) := by exact_mod_cast hab
  simp only [linearValues]
  linarith

-- `{gₙ, gₙ₊₁}` for three agents and seven goods.
private def pairAllocation : Fin 7 → Fin 3 := ![1, 2, 0, 0, 1, 2, 1]

example : maximinShare (linearValues (Fin 3) 7) 1 ≤
    restrictedMaximinShare (linearValues (Fin 3) 7) pairAllocation (Finset.univ.erase 0)
      ⟨1, by decide⟩ :=
  (maximinShare_le_restrictedMaximinShare_and_alphaMMS (linearValues (Fin 3) 7)
    (linearValues_nonneg _ _) (linearValues_antitone _ _) pairAllocation 0
    (Or.inr (Or.inl ⟨by simp, by simp only [Fintype.card_fin]; decide⟩))).1 1 (by decide)

-- `{g₂ₙ₋₁, g₂ₙ, g₂ₙ₊₁}` for two agents and five goods.
private def tripleAllocation : Fin 5 → Fin 2 := ![1, 1, 0, 0, 0]

example : maximinShare (linearValues (Fin 2) 5) 1 ≤
    restrictedMaximinShare (linearValues (Fin 2) 5) tripleAllocation (Finset.univ.erase 0)
      ⟨1, by decide⟩ :=
  (maximinShare_le_restrictedMaximinShare_and_alphaMMS (linearValues (Fin 2) 5)
    (linearValues_nonneg _ _) (linearValues_antitone _ _) tripleAllocation 0
    (Or.inr (Or.inr ⟨by simp, by simp only [Fintype.card_fin]; decide⟩))).1 1 (by decide)

-- `{g₁}` for two agents and three goods.
private def singleAllocation : Fin 3 → Fin 2 := ![0, 1, 1]

example : maximinShare (linearValues (Fin 2) 3) 1 ≤
    restrictedMaximinShare (linearValues (Fin 2) 3) singleAllocation (Finset.univ.erase 0)
      ⟨1, by decide⟩ :=
  (maximinShare_le_restrictedMaximinShare_and_alphaMMS (linearValues (Fin 2) 3)
    (linearValues_nonneg _ _) (linearValues_antitone _ _) singleAllocation 0
    (Or.inl ⟨by norm_num, by decide⟩)).1 1 (by decide)

-- The block of goods `3` to `6` (`s = 3`) for two agents and seven goods.
private def blockAllocation : Fin 7 → Fin 2 := ![1, 1, 1, 0, 0, 0, 0]

example : maximinShare (linearValues (Fin 2) 7) 1 ≤
    restrictedMaximinShare (linearValues (Fin 2) 7) blockAllocation (Finset.univ.erase 0)
      ⟨1, by decide⟩ :=
  maximinShare_le_restrictedMaximinShare_of_mem_Icc_iff (linearValues (Fin 2) 7) blockAllocation
    (by decide) (linearValues_nonneg _ _ 1) (linearValues_antitone _ _ 1) 3 (by simp)
    (by simp only [Fintype.card_fin, Finset.mem_Icc]; decide)

-- The `α`-MMS consequence for `α = 1/2` and the pair `{gₙ, gₙ₊₁}`.
example (h₀ : (1 / 2 : ℝ) * maximinShare (linearValues (Fin 3) 7) 0 ≤
      value (linearValues (Fin 3) 7) pairAllocation 0)
    (h : ∀ j (hj : j ≠ 0), (1 / 2 : ℝ) * restrictedMaximinShare (linearValues (Fin 3) 7)
      pairAllocation (Finset.univ.erase 0) ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩⟩ ≤
        value (linearValues (Fin 3) 7) pairAllocation j) :
    ∀ k, (1 / 2 : ℝ) * maximinShare (linearValues (Fin 3) 7) k ≤
      value (linearValues (Fin 3) 7) pairAllocation k :=
  (maximinShare_le_restrictedMaximinShare_and_alphaMMS (linearValues (Fin 3) 7)
    (linearValues_nonneg _ _) (linearValues_antitone _ _) pairAllocation 0
    (Or.inr (Or.inl ⟨by simp, by simp only [Fintype.card_fin]; decide⟩))).2 (1 / 2)
    (by norm_num) h₀ h

end MathlibExtTest.GameTheory.FairDivision.MaximinShareValidReductions
