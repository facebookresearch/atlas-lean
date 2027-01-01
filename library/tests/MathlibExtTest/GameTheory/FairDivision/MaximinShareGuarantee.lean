/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.FairDivision.GroupwiseMaximinShare
import MathlibExt.GameTheory.FairDivision.MaximinShareGuarantee
import MathlibExt.GameTheory.FairDivision.MaximinShareProportional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for maximin-share guarantees

* With nonnegative values, every allocation gives the guarantee at the factor `0`, where the first
  predicate of `alphaMMSPredicates` is false, and the two conditions agree for `0 < α ≤ 1`.
* An α-GMMS allocation gives an α-maximin-share guarantee.
* With nonnegative values, if every maximin share is `0`, every factor is allowed. This happens
  without goods, and with one good for two agents.
* With two agents and two goods of value `1`, one good each gives the guarantee for `α ≤ 1` only,
  and both goods to one agent for `α ≤ 0` only.
-/

open MathlibExt.GameTheory.FairDivision.Indivisible

namespace MathlibExtTest.GameTheory.FairDivision.MaximinShareGuarantee

section general

variable {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ] [DecidableEq ι] [Nonempty ι]
    (v : ι → γ → ℝ) (X : γ → ι)

/-- At the factor `0` every allocation of goods with nonnegative values gives the guarantee. The
first predicate of `alphaMMSPredicates` is false there. -/
example (hv : ∀ i g, 0 ≤ v i g) :
    IsAlphaMMS v X 0 ∧ ¬ (alphaMMSPredicates v).1.1 0 X := by
  refine ⟨fun i => ?_, fun h => lt_irrefl 0 ((alphaMMSPredicates_iff_isAlphaMMS v X 0).1 h).2.1.1⟩
  rw [zero_mul]
  exact Finset.sum_nonneg fun g _ => hv i g

/-- For nonnegative values and `0 < α ≤ 1` the two conditions agree. -/
example (hv : ∀ i g, 0 ≤ v i g) {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    (alphaMMSPredicates v).1.1 α X ↔ IsAlphaMMS v X α :=
  (alphaMMSPredicates_iff_isAlphaMMS v X α).trans ⟨fun h => h.2.2, fun h => ⟨hv, ⟨h0, h1⟩, h⟩⟩

/-- An α-GMMS allocation gives an α-maximin-share guarantee, by the group of all agents. -/
example {α : ℝ} (h : IsAlphaGMMS v X α) : IsAlphaMMS v X α :=
  (restrictedMaximinShare_univ_and_alphaMMS_iff v X α).2.1 fun i => h _ i

/-- Without goods every maximin share is `0`, so the guarantee holds for every factor. -/
example [IsEmpty γ] (α : ℝ) : IsAlphaMMS v X α := by
  intro i
  have hb : ∀ B : Finset γ, bundleValue v i B = 0 := fun B => by
    rw [Finset.eq_empty_of_isEmpty B, bundleValue_empty]
  obtain ⟨A, hA⟩ := exists_forall_maximinShare_le v i
  obtain ⟨j, hj⟩ := exists_le_maximinShare v i X
  rw [le_antisymm ((hA i).trans_eq (hb _)) ((hb _).ge.trans hj), mul_zero]
  exact (hb _).ge

end general

/-- With one good worth `1` to each agent, some agent of two gets nothing, so both maximin shares
are `0`. The guarantee holds for every factor, whoever receives the good. -/
example (X : Fin 1 → Fin 2) (α : ℝ) : IsAlphaMMS (fun _ _ => 1) X α := by
  intro i
  have h : ∀ A : Fin 1 → Fin 2, ∃ j, bundle A j = ∅ := by decide
  obtain ⟨A, hA⟩ := exists_forall_maximinShare_le (fun (_ : Fin 2) (_ : Fin 1) => (1 : ℝ)) i
  obtain ⟨j, hj⟩ := h A
  have h0 := hA j
  rw [hj, bundleValue_empty] at h0
  rw [le_antisymm h0 (maximinShare_nonneg_of_nonneg (fun _ _ => zero_le_one) i), mul_zero]
  simp [value, bundleValue]

/-- Two agents and two goods, each worth `1` to each agent. -/
def ones : Fin 2 → Fin 2 → ℝ := fun _ _ => 1

theorem bundleValue_ones (i : Fin 2) (B : Finset (Fin 2)) : bundleValue ones i B = B.card := by
  simp [bundleValue, ones]

/-- Both maximin shares are `1`: the best split is one good each. -/
theorem maximinShare_ones (i : Fin 2) : maximinShare ones i = 1 := by
  apply le_antisymm
  · have h : ∀ A : Fin 2 → Fin 2, ∃ j, (bundle A j).card ≤ 1 := by decide
    obtain ⟨A, hA⟩ := exists_forall_maximinShare_le ones i
    obtain ⟨j, hj⟩ := h A
    refine (hA j).trans ?_
    rw [bundleValue_ones]
    exact_mod_cast hj
  · obtain ⟨j, hj⟩ := exists_le_maximinShare ones i id
    rw [bundleValue_ones] at hj
    have h : ∀ j : Fin 2, (bundle id j).card = 1 := by decide
    rwa [h j, Nat.cast_one] at hj

/-- One good each gives the guarantee for the factors `α ≤ 1` only. -/
example (α : ℝ) : IsAlphaMMS ones id α ↔ α ≤ 1 := by
  have h : ∀ i, value ones id i = 1 := fun i => by
    rw [value, bundleValue_ones]
    have : ∀ i : Fin 2, (bundle id i).card = 1 := by decide
    rw [this i, Nat.cast_one]
  simp [IsAlphaMMS, maximinShare_ones, h]

/-- Both goods to agent `1` leave agent `0` with nothing, and the guarantee holds for the factors
`α ≤ 0` only. -/
example (α : ℝ) : IsAlphaMMS ones (fun _ => 1) α ↔ α ≤ 0 := by
  have h0 : value ones (fun _ => 1) 0 = 0 := by
    rw [value, bundleValue_ones]
    exact_mod_cast (by decide : (bundle (fun _ : Fin 2 => (1 : Fin 2)) 0).card = 0)
  have h1 : value ones (fun _ => 1) 1 = 2 := by
    rw [value, bundleValue_ones]
    exact_mod_cast (by decide : (bundle (fun _ : Fin 2 => (1 : Fin 2)) 1).card = 2)
  simp only [IsAlphaMMS, maximinShare_ones, mul_one, Fin.forall_fin_two, h0, h1]
  exact ⟨fun h => h.1, fun h => ⟨h, by linarith⟩⟩

end MathlibExtTest.GameTheory.FairDivision.MaximinShareGuarantee
