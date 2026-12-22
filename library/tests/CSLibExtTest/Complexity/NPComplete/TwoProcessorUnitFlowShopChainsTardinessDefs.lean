/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardinessDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardiness

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : TwoProcessorUnitFlowShopChainsTardinessInstance) :
    twoProcessorUnitFlowShopChainsTardinessDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorUnitFlowShopChainsTardinessFeasible i := by
  simp [twoProcessorUnitFlowShopChainsTardinessDec, bitDecode_bitEncode]

/-- Arcs that increase the job index form no cycle. -/
private theorem acyclic_of_lt {n : ℕ} (l : List (ℕ × ℕ)) (h : ∀ a ∈ l, a.1 < a.2) (j : Fin n) :
    ¬ Relation.TransGen (fun j k : Fin n => ((j : ℕ), (k : ℕ)) ∈ l) j j := by
  have key : ∀ a b : Fin n,
      Relation.TransGen (fun j k : Fin n => ((j : ℕ), (k : ℕ)) ∈ l) a b → (a : ℕ) < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact fun hj => lt_irrefl _ (key j j hj)

/-- Two jobs due at `d₀` and `d₁`, arcs `arcs`, tardiness bound `K`. -/
private abbrev two (d₀ d₁ : ℕ) (arcs : List (ℕ × ℕ)) (K : ℕ) :
    TwoProcessorUnitFlowShopChainsTardinessInstance :=
  ([d₀, d₁], arcs, K)

private theorem chain_wellFormed (d₀ d₁ K : ℕ) : WellFormed (two d₀ d₁ [(0, 1)] K) :=
  ⟨by simp, by simp, by simp, acyclic_of_lt _ (by simp)⟩

/-- Job `0` runs at `0` and `1`, job `1` at `2` and `3`, completing by its due date `4`. -/
private theorem chain_on_time : TwoProcessorUnitFlowShopChainsTardinessFeasible
    (two 2 4 [(0, 1)] 0) :=
  ⟨fun j => 2 * j.1, fun j => 2 * j.1 + 1, by decide, by decide, by decide,
    by unfold Arc; decide, by unfold dueDate; decide⟩

/-- Job `1` cannot start on `M₁` before `2`, so it completes at `4` or later, one past its due
date `3`. -/
private theorem chain_late : ¬ TwoProcessorUnitFlowShopChainsTardinessFeasible
    (two 2 3 [(0, 1)] 0) := by
  rintro ⟨s₁, s₂, -, -, hord, harc, hK⟩
  have o0 := hord ⟨0, by decide⟩
  have o1 := hord ⟨1, by decide⟩
  have a := harc ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [Arc])
  change ∑ j : Fin 2, (s₂ j + 1 - dueDate (two 2 3 [(0, 1)] 0) j) ≤ 0 at hK
  rw [Fin.sum_univ_two] at hK
  change s₂ ⟨0, by decide⟩ + 1 - 2 + (s₂ ⟨1, by decide⟩ + 1 - 3) ≤ 0 at hK
  omega

/-- Without the arc the jobs overlap and both meet their due dates `2` and `3`. -/
example : TwoProcessorUnitFlowShopChainsTardinessFeasible (two 2 3 [] 0) :=
  ⟨fun j => j.1, fun j => j.1 + 1, by decide, by decide, by decide, by unfold Arc; decide,
    by unfold dueDate; decide⟩

/-- The decision problem accepts the encoding of the on-time chain. -/
example : twoProcessorUnitFlowShopChainsTardinessDec (bitEncode (two 2 4 [(0, 1)] 0)) = true := by
  simp [twoProcessorUnitFlowShopChainsTardinessDec, bitDecode_bitEncode, chain_wellFormed,
    chain_on_time]

/-- It rejects the encoding of the well-formed chain whose second job is due at `3`. -/
example : WellFormed (two 2 3 [(0, 1)] 0) ∧
    twoProcessorUnitFlowShopChainsTardinessDec (bitEncode (two 2 3 [(0, 1)] 0)) = false :=
  ⟨chain_wellFormed 2 3 0, by
    simp [twoProcessorUnitFlowShopChainsTardinessDec, bitDecode_bitEncode, chain_late]⟩

/-- Malformed: the arc `(0, 1)` names a missing job, so it constrains nothing and the one job is
on time. -/
example : TwoProcessorUnitFlowShopChainsTardinessFeasible ([2], [(0, 1)], 0) ∧
    ¬ WellFormed (([2], [(0, 1)], 0) : TwoProcessorUnitFlowShopChainsTardinessInstance) :=
  ⟨⟨fun _ => 0, fun _ => 1, by decide, by decide, by decide, by unfold Arc; decide,
    by unfold dueDate; decide⟩, fun h => absurd (h.1 (0, 1) (by simp)).2 (by decide)⟩

/-- Malformed: two arcs into job `2`. -/
example : ¬ WellFormed (([5, 5, 5], [(0, 2), (1, 2)], 0) :
    TwoProcessorUnitFlowShopChainsTardinessInstance) :=
  fun h => absurd (h.2.2.1 (0, 2) (by simp) (1, 2) (by simp) rfl) (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorUnitFlowShopChainsTardinessDec [true] = false := by
  have h : bitDecode (α := TwoProcessorUnitFlowShopChainsTardinessInstance) [true] = none := rfl
  simp [twoProcessorUnitFlowShopChainsTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardiness
