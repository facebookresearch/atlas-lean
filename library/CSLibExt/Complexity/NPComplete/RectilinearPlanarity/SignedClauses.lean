/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.ClausePairs
import Mathlib.Data.List.Enum

/-!
# Signed gates for a monotone formula

Choose the auxiliary bits independently at each clause position.
To recover an assignment of exactly the specified length, use the
variable bounds in well-formedness to restrict to that prefix.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Cslib.Logic.LegacyPL

private theorem byIndex {φ : CNF} {a : ℕ → Bool} :
    (∀ g ∈ compileGates φ, Gate.holds g a) ↔
      ∀ j (h : j < φ.length), ∀ g ∈ pairAt φ[j] j, Gate.holds g a := by
  simp only [compileGates, List.forall_mem_flatMap, List.forall_mem_zipIdx']

/-- On a well-formed monotone three-SAT instance, a satisfying
assignment of the prescribed length exists exactly when the compiled
signed gates have a common solution. -/
theorem compileGates_iff {i : MonotoneThreeSat.MonotoneThreeSatInstance}
    (hw : MonotoneThreeSat.WellFormed i) :
    Soluble (compileGates i.2) ↔ MonotoneThreeSat.MonotoneThreeSatFeasible i := by
  constructor
  · intro h
    obtain ⟨a,ha,hg⟩ := h.normalize
    let f := sourceValues a
    refine ⟨List.ofFn (fun j : Fin i.1 => f j), by simp, ?_⟩
    intro c hc
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨l,hl,ht⟩ := pair_sound ha (hw _ hc).1 (byIndex.mp hg j hj)
    have hb := (hw _ hc).2.1 l hl
    exact ⟨l,hl,by simpa [List.getD_eq_getElem?_getD, hb, f] using ht⟩
  · rintro ⟨xs,_,hs⟩
    let f := fun j => xs.getD j false
    have aux (j : ℕ) : ∃ t, ∀ b : ℕ → Bool × Bool × Bool, b j = t →
        ∀ h : j < i.2.length, ∀ g ∈ pairAt i.2[j] j, Gate.holds g (withAux f b) := by
      by_cases hj : j < i.2.length
      · have hm := List.getElem_mem (l := i.2) hj
        obtain ⟨t,ht⟩ := pair_complete j (hw _ hm).1 (hs _ hm)
        exact ⟨t, fun b hb _ => ht b hb⟩
      · exact ⟨(false,false,false), fun _ _ h => (hj h).elim⟩
    choose b hb using aux
    exact ⟨withAux f b, byIndex.mpr fun j hj => hb j b rfl hj⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
