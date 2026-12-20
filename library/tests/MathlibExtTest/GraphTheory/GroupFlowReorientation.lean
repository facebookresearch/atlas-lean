/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.GroupFlowReorientation
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

open SimpleGraph EdgeIndexedMultigraph EdgeOrientation

namespace GroupFlowReorientationTest

-- Two labelled parallel edges, initially directed from false to true.
private def G : EdgeIndexedMultigraph Bool Bool where
  ends _ := s(false, true)
  loopless _ v := by cases v <;> decide

private def sameDirection : EdgeOrientation G where
  tail _ := false
  head _ := true
  ends_eq _ := rfl

private abbrev opposite := sameDirection.reverseOn {true}
private def labels (e : Bool) : ℤ := if e then -4 else 4

private theorem nonzero_flow : sameDirection.IsNowhereZeroFlow labels := by
  constructor
  · intro v
    cases v <;> norm_num [sameDirection, labels, Finset.sum_filter, Fintype.sum_bool]
  · intro e; cases e <;> decide

-- Flipping just the second edge preserves the first coordinate; the two new labels are both 4.
example : ∃ f : Bool → ℤ, opposite.IsNowhereZeroFlow f ∧ f false = 4 ∧ f true = 4 := by
  let Φ := sameDirection.nowhereZeroFlowEquiv opposite ℤ
  have hΦ := (sameDirection.reverseOn_flow_apply {true} ℤ).2
  let g : {f : Bool → ℤ // sameDirection.IsNowhereZeroFlow f} := ⟨labels, nonzero_flow⟩
  refine ⟨(Φ g).val, (Φ g).prop, ?_, ?_⟩
  · simpa [g, labels] using hΦ g false
  · simpa [g, labels] using hΦ g true

-- Keeping the old integer labels instead would violate conservation.
example : ¬opposite.IsGroupFlow labels := by
  intro h
  have hv := h false
  norm_num [opposite, reverseOn, sameDirection, labels, Finset.sum_filter, Fintype.sum_bool] at hv

-- The binary triple has eight elements. Here changing signs leaves every label unchanged.
private abbrev BinaryTriple := Fin 3 → ZMod 2

example : Fintype.card BinaryTriple = 8 := by simp [BinaryTriple]

example (f : Bool → BinaryTriple) (hf : sameDirection.IsNowhereZeroFlow f) :
    opposite.IsNowhereZeroFlow f := by
  let Φ := sameDirection.nowhereZeroFlowEquiv opposite BinaryTriple
  have hΦ := (sameDirection.reverseOn_flow_apply {true} BinaryTriple).2
  let g : {x : Bool → BinaryTriple // sameDirection.IsNowhereZeroFlow x} := ⟨f, hf⟩
  have h : (Φ g).val = f := by
    funext e i
    change (sameDirection.nowhereZeroFlowEquiv opposite BinaryTriple g).val e i = _
    rw [hΦ]
    split
    · exact ZMod.neg_eq_self_mod_two _
    · rfl
  exact h ▸ (Φ g).prop

-- The unrestricted bijection also applies to a flow which vanishes on both edges.
example : ∃ f : Bool → ℤ, opposite.IsGroupFlow f ∧ ∀ e, f e = 0 := by
  let g : {x : Bool → ℤ // sameDirection.IsGroupFlow x} := ⟨0, fun v ↦ by simp⟩
  let h := sameDirection.groupFlowEquiv opposite ℤ g
  refine ⟨h.val, h.prop, fun e ↦ ?_⟩
  simpa [g] using (sameDirection.reverseOn_flow_apply {true} ℤ).1 g e

end GroupFlowReorientationTest
