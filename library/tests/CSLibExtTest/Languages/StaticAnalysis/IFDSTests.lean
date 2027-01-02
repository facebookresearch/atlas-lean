/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.IFDS

/-! # IFDS transfers, endpoints and matching returns -/

namespace Cslib.StaticAnalysis.IFDS.Tests

open Supergraph

private abbrev graph : Supergraph Unit where
  main := ()
  Stmt _ := Empty
  Call _ := Bool
  callee _ _ := ()
  flow _ _ _ := True

private abbrev start : graph.Node := ⟨(), .start⟩
private abbrev target : graph.Node := ⟨(), .returnSite true⟩

private def invoke : Quiver.Path start start :=
  .cons (.cons .nil (Edge.ordinary trivial)) (Edge.enter () false)

private def wrong : Quiver.Path start target :=
  .cons (.cons invoke (Edge.ordinary trivial)) (Edge.leave (G := graph) () true)

-- Both calls enter the same procedure, but the two call indices differ.
example : wrong ∉ ivp start target := by
  intro hw
  obtain ⟨s, hs⟩ := stack_of_mem_ivp hw
  have labels_wrong :
      labels wrong = [.inl ⟨(), false⟩, .inr ⟨(), true⟩] := by
    simp [labels, wrong, invoke, Edge.label]
  rw [labels_wrong] at hs
  obtain ⟨t, ht, hlast⟩ := LTS.MTr.cons_iff.mp hs
  have h := (LTS.MTr.singleton_iff _ _ _ _).mp hlast
  change t = ⟨(), false⟩ :: [] at ht
  change t = ⟨(), true⟩ :: s at h
  rw [ht] at h
  cases h

private def generated {a b : graph.Node} : graph.Edge a b → Set Bool
  | .enter .. => {true}
  | _ => {false}

private def may : IFDS graph Bool := ofGenKill .union generated (fun _ => Set.univ)

private def must : IFDS graph Bool := ofGenKill .intersection generated (fun _ => Set.univ)

example : may.meet.top = (∅ : Set Bool) := rfl
example : must.meet.top = (Set.univ : Set Bool) := rfl

example : may.pathFunction (Quiver.Path.nil : Quiver.Path start start) {false} = {false} := by
  simp

-- The last edge kills the ordinary edge's generated fact.
example : may.pathFunction invoke ∅ = {true} := by
  simp [invoke, may, ofGenKill, generated]

example : true ∈ may.solution start := by
  change true ∈ ⋃ q ∈ ivp start start, may.pathFunction q ∅
  refine Set.mem_iUnion₂.mpr ⟨invoke, ?_, ?_⟩
  · change Valid (labels invoke)
    have he : labels invoke = [.inl ⟨(), false⟩] := by simp [labels, invoke, Edge.label]
    rw [he]
    exact Valid.pending (⟨(), false⟩ : graph.CallIndex) (.matched .nil) .nil
  · simp [invoke, may, ofGenKill, generated]

example : (must.dual rfl).solution target = (must.solution target)ᶜ :=
  must.dual_solution rfl target

private def noFacts : IFDS graph Empty := ofGenKill .union (fun _ => ∅) (fun _ => ∅)

example : noFacts.solution start = ∅ := Set.eq_empty_of_forall_notMem fun x => nomatch x

example : (ofGenKill (G := graph) (D := Empty) .intersection (fun _ => ∅)
    (fun _ => ∅)).solution start = Set.univ := Set.eq_univ_of_forall fun x => nomatch x

-- An input fact can generate a different output fact.
private def cross : IFDS graph Bool :=
  ofRelations (fun _ => {(some false, some true)})

example : true ∈ (cross.transfer (Edge.enter () false)).val {false} :=
  Or.inl ⟨false, rfl, rfl⟩

end Cslib.StaticAnalysis.IFDS.Tests
