/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.Supergraph

/-!
# Tests for paths in a supergraph

Main (`false`) calls a procedure (`true`) that can either exit directly or call itself.
Both calls have the same local identifier and the same callee. Only the caller distinguishes
the two indices. Recursion can visit one call node repeatedly without changing its index.
-/

namespace Cslib.StaticAnalysis.Supergraph.Tests

open Quiver

private abbrev program : Supergraph Bool where
  main := false
  Stmt _ := Empty
  Call _ := Unit
  callee _ _ := true
  flow p a b := match a, b with
    | .start, .call () | .returnSite (), .exit => True
    | .start, .exit => p = true
    | _, _ => False

private abbrev entry (p : Bool) : program.Node := ⟨p, .start⟩
private abbrev finish (p : Bool) : program.Node := ⟨p, .exit⟩
private def outer : program.CallIndex := ⟨false, ()⟩
private def inner : program.CallIndex := ⟨true, ()⟩

private def atCall (p : Bool) : Path (entry p) (⟨p, .call ()⟩ : program.Node) :=
  .cons .nil (Edge.ordinary trivial)

private def invoke (p : Bool) : Path (entry p) (entry true) :=
  (atCall p).cons (Edge.enter (G := program) p ())

private def direct : Path (entry true) (finish true) :=
  .cons .nil (Edge.ordinary rfl)

private def back (p : Bool) : Path (finish true) (finish p) :=
  .cons (.cons .nil (Edge.leave p ())) (Edge.ordinary trivial)

-- Empty paths and unlabelled bypasses both give the empty word.
example : Path.nil ∈ ivp (entry false) (entry false) := by
  apply Valid.matched
  simp only [labels, Path.weight_nil, FreeMonoid.toList_one]
  exact .nil

example : IsSameLevelValid ((atCall false).cons (Edge.bypass (G := program) false ())) := by
  refine ⟨rfl, ?_⟩
  simp [labels, atCall, Edge.label]
  exact .nil

private theorem labels_invoke (p : Bool) : labels (invoke p) = [.inl ⟨p, ()⟩] := by
  simp [labels, invoke, atCall, Edge.label]

-- A recursive call is valid but not same-level valid, despite equal endpoints.
example : invoke true ∈ ivp (entry true) (entry true) := by
  change Valid (labels (invoke true))
  rw [labels_invoke]
  exact Valid.pending inner (.matched .nil) .nil

example : ¬ IsSameLevelValid (invoke true) := by
  rintro ⟨_, h⟩
  rw [labels_invoke] at h
  have not_one {w : List (program.CallIndex ⊕ program.CallIndex)} (hw : Matched w) :
      w.length ≠ 1 := by cases hw <;> simp
  exact not_one h rfl

private theorem labels_comp {a b c : program.Node} (q : Path a b) (r : Path b c) :
    labels (q.comp r) = labels q ++ labels r := by
  simp only [labels, Path.weight_comp, FreeMonoid.toList_mul]

-- Repeated visits to a call use the same index, not fresh indices per activation.
example : labels ((invoke true).comp (invoke true)) = [.inl inner, .inl inner] := by
  rw [labels_comp, labels_invoke]
  rfl

private theorem labels_return (p : Bool) : labels (direct.comp (back p)) = [.inr ⟨p, ()⟩] := by
  simp [labels, direct, back, Edge.label]

private def pending : Path (entry false) (finish true) :=
  (invoke false).comp ((invoke true).comp (direct.comp (back true)))

private theorem labels_pending : labels pending = [.inl outer, .inl inner, .inr inner] := by
  rw [pending, labels_comp, labels_comp, labels_invoke, labels_invoke, labels_return]
  rfl

example : pending ∈ ivp (entry false) (finish true) := by
  change Valid (labels pending)
  rw [labels_pending]
  exact Valid.pending outer (.matched .nil) (.pair inner .nil .nil)

example : (callStack program.CallIndex).MTr [] (labels pending) [outer] := by
  rw [labels_pending]
  exact .stepL (s2 := [outer]) rfl (.stepL (s2 := [inner, outer]) rfl (.single _ rfl))

example : IsSameLevelValid (pending.comp (back false)) := by
  refine ⟨rfl, ?_⟩
  rw [labels_comp, labels_pending]
  have ret : labels (back false) = [.inr outer] := by simp [labels, back, Edge.label, outer]
  rw [ret]
  exact .pair outer (.pair inner .nil .nil) .nil

-- The grammars also allow consecutive matched groups and several pending calls.
example : Valid [.inl outer, .inr outer, .inl inner, .inr inner, .inl outer, .inl inner] :=
  .pending inner (.pending outer (.matched (.pair outer .nil (.pair inner .nil .nil))) .nil) .nil

-- Returning to main while the recursive activation is still pending follows real edges,
-- but the closing index is not the top of the stack.
private def wrong : Path (entry false) (finish false) :=
  (invoke false).comp ((invoke true).comp (direct.comp (back false)))

example : wrong ∉ ivp (entry false) (finish false) := by
  intro h
  obtain ⟨s, hs⟩ := stack_of_mem_ivp h
  rw [wrong, labels_comp, labels_comp, labels_invoke, labels_invoke, labels_return] at hs
  change (callStack program.CallIndex).MTr [] [.inl outer, .inl inner, .inr outer] s at hs
  obtain ⟨t, _, hrest⟩ := LTS.MTr.cons_iff.mp hs
  obtain ⟨r, hr, hlast⟩ := LTS.MTr.cons_iff.mp hrest
  change r = inner :: t at hr
  have bad := (LTS.MTr.singleton_iff _ _ _ _).mp hlast
  change r = outer :: s at bad
  rw [hr] at bad
  cases bad

end Cslib.StaticAnalysis.Supergraph.Tests
