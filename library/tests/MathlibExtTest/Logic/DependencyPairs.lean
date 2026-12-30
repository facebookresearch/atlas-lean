/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Logic.DependencyPairs

/-!
# Tests for dependency pairs
-/

@[expose] public section

namespace MathlibExtTest.Logic.DependencyPairs

open FirstOrder.Language
open FirstOrder.Language.TermRewritingWanted

variable {L : FirstOrder.Language} {V : Type*}
variable (R : {S : Set (L.Term V × L.Term V) // (termRewritingSemantics L V).isSystem S})

/-- For `f(x) → g(f(x))`, a defined `g` gives a call at the root. The `f` below `g` is
still in the original signature, despite being a defined symbol. -/
example (f g : L.Functions 1) (x : V) (hg : IsDefinedSymbol R.val g)
    (h : (.func f (fun _ => .var x), .func g (fun _ => .func f (fun _ => .var x))) ∈ R.val) :
    let hf : IsDefinedSymbol R.val f := ⟨_, _, h⟩
    (Term.func (Sum.inr ⟨f, hf⟩) (fun _ => .var x),
      Term.func (Sum.inr ⟨g, hg⟩) (fun _ => .func (Sum.inl f) (fun _ => .var x))) ∈
        dependencyPairs R := by
  exact Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨h, _, ⟨Or.inl rfl, hg⟩, rfl⟩⟩

/-- The same rule contributes a nested call to `f` regardless of whether `g` is defined. -/
example (f g : L.Functions 1) (x : V)
    (h : (.func f (fun _ => .var x), .func g (fun _ => .func f (fun _ => .var x))) ∈ R.val) :
    let hf : IsDefinedSymbol R.val f := ⟨_, _, h⟩
    let t : (L.sum (tupleSymbols R.val)).Term V := .func (Sum.inr ⟨f, hf⟩) (fun _ => .var x)
    (t, t) ∈ dependencyPairs R := by
  exact Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr
    ⟨h, .func f (fun _ => .var x), ⟨Or.inr ⟨0, Or.inl rfl⟩, ⟨_, _, h⟩⟩, rfl⟩⟩

/-- A system returning only a fixed nullary constructor has no dependency pairs. -/
example (c : L.Functions 0) (hc : ¬ IsDefinedSymbol R.val c)
    (hr : ∀ rule ∈ R.val, rule.2 = .func c Fin.elim0) : dependencyPairs R = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨rule, h⟩ := Set.mem_iUnion.mp hp
  obtain ⟨h, t, ⟨ht, hd⟩, _⟩ := Set.mem_iUnion.mp h
  rw [hr rule h] at ht
  rcases ht with rfl | ⟨i, _⟩
  · exact hc hd
  · exact Fin.elim0 i

end MathlibExtTest.Logic.DependencyPairs
