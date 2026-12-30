/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.CombinatorialSubstitutionLoops

/-! Examples and checks for `CSLibExt.TheoryOfComputation.CombinatorialSubstitutionLoops`. -/

namespace CSLibExtTest.TheoryOfComputation.CombinatorialSubstitutionLoops

open Cslib.CombinatorialSubstitutionWanted

/-- For the semantics of every substitution, a cell of a pattern is a loop of that pattern, its
cell sequence without the last cell is empty, and its image vector is `0`. -/
example {d : ℕ} {A : Type} (σ : Substitution d A) {P : Pattern d A} {c : Cell d A}
    (hc : c ∈ P.cells) :
    σ.semantics.IsLoopOf P [c] ∧ [c].dropLast = [] ∧ σ.semantics.imageVector [c] = some 0 := by
  obtain ⟨hloop, himage⟩ := σ.semantics.isSimpleLoopOf_singleton hc
  exact ⟨((σ.semantics.isSimpleLoopOf_iff P [c]).mp hloop).1, rfl, himage⟩

/-- For the semantics of every substitution, two cells of a pattern that form a translate of a
starting pattern give the simple loop `(c, c', c)` with image vector `0`, and its first and last
cells agree. -/
example {d : ℕ} {A : Type} (σ : Substitution d A) {P : Pattern d A} {c c' : Cell d A}
    (hc : c ∈ P.cells) (hc' : c' ∈ P.cells) {Q : Pattern d A}
    (hQ : Q ∈ σ.semantics.startingPatterns) {v : Vector d}
    (hcc' : ({c, c'} : Set (Cell d A)) = (σ.semantics.translate v Q).cells) :
    σ.semantics.IsSimpleLoopOf P [c, c', c] ∧ σ.semantics.imageVector [c, c', c] = some 0 ∧
      [c, c', c].head? = [c, c', c].getLast? := by
  obtain ⟨hloop, himage⟩ := σ.semantics.isSimpleLoopOf_pair hc hc' hQ hcc'
  exact ⟨hloop, himage,
    ((σ.semantics.isLoopOf_iff P _).mp ((σ.semantics.isSimpleLoopOf_iff P _).mp hloop).1).2.1⟩

end CSLibExtTest.TheoryOfComputation.CombinatorialSubstitutionLoops
