/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.ModelTheory.Semantics
import MathlibExt.ModelTheory.OneDimensionalFragment

/-!
# Tests for the general and uniform one-dimensional fragments

Exercises sentences (`L.Sentence = L.Formula Empty`), uniform vs. mixed supports, diagonal atoms,
the single-existential rule in `UF₁`, nested blocks, free-variable bounds, and realization.
-/

namespace MathlibExtTest.ModelTheory.OneDimensionalFragment

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula

private inductive Rel : ℕ → Type
  | unary : Rel 1
  | binary : Rel 2
  | ternary : Rel 3

private abbrev L : Language := ⟨fun _ ↦ Empty, Rel⟩

private abbrev unary : L.Relations 1 := Rel.unary
private abbrev binary : L.Relations 2 := Rel.binary
private abbrev ternary : L.Relations 3 := Rel.ternary

/-! ### Quantified sentences (`L.Sentence = L.Formula Empty`) -/

/-- `∃ x, P(x)` as an `L.Sentence` belongs to both `UF₁` and `GF₁`. -/
private def existsUnarySentence : L.Sentence :=
  exLast 0 1 (relationAtom unary ![Sum.inr (0 : Fin 1)])

example : IsOneDimensional true existsUnarySentence :=
  .block (n := 0) (k := 1) ∅
    (.atom unary ![Sum.inr 0] (by decide) (by unfold HasUniformSupport; decide)) (by decide)

example : IsOneDimensional false existsUnarySentence :=
  .block (n := 0) (k := 1) ∅
    (.atom unary ![Sum.inr 0] (by decide) (by unfold HasUniformSupport; decide)) (by decide)

/-- `∃ x ∃ y, R(x, y) ∧ R(y, x)` as an `L.Sentence` belongs to `UF₁`. -/
private def uniformSentence : L.Sentence :=
  exLast 0 2
    (relationAtom binary ![Sum.inr (0 : Fin 2), Sum.inr 1] ⊓
      relationAtom binary ![Sum.inr (1 : Fin 2), Sum.inr 0])

example : IsOneDimensional true uniformSentence :=
  .block (n := 0) (k := 2) {Sum.inr 0, Sum.inr 1}
    (.conj (.atom binary _ (by decide) (by unfold HasUniformSupport; decide))
      (.atom binary _ (by decide) (by unfold HasUniformSupport; decide)))
    (by decide)

/-- `∃ x ∃ y ∃ z, R(x, y) ∧ R(x, z)` as an `L.Sentence` belongs to `GF₁`. -/
private def mixedSentence : L.Sentence :=
  exLast 0 3
    (relationAtom binary ![Sum.inr (0 : Fin 3), Sum.inr 1] ⊓
      relationAtom binary ![Sum.inr (0 : Fin 3), Sum.inr 2])

example : IsOneDimensional false mixedSentence :=
  .block (n := 0) (k := 3) ∅
    (.conj (.atom binary _ (by decide) (by unfold HasUniformSupport; decide))
      (.atom binary _ (by decide) (by unfold HasUniformSupport; decide)))
    (by decide)

/-- Nested sentence `∃ x ∃ y, R(x, y) ∧ (∃ z, R(x, z) ∧ R(z, x))` belongs to `UF₁`: the inner
block leaves only `x` free and enters the outer `{x, y}`-uniform matrix via `.fragment`. -/
private def nestedUniformSentence : L.Sentence :=
  let inner : L.BoundedFormula Empty 2 :=
    exLast 2 1
      (relationAtom binary ![Sum.inr (0 : Fin 3), Sum.inr 2] ⊓
        relationAtom binary ![Sum.inr (2 : Fin 3), Sum.inr 0])
  exLast 0 2 (relationAtom binary ![Sum.inr (0 : Fin 2), Sum.inr 1] ⊓ inner)

example : IsOneDimensional true nestedUniformSentence := by
  refine .block (n := 0) (k := 2) {Sum.inr 0, Sum.inr 1} (.conj ?_ (.fragment ?_)) (by decide)
  · exact .atom binary _ (by decide) (by unfold HasUniformSupport; decide)
  · exact .block (n := 2) (k := 1) {Sum.inr 0, Sum.inr 2}
      (.conj (.atom binary _ (by decide) (by unfold HasUniformSupport; decide))
        (.atom binary _ (by decide) (by unfold HasUniformSupport; decide)))
      (by decide)

/-! ### Uniform vs. mixed supports and diagonal atoms -/

private def xy : Fin 2 → ℕ ⊕ Fin 1 := ![Sum.inl 0, Sum.inr 0]
private def yx : Fin 2 → ℕ ⊕ Fin 1 := ![Sum.inr 0, Sum.inl 0]
private def xxy : Fin 3 → ℕ ⊕ Fin 1 := ![Sum.inl 0, Sum.inl 0, Sum.inr 0]
private def xz : Fin 2 → ℕ ⊕ Fin 2 := ![Sum.inl 0, Sum.inr 1]
private def xy2 : Fin 2 → ℕ ⊕ Fin 2 := ![Sum.inl 0, Sum.inr 0]

/-- Reversed arguments and repeated variables with the same variable set `{0, &0}` are uniform. -/
example : IsOneDimensional true
    (exLast 0 1 (relationAtom binary xy ⊓ relationAtom binary yx ⊓ relationAtom ternary xxy)) :=
  .block (n := 0) (k := 1) {Sum.inl 0, Sum.inr 0}
    (.conj (.conj (.atom binary xy (by decide) (by unfold HasUniformSupport; decide))
        (.atom binary yx (by decide) (by unfold HasUniformSupport; decide)))
      (.atom ternary xxy (by decide) (by unfold HasUniformSupport; decide)))
    (by decide)

/-- Diagonal atom `R(x, x)` has one distinct variable, so it is a unary atom directly in `UF₁`. -/
example : IsOneDimensional true
    (relationAtom binary (fun _ : Fin 2 ↦ (Sum.inl 0 : ℕ ⊕ Fin 0))) :=
  .unary binary _ (by decide)

/-- Mixed supports `{x, y}` and `{x, z}` have no common uniform support. -/
example : ¬ ∃ s : Finset (ℕ ⊕ Fin 2),
    HasUniformSupport true s xy2 ∧ HasUniformSupport true s xz := by
  rintro ⟨s, hxy, hxz⟩
  have h : Finset.univ.image xy2 = Finset.univ.image xz :=
    (hxy rfl (by decide)).trans (hxz rfl (by decide)).symm
  exact (by decide : Finset.univ.image xy2 ≠ Finset.univ.image xz) h

/-- Distinct binary supports are allowed in a `GF₁` block binding both extra variables. -/
example : IsOneDimensional false
    (exLast 0 2 (relationAtom binary xy2 ⊓ relationAtom binary xz)) :=
  .block (n := 0) (k := 2) ∅
    (.conj (.atom binary xy2 (by decide) (by unfold HasUniformSupport; decide))
      (.atom binary xz (by decide) (by unfold HasUniformSupport; decide)))
    (by decide)

/-- Binding only one of three occurring variables leaves two free, failing the block bound. -/
private def twoFreeAfterOneBinder : L.BoundedFormula ℕ 1 :=
  exLast 1 1 (relationAtom binary xy2 ⊓ relationAtom binary xz)

example : ¬ twoFreeAfterOneBinder.freeVarCount ≤ 1 := by decide

/-- An admitted unary formula enters a uniform matrix via `.fragment` without sharing support. -/
example : IsOneDimensionalMatrix true {Sum.inl 0, Sum.inr 0}
    (relationAtom unary ![Sum.inl 2] ⊓ relationAtom binary xy) :=
  .conj (.fragment (.unary unary ![Sum.inl 2] (by decide)))
    (.atom binary xy (by decide) (by unfold HasUniformSupport; decide))

/-! ### Single-existential closure rule (iv) in `UF₁` -/

/-- `∃ x, P(x) ∧ (P(y) ∧ P(z))` has two remaining free variables `{1, 2}`: the block guard rejects
it, while `UF₁` rule (iv) (`.ex`) admits it directly from the already admitted conjunction. -/
private def conjThreeVars : L.BoundedFormula ℕ 1 :=
  relationAtom unary ![Sum.inr 0] ⊓
    (relationAtom unary ![Sum.inl 1] ⊓ relationAtom unary ![Sum.inl 2])

example : ¬ conjThreeVars.ex.freeVarCount ≤ 1 := by decide

example : IsOneDimensional true conjThreeVars.ex :=
  .ex rfl (.conj (.unary unary _ (by decide))
    (.conj (.unary unary _ (by decide)) (.unary unary _ (by decide))))

/-! ### Realization checks -/

private instance instStructureBool : L.Structure Bool where
  funMap f := Empty.elim f
  RelMap r xs := by
    cases r with
    | unary => exact xs 0 = true
    | binary => exact xs 0 = xs 1
    | ternary => exact xs 0 = xs 1 ∧ xs 1 = xs 2

/-- The sentence `∃ x, P(x)` holds in `Bool` with witness `true`. -/
example : existsUnarySentence.Realize Bool := by
  change (relationAtom unary ![Sum.inr (0 : Fin 1)]).ex.Realize Empty.elim Fin.elim0
  rw [BoundedFormula.realize_ex]
  exact ⟨true, rfl⟩

/-- Binding slot `0` changes the bound variable, whereas a free named variable stays fixed. -/
example : (exLast 0 1 (relationAtom unary ![Sum.inr (0 : Fin 1)])).Realize
    (fun _ : ℕ ↦ false) Fin.elim0 := by
  change (relationAtom unary ![Sum.inr (0 : Fin 1)]).ex.Realize (fun _ : ℕ ↦ false) Fin.elim0
  rw [BoundedFormula.realize_ex]
  exact ⟨true, rfl⟩

example : ¬ (exLast 0 1 (relationAtom unary ![Sum.inl (0 : ℕ)])).Realize
    (fun _ : ℕ ↦ false) Fin.elim0 := by
  change ¬ (relationAtom unary ![Sum.inl (0 : ℕ)]).ex.Realize (fun _ : ℕ ↦ false) Fin.elim0
  rw [BoundedFormula.realize_ex]
  rintro ⟨_, h⟩
  exact Bool.noConfusion h

end MathlibExtTest.ModelTheory.OneDimensionalFragment
