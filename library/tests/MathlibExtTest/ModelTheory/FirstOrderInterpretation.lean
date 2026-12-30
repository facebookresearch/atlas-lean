/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.FirstOrderInterpretation
import Mathlib.SetTheory.Cardinal.Finite

namespace MathlibExtTest.ModelTheory.FirstOrderInterpretation

open FirstOrder FirstOrder.Language CategoryTheory

/-! ### Fixtures -/

-- The vocabulary with one binary relation name, for directed graphs.
private def graphVoc : Vocabulary := ⟨Unit, fun _ => 2⟩

-- The empty vocabulary, for plain sets.
private def emptyVoc : Vocabulary := ⟨Empty, Empty.elim⟩

-- The edge relation name of `graphVoc`.
private def edge : graphVoc.toLanguage.Relations 2 := ⟨(), rfl⟩

-- The class of all structures over `V` whose universe is a nonempty type.
private def allNonempty (V : Vocabulary) : StructureClass.{0} V where
  carrier := {M | Nonempty M}
  nonempty _ h := h
  mem_of_equiv _ _ hM hMN := ⟨hMN.some hM.some⟩

-- A finite set as a structure over the empty vocabulary.
private instance emptyVocStructure (n : ℕ) : emptyVoc.toLanguage.Structure (Fin n) where
  funMap := fun f => isEmptyElim f
  RelMap := fun R _ => R.1.elim

/-! ### The identity interpretation -/

-- One component of dimension one, universe formula `⊤`, and each relation name applied to the
-- variables of its arguments, in order.
private abbrev identity (V : Vocabulary) : Interpretation V V where
  Component := Unit
  dim _ := 1
  univFormula _ := ⊤
  relFormula R _ := R.formula fun j => Term.var (finSigmaFinEquiv ⟨j, 0⟩)

private theorem identity_relFormula (V : Vocabulary) {n : ℕ} (R : V.toLanguage.Relations n)
    (c : Fin n → (identity V).Component) :
    (identity V).relFormula R c =
      R.formula fun j => Term.var (finSigmaFinEquiv ⟨j, ⟨0, Nat.one_pos⟩⟩) :=
  rfl

private def identityEquiv (V : Vocabulary) (M : Type) [V.toLanguage.Structure M] :
    (identity V).Output M ≃[V.toLanguage] M where
  toFun p := p.2.1 ⟨0, Nat.one_pos⟩
  invFun a := ⟨(), fun _ => a, by simp [identity]⟩
  left_inv := by
    rintro ⟨⟨⟩, a, ha⟩
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i => ?_)))
    exact congrArg a (Fin.ext (Nat.lt_one_iff.1 i.2).symm)
  right_inv _ := rfl
  map_fun' f := isEmptyElim f
  map_rel' R x := by
    change _ ↔ ((identity V).relFormula R fun j => (x j).1).Realize ((identity V).concat x)
    rw [identity_relFormula]
    refine Iff.trans ?_ Formula.realize_rel.symm
    simp only [Term.realize_var, Interpretation.concat, Function.comp_apply,
      Equiv.symm_apply_apply]
    rfl

-- The identity of a class is a first-order interpretation (the source's Remark 3.4).
example (V : Vocabulary) :
    StructureClass.IsFirstOrderInterpretation (id : allNonempty V → allNonempty V) :=
  ⟨identity V, fun A => ⟨identityEquiv V A.1⟩⟩

-- The identity interpretation is quantifier-free and non-copying.
example (V : Vocabulary) : (identity V).IsQuantifierFree :=
  ⟨fun _ => BoundedFormula.IsQF.top, fun _ _ => (BoundedFormula.IsAtomic.rel _ _).isQF⟩

example (V : Vocabulary) : (identity V).IsNonCopying :=
  ⟨(), fun _ => rfl, rfl⟩

-- The identity of a class is surjective, and equivalent to itself.
example (V : Vocabulary) :
    StructureClass.IsSurjectiveUpToIso (id : allNonempty V → allNonempty V) :=
  fun B => ⟨B, ⟨Language.Equiv.refl _ _⟩⟩

example (V : Vocabulary) :
    StructureClass.Equivalent (id : allNonempty V → allNonempty V) id :=
  fun _ => ⟨Language.Equiv.refl _ _⟩

/-! ### Reversing the arguments: the relation formula reads the concatenated tuple -/

-- One component of dimension one, universe formula `⊤`, and each relation name applied to the
-- variables of its arguments in reverse order: on graphs, the converse graph.
private abbrev converse : Interpretation graphVoc graphVoc where
  Component := Unit
  dim _ := 1
  univFormula _ := ⊤
  relFormula R _ := R.formula fun j => Term.var (finSigmaFinEquiv ⟨Fin.rev j, 0⟩)

-- The directed graph on `Fin 2` with the single edge from `0` to `1`.
private instance oneEdge : graphVoc.toLanguage.Structure (Fin 2) where
  funMap := fun f => isEmptyElim f
  RelMap := fun {n} _ x => ∃ h : n = 2, x (Fin.cast h.symm 0) = 0 ∧ x (Fin.cast h.symm 1) = 1

private def vertex (a : Fin 2) : converse.Output (Fin 2) := ⟨(), fun _ => a, by simp [converse]⟩

private theorem converse_relFormula {n : ℕ} (R : graphVoc.toLanguage.Relations n)
    (c : Fin n → converse.Component) :
    converse.relFormula R c =
      R.formula fun j => Term.var (finSigmaFinEquiv ⟨Fin.rev j, ⟨0, Nat.one_pos⟩⟩) :=
  rfl

-- The output has the edge from `1` to `0`, and not the edge from `0` to `1`.
example : Structure.RelMap edge ![vertex 1, vertex 0] := by
  show (converse.relFormula edge fun j => (![vertex 1, vertex 0] j).1).Realize
    (converse.concat ![vertex 1, vertex 0])
  rw [converse_relFormula, Formula.realize_rel]
  simp only [Term.realize_var, Interpretation.concat, Function.comp_apply, Equiv.symm_apply_apply]
  exact ⟨rfl, rfl, rfl⟩

example : ¬ Structure.RelMap edge ![vertex 0, vertex 1] := by
  show ¬ (converse.relFormula edge fun j => (![vertex 0, vertex 1] j).1).Realize
    (converse.concat ![vertex 0, vertex 1])
  rw [converse_relFormula, Formula.realize_rel]
  simp only [Term.realize_var, Interpretation.concat, Function.comp_apply, Equiv.symm_apply_apply]
  rintro ⟨h, h1, -⟩
  cases h
  exact absurd h1 (by decide)

/-! ### Squaring a set: one component of dimension two -/

private def square : Interpretation emptyVoc emptyVoc where
  Component := Unit
  dim _ := 2
  univFormula _ := ⊤
  relFormula R _ := R.1.elim

private def squareEquiv (n : ℕ) : square.Output (Fin n) ≃ (Fin 2 → Fin n) where
  toFun p := p.2.1
  invFun a := ⟨(), a, by simp [square]⟩
  left_inv := by rintro ⟨⟨⟩, a, ha⟩; rfl
  right_inv _ := rfl

-- The output universe on a set of two elements has the four pairs of its elements.
example : Nat.card (square.Output (Fin 2)) = 4 := by
  rw [Nat.card_congr (squareEquiv 2)]
  simp

-- Squaring is a first-order interpretation, quantifier-free, and not non-copying.
example : StructureClass.IsFirstOrderInterpretation
    (fun A : allNonempty emptyVoc =>
      (⟨Bundled.of (square.Output A.1), ⟨⟨(), fun _ => (A.2 : Nonempty A.1).some,
        by simp [square]⟩⟩⟩ : allNonempty emptyVoc)) :=
  ⟨square, fun A => ⟨Language.Equiv.refl emptyVoc.toLanguage (square.Output A.1)⟩⟩

example : square.IsQuantifierFree :=
  ⟨fun _ => BoundedFormula.IsQF.top, fun R _ => R.1.elim⟩

example : ¬ square.IsNonCopying := by
  rintro ⟨_, -, h⟩
  exact absurd h (by simp [square])

/-! ### Components of dimension zero -/

-- One component of dimension zero whose formula is the sentence `⊤`, or `⊥`.
private def constant (holds : Bool) : Interpretation emptyVoc emptyVoc where
  Component := Unit
  dim _ := 0
  univFormula _ := if holds then ⊤ else ⊥
  relFormula R _ := R.1.elim

-- The empty tuple is an output element exactly when the sentence holds.
example : Nat.card ((constant true).Output (Fin 3)) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun p q => ?_⟩, ⟨⟨(), finZeroElim, by simp [constant]⟩⟩⟩
  rcases p with ⟨⟨⟩, a, ha⟩
  rcases q with ⟨⟨⟩, b, hb⟩
  obtain rfl : a = b := funext finZeroElim
  rfl

example : IsEmpty ((constant false).Output (Fin 3)) :=
  ⟨fun ⟨_, _, h⟩ => h⟩

-- Formulas with an empty output universe describe no function into a class, since the
-- structures of a class have nonempty universes.
example (f : allNonempty emptyVoc → allNonempty emptyVoc) :
    ¬ (constant false).Describes f := fun h =>
  have hA : (Bundled.of (Fin 3) : Bundled emptyVoc.toLanguage.Structure) ∈
      allNonempty emptyVoc := ⟨(0 : Fin 3)⟩
  (((allNonempty emptyVoc).nonempty _ (f ⟨_, hA⟩).2).map (h ⟨_, hA⟩).some.symm).elim
    fun ⟨_, _, h⟩ => h

end MathlibExtTest.ModelTheory.FirstOrderInterpretation
