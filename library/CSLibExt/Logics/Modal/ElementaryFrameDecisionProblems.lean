/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.ElementaryFrames
public import CSLibExt.Complexity.NPComplete.ModalLogicS5SatisfiabilityDefs

/-!
# Decision problems over elementary classes of Kripke frames

This module supplies the syntax and encoded decision problems needed to state decidability and
complexity results for elementary modal logics. It reuses `GlobalSatisfiable` and
`FiniteGlobalSatisfiable` from `ElementaryFrames` and the repository's canonical postfix encoding
of unimodal formulas.

`TwoVariableFormula` uses the two named variables `0` and `1`, including rebinding.
One `UniversalHornClause` represents one universally quantified implication over the frame relation
and equality, and `IsUniversalHorn` uses a list of them. Both notions compare their concrete syntax
with Mathlib frame sentences over nonempty frames.

No decidability or complexity result is asserted here.

## Main definitions

* `TwoVariableFormula`, `IsTwoVariable`: named-variable first-order syntax and its frame-sentence
  representation.
* `UniversalHornClause`, `IsUniversalHorn`: finite universal Horn specifications of frame classes.
* `GlobalSatisfiabilityProblem`, `FiniteGlobalSatisfiabilityProblem`,
  `LocalSatisfiabilityProblem`: the three predicates on encoded modal-formula instances.
* `globalSatisfiabilityDecision`, `finiteGlobalSatisfiabilityDecision`,
  `localSatisfiabilityDecision`: their bitstring decision problems.

## References

* [J. Michaliszyn and J. Otop, *Decidable Elementary Modal Logics*
  (Theorem 2, p. 492)][michaliszyn2012decidable].
* [J. Michaliszyn, J. Otop, and P. Witkowski, *Satisfiability vs. Finite Satisfiability in
  Elementary Modal Logics* (§§1–2, pp. 141–144)][michaliszyn2012satisfiability].
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace Cslib.Modal.ElementaryFrames

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.ModalLogicS5Satisfiability
  (ModalLogicS5SatisfiabilityInstance WellFormed parse)

/-- A first-order formula using only the two named variables `0` and `1`.
Quantifiers name the variable they bind, so rebinding either name is allowed.

Source: Derived here to state the two-variable frame-sentence condition recalled in
[Michaliszyn, Otop, and Witkowski, *Satisfiability vs. Finite Satisfiability in Elementary Modal
Logics* (§1, p. 142)][michaliszyn2012satisfiability]. -/
inductive TwoVariableFormula
  | falsum
  | equal (x y : Fin 2)
  | related (x y : Fin 2)
  | implication (φ ψ : TwoVariableFormula)
  | all (x : Fin 2) (φ : TwoVariableFormula)
  | ex (x : Fin 2) (φ : TwoVariableFormula)

namespace TwoVariableFormula

/-- The named variables that occur free in a two-variable formula.

Source: Derived here from `TwoVariableFormula`. -/
def freeVariables : TwoVariableFormula → Finset (Fin 2)
  | .falsum => ∅
  | .equal x y => {x, y}
  | .related x y => {x, y}
  | .implication φ ψ => φ.freeVariables ∪ ψ.freeVariables
  | .all x φ => φ.freeVariables.erase x
  | .ex x φ => φ.freeVariables.erase x

/-- A two-variable formula is a sentence when it has no free named variable.

Source: Derived here from `TwoVariableFormula.freeVariables`. -/
def IsSentence (φ : TwoVariableFormula) : Prop := φ.freeVariables = ∅

/-- Truth of a named-variable formula in a frame under a variable assignment.

Source: Derived here from `TwoVariableFormula`. -/
def Realize {W : Type*} (rel : W → W → Prop) :
    TwoVariableFormula → (Fin 2 → W) → Prop
  | .falsum, _ => False
  | .equal x y, v => v x = v y
  | .related x y, v => rel (v x) (v y)
  | .implication φ ψ, v => φ.Realize rel v → ψ.Realize rel v
  | .all x φ, v => ∀ w, φ.Realize rel (Function.update v x w)
  | .ex x φ, v => ∃ w, φ.Realize rel (Function.update v x w)

end TwoVariableFormula

/-- A frame sentence is equivalent over every nonempty frame to a closed formula using the two
named variables `0` and `1` exactly when `IsTwoVariable Φ` holds.

Source: Derived here from the two-variable frame-sentence condition recalled in
[Michaliszyn, Otop, and Witkowski, *Satisfiability vs. Finite Satisfiability in Elementary Modal
Logics* (§1, p. 142)][michaliszyn2012satisfiability]. -/
def IsTwoVariable (Φ : frameLanguage.Sentence) : Prop :=
  ∃ φ : TwoVariableFormula, φ.IsSentence ∧
    ∀ (W : Type) (rel : W → W → Prop) (_ : Nonempty W) (v : Fin 2 → W),
      @Sentence.Realize frameLanguage W (frameStructure rel) Φ ↔ φ.Realize rel v

/-- Atomic frame formulas allowed in universal Horn clauses.

Source: [J. Michaliszyn and J. Otop, *Decidable Elementary Modal Logics*
(§II, p. 492)][michaliszyn2012decidable]. -/
inductive FrameAtom (Var : Type*)
  | equal (x y : Var)
  | related (x y : Var)

/-- Truth of a frame atom under a variable assignment.

Source: Derived here from `FrameAtom`. -/
def FrameAtom.Realize {Var W : Type*} (rel : W → W → Prop) (v : Var → W) :
    FrameAtom Var → Prop
  | .equal x y => v x = v y
  | .related x y => rel (v x) (v y)

/-- A Horn clause: a finite conjunction of atomic premises implies at most one atomic conclusion.
`none` is the empty, false conclusion.

Source: [J. Michaliszyn and J. Otop, *Decidable Elementary Modal Logics*
(§II, p. 492)][michaliszyn2012decidable]. -/
structure UniversalHornClause where
  /-- The finite list of atomic premises. -/
  premises : List (FrameAtom ℕ)
  /-- The unique positive atom, or `none` for the false conclusion. -/
  conclusion : Option (FrameAtom ℕ)

/-- Truth of a universally quantified Horn clause in a frame.

Source: Derived here from `UniversalHornClause`. -/
def UniversalHornClause.Realize {W : Type*} (c : UniversalHornClause)
    (rel : W → W → Prop) : Prop :=
  ∀ v : ℕ → W, (∀ a ∈ c.premises, a.Realize rel v) →
    match c.conclusion with
    | none => False
    | some a => a.Realize rel v

/-- A frame sentence is equivalent over every nonempty frame to a finite conjunction of
universally quantified Horn clauses exactly when `IsUniversalHorn Φ` holds.

Source: [J. Michaliszyn and J. Otop, *Decidable Elementary Modal Logics*
(§II, p. 492)][michaliszyn2012decidable]. -/
def IsUniversalHorn (Φ : frameLanguage.Sentence) : Prop :=
  ∃ clauses : List UniversalHornClause,
    ∀ (W : Type) (rel : W → W → Prop) (_ : Nonempty W),
      @Sentence.Realize frameLanguage W (frameStructure rel) Φ ↔
        ∀ c ∈ clauses, c.Realize rel

/-- A modal formula is true at some world of a model whose frame realizes `Φ`.

Source: [J. Michaliszyn, J. Otop, and P. Witkowski, *Satisfiability vs. Finite Satisfiability in
Elementary Modal Logics* (§2, p. 144)][michaliszyn2012satisfiability]. -/
def LocalSatisfiable (Φ : frameLanguage.Sentence) (φ : Formula ℕ) : Prop :=
  ∃ (W : Type) (M : KripkeModel W ℕ) (w : W), FrameModels M Φ ∧ M.Satisfies w φ

/-- The canonical encoded instance type: a variable bound and a postfix modal-formula token list.

Source: Derived here by reusing the canonical encoding from
`CSLibExt.Complexity.NPComplete.ModalLogicS5SatisfiabilityDefs`. -/
abbrev SatisfiabilityInstance := ModalLogicS5SatisfiabilityInstance

/-- A parsed modal-formula instance is globally satisfiable over frames realizing `Φ`.

Source: [J. Michaliszyn, J. Otop, and P. Witkowski, *Satisfiability vs. Finite Satisfiability in
Elementary Modal Logics* (§2, p. 144)][michaliszyn2012satisfiability]. The source fixes no bitstring
encoding; the representation here reuses the repository's canonical postfix encoding. -/
def GlobalSatisfiabilityProblem (Φ : frameLanguage.Sentence)
    (i : SatisfiabilityInstance) : Prop :=
  WellFormed i ∧ ∃ φ, parse i.2 [] = some φ ∧ GlobalSatisfiable Φ φ

/-- A parsed modal-formula instance is finitely globally satisfiable over frames realizing `Φ`.

Source: [J. Michaliszyn, J. Otop, and P. Witkowski, *Satisfiability vs. Finite Satisfiability in
Elementary Modal Logics* (§2, p. 144)][michaliszyn2012satisfiability]. The source fixes no bitstring
encoding; the representation here reuses the repository's canonical postfix encoding. -/
def FiniteGlobalSatisfiabilityProblem (Φ : frameLanguage.Sentence)
    (i : SatisfiabilityInstance) : Prop :=
  WellFormed i ∧ ∃ φ, parse i.2 [] = some φ ∧ FiniteGlobalSatisfiable Φ φ

/-- A parsed modal-formula instance is locally satisfiable over frames realizing `Φ`.

Source: [J. Michaliszyn, J. Otop, and P. Witkowski, *Satisfiability vs. Finite Satisfiability in
Elementary Modal Logics* (§2, p. 144)][michaliszyn2012satisfiability]. The source fixes no bitstring
encoding; the representation here reuses the repository's canonical postfix encoding. -/
def LocalSatisfiabilityProblem (Φ : frameLanguage.Sentence)
    (i : SatisfiabilityInstance) : Prop :=
  WellFormed i ∧ ∃ φ, parse i.2 [] = some φ ∧ LocalSatisfiable Φ φ

open Classical in
/-- Global satisfiability over `Φ` as a decision problem on the canonical bitstring encoding of
modal-formula instances. Undecodable and malformed strings are no-instances.

Source: Derived here from `GlobalSatisfiabilityProblem` and the canonical bitstring encoding. -/
noncomputable def globalSatisfiabilityDecision (Φ : frameLanguage.Sentence) : DecisionProblem :=
  fun x =>
    match MetaMathlibExt.BitstringEncoding.bitDecode (α := SatisfiabilityInstance) x with
    | some i => decide (GlobalSatisfiabilityProblem Φ i)
    | none => false

open Classical in
/-- Finite global satisfiability over `Φ` as a decision problem on the canonical bitstring
encoding. Undecodable and malformed strings are no-instances.

Source: Derived here from `FiniteGlobalSatisfiabilityProblem` and the canonical bitstring
encoding. -/
noncomputable def finiteGlobalSatisfiabilityDecision
    (Φ : frameLanguage.Sentence) : DecisionProblem :=
  fun x =>
    match MetaMathlibExt.BitstringEncoding.bitDecode (α := SatisfiabilityInstance) x with
    | some i => decide (FiniteGlobalSatisfiabilityProblem Φ i)
    | none => false

open Classical in
/-- Local satisfiability over `Φ` as a decision problem on the canonical bitstring encoding.
Undecodable and malformed strings are no-instances.

Source: Derived here from `LocalSatisfiabilityProblem` and the canonical bitstring encoding. -/
noncomputable def localSatisfiabilityDecision (Φ : frameLanguage.Sentence) : DecisionProblem :=
  fun x =>
    match MetaMathlibExt.BitstringEncoding.bitDecode (α := SatisfiabilityInstance) x with
    | some i => decide (LocalSatisfiabilityProblem Φ i)
    | none => false

end Cslib.Modal.ElementaryFrames
