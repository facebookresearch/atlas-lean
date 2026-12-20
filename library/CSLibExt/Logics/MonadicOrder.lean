/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.WS1S.Basic
public import Mathlib.Computability.RE
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Finite.Basic

/-!
# Monadic second-order theories of linear orders

Individual variables range over an order and monadic variables over sets of its
points. De Bruijn indices track these two scopes separately. The weak semantics
restricts the second quantifier to finite sets; the full semantics uses all sets.
Predicate symbols are unary and are interpreted independently of the set variables.

The theory of an order is its set of true sentences; a class theory consists of
the sentences true in every order in that class. The pure weak language on ℕ embeds
into the existing WS1S language, using neither zero nor successor terms. The
same translation gives a fixed injective Gödel numbering for pure sentences,
independently of the model or the choice of full versus weak set quantifiers.

## Source

- Saharon Shelah, *The monadic theory of order*, Annals of Mathematics 102 (1975),
  379–419; [corrected version, §0](https://arxiv.org/abs/2305.00968v1).

No decidability or undecidability theorem is asserted here.
-/

@[expose] public section

namespace Cslib.Logic.MonadicOrder

universe u v

/-- Formulas with `n` individual and `m` set variables in scope. Atomic formulas are point
 equality and order, a unary predicate from `P`, and membership in a set variable. Falsity
 and implication generate the Boolean connectives; individual and set binders each extend
 their own scope. -/
inductive Formula (P : Type u) : ℕ → ℕ → Type u where
  | bot {n m : ℕ} : Formula P n m
  | eq {n m : ℕ} (x y : Fin n) : Formula P n m
  | lt {n m : ℕ} (x y : Fin n) : Formula P n m
  | pred {n m : ℕ} (p : P) (x : Fin n) : Formula P n m
  | mem {n m : ℕ} (x : Fin n) (s : Fin m) : Formula P n m
  | imp {n m : ℕ} (φ ψ : Formula P n m) : Formula P n m
  | all {n m : ℕ} (φ : Formula P (n + 1) m) : Formula P n m
  | allSet {n m : ℕ} (φ : Formula P n (m + 1)) : Formula P n m

/-- A closed formula has neither element nor set variables in scope. -/
abbrev Sentence (P : Type u) := Formula P 0 0

namespace Formula

variable {P : Type u} {n m : ℕ}

/-- Negation in the implication/falsity basis. -/
def neg (φ : Formula P n m) : Formula P n m := .imp φ .bot

/-- Existential quantification over points. -/
def ex (φ : Formula P (n + 1) m) : Formula P n m := (Formula.all φ.neg).neg

/-- Existential quantification over sets, with the same domain as `allSet`. -/
def exSet (φ : Formula P n (m + 1)) : Formula P n m := (Formula.allSet φ.neg).neg

/-- Embed the pure order syntax into WS1S, which only adds zero and successor terms. -/
def toWS1S : {n m : ℕ} → Formula Empty n m → WS1S.WS1SFormula
  | _, _, .bot => .falsum
  | _, _, .eq x y => .eq (.var x.val) (.var y.val)
  | _, _, .lt x y => .lt (.var x.val) (.var y.val)
  | _, _, .pred p _ => p.elim
  | _, _, .mem x s => .mem (.var x.val) s.val
  | _, _, .imp φ ψ => .imp φ.toWS1S ψ.toWS1S
  | _, _, .all φ => .all φ.toWS1S
  | _, _, .allSet φ => .allSet φ.toWS1S

end Formula

/-- A nonempty linear order with an interpretation of each unary predicate symbol. -/
structure Model (P : Type u) where
  Carrier : Type v
  order : LinearOrder Carrier
  inhabited : Nonempty Carrier
  predicate : P → Set Carrier

namespace Model

/-- The nonempty linear order `D` as a model with no unary predicate symbols. -/
abbrev pure (D : Type v) [LinearOrder D] [Nonempty D] : Model Empty where
  Carrier := D
  order := inferInstance
  inhabited := inferInstance
  predicate := Empty.elim

end Model

/-- Whether monadic quantifiers range over all subsets or only finite subsets. -/
inductive SetQuantification where
  | full | weak

/-- Whether the specified set is in the domain of a monadic quantifier. -/
def SetQuantification.allows {D : Type v} (mode : SetQuantification) (s : Set D) : Prop :=
  match mode with
  | .full => True
  | .weak => s.Finite

namespace Formula

variable {P : Type u} {n m : ℕ}

/-- Evaluate with separate assignments; each binder extends only its own scope. -/
def realize (M : Model.{u, v} P) (mode : SetQuantification) :
    {n m : ℕ} → Formula P n m → (Fin n → M.Carrier) → (Fin m → Set M.Carrier) → Prop
  | _, _, .bot, _, _ => False
  | _, _, .eq x y, elem, _ => elem x = elem y
  | _, _, .lt x y, elem, _ => M.order.lt (elem x) (elem y)
  | _, _, .pred p x, elem, _ => elem x ∈ M.predicate p
  | _, _, .mem x s, elem, sets => elem x ∈ sets s
  | _, _, .imp φ ψ, elem, sets => φ.realize M mode elem sets → ψ.realize M mode elem sets
  | _, _, .all φ, elem, sets => ∀ a, φ.realize M mode (Fin.cons a elem) sets
  | _, _, .allSet φ, elem, sets => ∀ s, mode.allows s → φ.realize M mode elem (Fin.cons s sets)

/-- Existential set quantification searches the selected domain, not the other set scope. -/
theorem realize_exSet (M : Model.{u, v} P) (mode : SetQuantification)
    (φ : Formula P n (m + 1)) (elem : Fin n → M.Carrier) (sets : Fin m → Set M.Carrier) :
    φ.exSet.realize M mode elem sets ↔
      ∃ s, mode.allows s ∧ φ.realize M mode elem (Fin.cons s sets) := by
  classical
  simp only [exSet, neg, realize, imp_false, not_forall, not_not, exists_prop]

/-- Existential element quantification searches all points of the order. -/
theorem realize_ex (M : Model.{u, v} P) (mode : SetQuantification)
    (φ : Formula P (n + 1) m) (elem : Fin n → M.Carrier) (sets : Fin m → Set M.Carrier) :
    φ.ex.realize M mode elem sets ↔ ∃ a, φ.realize M mode (Fin.cons a elem) sets := by
  classical
  simp only [ex, neg, realize, imp_false, not_forall, not_not]

/-- Truth of a closed formula in `M`, using the specified range of monadic quantifiers.
Both assignments are empty because the sentence has no free variables. -/
def holds (φ : Sentence P) (M : Model.{u, v} P) (mode : SetQuantification) : Prop :=
  φ.realize M mode Fin.elim0 Fin.elim0

end Formula

private def shiftAssignment {A : Type*} (a : A) (v : ℕ → A) : ℕ → A
  | 0 => a
  | i + 1 => v i

private theorem restrict_shift {A : Type*} {n : ℕ} (a : A) (v : ℕ → A) :
    Fin.cons a (fun i : Fin n => v i.val) = fun i : Fin (n + 1) =>
      shiftAssignment a v i.val := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp only [Fin.cons_zero, Fin.val_zero, shiftAssignment]
  · intro j
    simp only [Fin.cons_succ, Fin.val_succ, shiftAssignment]

/-- The pure weak order semantics on ℕ agrees with WS1S on the embedded formulas. -/
theorem Formula.realize_weak_nat_iff_toWS1S {n m : ℕ} (φ : Formula Empty n m)
    (elem : ℕ → ℕ) (sets : ℕ → Finset ℕ) :
    φ.realize (Model.pure ℕ) .weak (fun i => elem i.val) (fun i => (↑(sets i.val) : Set ℕ)) ↔
      φ.toWS1S.Holds elem sets := by
  induction φ generalizing elem sets with
  | bot => rfl
  | eq x y => rfl
  | lt x y => rfl
  | pred p x => exact p.elim
  | mem x s => exact Finset.mem_coe
  | imp φ ψ hφ hψ =>
    simp only [Formula.realize, Formula.toWS1S, WS1S.WS1SFormula.Holds, hφ, hψ]
  | all φ ih =>
    change (∀ a : ℕ, φ.realize (Model.pure ℕ) .weak (Fin.cons a (fun i => elem i.val))
      (fun i => (↑(sets i.val) : Set ℕ))) ↔ ∀ a : ℕ, φ.toWS1S.Holds (shiftAssignment a elem) sets
    simp only [restrict_shift, ih]
  | allSet φ ih =>
    rename_i n' m'
    change (∀ s : Set ℕ, s.Finite → φ.realize (Model.pure ℕ) .weak (fun i => elem i.val)
      (Fin.cons s (fun i => (↑(sets i.val) : Set ℕ)))) ↔
      ∀ s : Finset ℕ, φ.toWS1S.Holds elem (shiftAssignment s sets)
    have hshift (s : Finset ℕ) :
        Fin.cons (↑s : Set ℕ) (fun i : Fin m' => (↑(sets i.val) : Set ℕ)) =
          (fun i => (↑(shiftAssignment s sets i.val) : Set ℕ)) := by
      rw [restrict_shift (↑s : Set ℕ) (fun i => (↑(sets i) : Set ℕ))]
      funext i
      cases i.val <;> rfl
    constructor
    · intro h s
      apply (ih elem (shiftAssignment s sets)).mp
      rw [← hshift]
      exact h (↑s : Set ℕ) s.finite_toSet
    · intro h s hs
      rw [← hs.coe_toFinset, hshift]
      exact (ih elem (shiftAssignment hs.toFinset sets)).mpr (h hs.toFinset)

/-- A pure sentence is true in the natural order under weak quantification exactly when its
WS1S translation is true under any initial element and set assignments. -/
theorem Formula.holds_weak_nat_iff_toWS1S (φ : Sentence Empty)
    (elem : ℕ → ℕ) (sets : ℕ → Finset ℕ) :
    φ.holds (Model.pure ℕ) .weak ↔ φ.toWS1S.Holds elem sets := by
  have hv : (fun i : Fin 0 => elem i.val) = (Fin.elim0 : Fin 0 → ℕ) := by
    funext i
    exact i.elim0
  have hs : (fun i : Fin 0 => (↑(sets i.val) : Set ℕ)) = (Fin.elim0 : Fin 0 → Set ℕ) := by
    funext i
    exact i.elim0
  simpa only [Formula.holds, hv, hs] using φ.realize_weak_nat_iff_toWS1S elem sets

/-- The monadic theory of one order, with the selected interpretation of set quantifiers. -/
def theoryOf {P : Type u} (M : Model.{u, v} P) (mode : SetQuantification) : Set (Sentence P) :=
  {φ | φ.holds M mode}

/-- Fix a type $P$ of unary predicate symbols. Each model in the class $K$ has a nonempty linear
order and interprets each symbol in $P$ as a subset of its own underlying order.
The monadic theory of $K$ consists of exactly the sentences true in every model in $K$.
Set quantifiers range over all subsets of the order in full mode and over only the finite
subsets in weak mode. -/
def theoryOfClass {P : Type u} (K : Set (Model.{u, v} P)) (mode : SetQuantification) :
    Set (Sentence P) := {φ | ∀ M ∈ K, φ.holds M mode}

/-- The common theory of all nonempty pure linear orders in the carrier universe `Type v`. -/
def theoryOfOrder (mode : SetQuantification) : Set (Sentence Empty) :=
  theoryOfClass (Set.univ : Set (Model.{0, v} Empty)) mode

/-- The monadic theory of the real order in the pure signature. -/
noncomputable def theoryOfRealOrder (mode : SetQuantification) : Set (Sentence Empty) :=
  theoryOf (Model.pure ℝ) mode

/-- At fixed scopes the pure-syntax translation remembers every constructor and variable. -/
theorem Formula.toWS1S_injective {n m : ℕ} :
    Function.Injective (Formula.toWS1S (n := n) (m := m)) := by
  intro φ ψ h
  induction φ with
  | pred p _ => exact p.elim
  | imp p q ihp ihq =>
    cases ψ <;> first
    | exact (‹Empty›).elim
    | simp only [Formula.toWS1S, WS1S.WS1SFormula.imp.injEq] at h; try contradiction
    exact congrArg₂ Formula.imp (ihp h.1) (ihq h.2)
  | all p ih =>
    cases ψ <;> first
    | exact (‹Empty›).elim
    | simp only [Formula.toWS1S, WS1S.WS1SFormula.all.injEq] at h; try contradiction
    exact congrArg Formula.all (ih h)
  | allSet p ih =>
    cases ψ <;> first
    | exact (‹Empty›).elim
    | simp only [Formula.toWS1S, WS1S.WS1SFormula.allSet.injEq] at h; try contradiction
    exact congrArg Formula.allSet (ih h)
  | _ =>
    cases ψ <;> first | exact (‹Empty›).elim | simp_all [Formula.toWS1S, Fin.ext_iff]

/-- The fixed Gödel number of a pure order sentence, obtained from the existing WS1S numbering.
This encodes syntax only; it makes no assumption about the interpretation of the sentence. -/
def codeSentence (φ : Sentence Empty) : ℕ := WS1S.codeWS1S φ.toWS1S

/-- Distinct pure order sentences have distinct codes. -/
theorem codeSentence_injective : Function.Injective codeSentence :=
  WS1S.codeWS1S_injective.comp Formula.toWS1S_injective

/-- Numeric codes of members of a pure monadic theory; numbers outside the syntax are excluded. -/
def SentenceCodes (T : Set (Sentence Empty)) : Set ℕ := codeSentence '' T

/-- Testing a sentence's code agrees with membership in the original theory. -/
theorem codeSentence_mem_codes_iff {T : Set (Sentence Empty)} {φ : Sentence Empty} :
    codeSentence φ ∈ SentenceCodes T ↔ φ ∈ T := by
  constructor
  · rintro ⟨ψ, hψ, heq⟩
    exact codeSentence_injective heq ▸ hψ
  · intro hφ
    exact ⟨φ, hφ, rfl⟩

/-- A pure theory is decidable if its fixed set of sentence codes is computable. -/
def TheoryDecidable (T : Set (Sentence Empty)) : Prop :=
  ComputablePred (· ∈ SentenceCodes T)

end Cslib.Logic.MonadicOrder
