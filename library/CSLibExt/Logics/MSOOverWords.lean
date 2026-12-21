/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Monadic second-order logic over words
-/
module

public import CSLibExt.Logics.MonadicOrder
public import Mathlib.Computability.Language
public import Mathlib.Order.Fin.Basic

/-!
# Monadic second-order logic over words

Fix a finite alphabet `Σ`. A finite word `w = a₁ ⋯ aₙ` is the structure with
universe the positions `Fin w.length`, ordered by `<`, and with the unary
predicate `P a` holding at the positions carrying `a` (`wordModel`); the empty
word is the empty structure, whose satisfaction is given directly
(`realizeEmpty`, `holdsEmpty`). It satisfies every sentence `∀ x, ψ` and no
sentence `∃ x, ψ`, so `L(φ) ⊆ Σ*` contains the empty word exactly when `φ`
holds in the empty structure. Monadic second-order (MSO) formulas over `Σ`
are the reused `Cslib.Logic.MonadicOrder.Formula Σ`: first-order variables for
positions and second-order variables for sets of positions, atomic formulas
`x = y` (`Formula.eq`), `x < y` (`Formula.lt`), `P a x` (`Formula.pred`) and
`x ∈ X` (`Formula.mem`), Boolean connectives from falsity and implication, and
quantification over both kinds of variables (`Formula.all`, `Formula.allSet`).
A sentence `φ` defines the language `L(φ) : Language Σ` of words satisfying it
(`MSOOverWordsData.language`, `wordHolds`). The weak and full monadic theories
of `(ℕ, <)` are `MSOOverWordsData.ws1s = theoryOf (Model.pure ℕ) .weak` and
`MSOOverWordsData.s1s = theoryOf (Model.pure ℕ) .full`: set quantifiers range
over finite or arbitrary sets (`SetQuantification.weak` and
`SetQuantification.full`).

Positions are `0`-indexed (`Fin w.length`) rather than the page's `{1, …, n}`;
the two are order-isomorphic. On finite word models every set is finite, so the
weak and full semantics coincide; `L(φ)` uses the full semantics. Equality
(`Formula.eq`) is logical equality, as in first-order logic.
-/

@[expose] public section

namespace Cslib.Logic.MSOOverWordsWanted

open Cslib.Logic.MonadicOrder

/-- **Word model of a nonempty word.** The structure of a nonempty finite word
`w` over the alphabet `A`: the universe is the positions `Fin w.length` with
their usual order, and the unary predicate `P a` holds exactly at the positions
carrying `a`. -/
def wordModel {A : Type*} (w : List A) (h : w ≠ []) : Model A where
  Carrier := Fin w.length
  order := inferInstance
  inhabited := ⟨⟨0, Nat.pos_of_ne_zero (fun h0 => h (List.length_eq_zero_iff.mp h0))⟩⟩
  predicate := fun a => {i | w.get i = a}

/-- **Satisfaction in the empty word structure.** Evaluate an MSO formula in
the empty word structure, mirroring `Formula.realize` over the empty carrier:
atomic formulas that typecheck without model data (`eq`, `mem`) are unchanged,
while `lt` and `pred` consult the absent order and letter predicates and so
never hold; universal position quantification is vacuous and set quantifiers
range over subsets of the empty carrier. -/
def realizeEmpty {A : Type*} (mode : SetQuantification) : {n m : ℕ} →
    Formula A n m → (Fin n → Empty) → (Fin m → Set Empty) → Prop
  | _, _, .bot, _, _ => False
  | _, _, .eq x y, elem, _ => elem x = elem y
  | _, _, .lt _ _, _, _ => False
  | _, _, .pred _ _, _, _ => False
  | _, _, .mem x s, elem, sets => elem x ∈ sets s
  | _, _, .imp φ ψ, elem, sets =>
      realizeEmpty mode φ elem sets → realizeEmpty mode ψ elem sets
  | _, _, .all φ, elem, sets =>
      ∀ a : Empty, realizeEmpty mode φ (Fin.cons a elem) sets
  | _, _, .allSet φ, elem, sets =>
      ∀ s, mode.allows s → realizeEmpty mode φ elem (Fin.cons s sets)

/-- **Truth of a sentence in the empty word.** Truth of a closed MSO formula in
the empty word structure, using the specified range of monadic quantifiers. -/
def holdsEmpty {A : Type*} (φ : Sentence A) (mode : SetQuantification) : Prop :=
  realizeEmpty mode φ Fin.elim0 Fin.elim0

/-- **Satisfaction of a sentence by a word.** Satisfaction of an MSO sentence
in the word model of `w`, for every finite word: the empty word uses the empty
structure, a nonempty word its `wordModel`. -/
def wordHolds {A : Type*} (φ : Sentence A) :
    (w : List A) → (mode : SetQuantification) → Prop
  | [], mode => holdsEmpty φ mode
  | a :: as, mode => φ.holds (wordModel (a :: as) (List.cons_ne_nil a as)) mode

/-- **Languages of MSO sentences and the monadic theories of `(ℕ, <)`.** The
MSO interpretation over finite words together with the weak and full monadic
theories of `(ℕ, <)`: for each sentence the language of words satisfying it, and
the two natural-number theories with finite or arbitrary set quantification. -/
structure MSOOverWordsData (A : Type*) [Finite A] where
  /-- The language of a sentence: the finite words satisfying it. -/
  language : Sentence A → Language A
  /-- Defining property of the language: every finite word, including the empty
  word, belongs exactly when the sentence holds in its word model. -/
  mem_language : ∀ φ w, w ∈ language φ ↔ wordHolds φ w .full
  /-- WS1S: the sentences true in `(ℕ, <)` with set quantifiers ranging over
  finite sets. -/
  ws1s : Set (Sentence Empty)
  /-- Defining property of WS1S: the weak monadic theory of `(ℕ, <)`. -/
  ws1s_eq : ws1s = theoryOf (Model.pure ℕ) .weak
  /-- S1S: the sentences true in `(ℕ, <)` with set quantifiers ranging over
  arbitrary sets. -/
  s1s : Set (Sentence Empty)
  /-- Defining property of S1S: the full monadic theory of `(ℕ, <)`. -/
  s1s_eq : s1s = theoryOf (Model.pure ℕ) .full

/-- The MSO interpretation over finite words with the monadic theories of
`(ℕ, <)`: for each MSO sentence `φ` over the finite alphabet `Σ`, the language
`L(φ)` of finite words whose word model satisfies `φ`, where a word is the
structure of its positions with their order and the letter predicates `P a`, and
MSO formulas have the atomic formulas `x = y`, `x < y`, `P a x` and `x ∈ X` and
use first- and second-order quantification over positions and sets of positions.
The empty word is the empty structure, which satisfies every sentence `∀ x, ψ`
and no sentence `∃ x, ψ`, so `L(φ) ⊆ Σ*` contains the empty word exactly when
`φ` holds in the empty structure. Together with WS1S and S1S, the weak and full
monadic theories of `(ℕ, <)` with finite or arbitrary set quantification.
Source: W. Thomas, "Languages, automata, and logic", in G. Rozenberg and
A. Salomaa (eds.), Handbook of Formal Languages, vol. 3, Springer, 1997,
Sections 2.1–2.3 and 3.1; J. R. Büchi, "Weak second-order arithmetic
and finite automata", Zeitschrift für mathematische Logik und Grundlagen der
Mathematik 6:66-92, 1960. -/
public def msoOverWords {A : Type*} [Finite A] : MSOOverWordsData A where
  language φ := {w | wordHolds φ w .full}
  mem_language _ _ := Iff.rfl
  ws1s := theoryOf (Model.pure ℕ) .weak
  ws1s_eq := rfl
  s1s := theoryOf (Model.pure ℕ) .full
  s1s_eq := rfl

end Cslib.Logic.MSOOverWordsWanted
