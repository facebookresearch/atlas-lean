/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.MSOOverWords
public import Mathlib.Data.Set.Card

/-!
# The unbounding quantifier in full monadic second-order logic

Monadic second-order logic over linear orders has individual variables over the points of a
nonempty linear order and set variables over sets of points. MSO+U adds one formation rule:
for a formula $\varphi$ and a set variable $X$, $\mathsf U X\,\varphi$ is a formula, which binds
only $X$. In a model with domain $D$, under an assignment $\nu$ of the other free variables,
$\mathsf U X\,\varphi$ holds when for every natural number $n$ some finite $S \subseteq D$ with at
least $n$ elements satisfies $\varphi$ when assigned to $X$. The witness may depend on $n$, and
the unbounding quantifier ranges over finite sets only. The ordinary set quantifiers range over
all subsets in full MSO+U and over finite subsets in the weak variant WMSO+U. An MSO formula,
read as an MSO+U formula, keeps its truth; in particular the sentences of S1S and WS1S, the full
and weak monadic theories of $(\mathbb N, <)$, are exactly the pure order sentences whose MSO+U
reading holds in $(\mathbb N, <)$ with all, respectively finite, subsets as the range of set
quantifiers.

## Main definitions

* `Cslib.Logic.MSOUnbounding.Formula`, `Cslib.Logic.MSOUnbounding.Sentence` and the embedding
  `Cslib.Logic.MSOUnbounding.Formula.ofFormula` of monadic second-order formulas.
* `Cslib.Logic.MSOUnbounding.Formula.realize` and `Cslib.Logic.MSOUnbounding.Formula.holds`.
* `Cslib.Logic.MSOUnbounding.MSOUnboundingData` and `Cslib.Logic.MSOUnbounding.msoUnbounding`.

## Main statements

* `Cslib.Logic.MSOUnbounding.Formula.realize_unbounding`: the clause of the unbounding
  quantifier.
* `Cslib.Logic.MSOUnbounding.Formula.realize_ofFormula`: MSO formulas keep their satisfaction.

## Conventions

* Models, formulas and the choice between all and finite subsets are those of
  `Cslib.Logic.MonadicOrder`: a model is a nonempty linear order with an interpretation of each
  unary predicate symbol, and variables are de Bruijn indices, counted separately for points and
  for sets.
* The size of a finite set of points is its number of elements.

## References

* [M. Bojańczyk, P. Parys and S. Toruńczyk, *The MSO+U Theory of (N, <) Is
  Undecidable*][bojanczyk2016msou] (not read; unverified)
-/

public section

namespace Cslib.Logic.MSOUnbounding

open Cslib.Logic.MonadicOrder Cslib.Logic.MSOOverWordsWanted

universe u v

/-- **MSO+U formulas.** For a type $P$ of unary predicate symbols and natural numbers $n$ and
$m$, the formulas of monadic second-order logic with the unbounding quantifier that have $n$
individual variables, ranging over points, and $m$ set variables, ranging over sets of points, in
scope: falsity, equality $x = y$ and order $x < y$ of points, a unary predicate $p(x)$,
membership $x \in X$, implication, quantification $\forall x$ over points and $\forall X$ over
sets, and the unbounding quantifier $\mathsf U X\,\varphi$, which binds only the set variable
$X$. Variables are de Bruijn indices, counted separately for points and for sets. Without the
unbounding quantifier these are the formulas of monadic second-order logic over linear orders.

Source: as defined on the repository page `monadic-second-order-logic-with-the-unbounding.md` in
`graph/roadmap/Logic/model-theory/undecidable-theories/monadic-second-order-theories/`,
which credits [M. Bojańczyk, P. Parys and S. Toruńczyk, *The MSO+U Theory of (N, <) Is
Undecidable* (§1, pp. 21:1–2 (formation, semantics and the weak fragment))][bojanczyk2016msou]
(not read; unverified). -/
inductive Formula (P : Type u) : ℕ → ℕ → Type u where
  /-- Falsity. -/
  | bot {n m : ℕ} : Formula P n m
  /-- Equality of two points. -/
  | eq {n m : ℕ} (x y : Fin n) : Formula P n m
  /-- Order of two points. -/
  | lt {n m : ℕ} (x y : Fin n) : Formula P n m
  /-- A unary predicate at a point. -/
  | pred {n m : ℕ} (p : P) (x : Fin n) : Formula P n m
  /-- Membership of a point in a set variable. -/
  | mem {n m : ℕ} (x : Fin n) (s : Fin m) : Formula P n m
  /-- Implication. -/
  | imp {n m : ℕ} (φ ψ : Formula P n m) : Formula P n m
  /-- Quantification over points. -/
  | all {n m : ℕ} (φ : Formula P (n + 1) m) : Formula P n m
  /-- Quantification over sets. -/
  | allSet {n m : ℕ} (φ : Formula P n (m + 1)) : Formula P n m
  /-- The unbounding quantifier, binding a new set variable. -/
  | unbounding {n m : ℕ} (φ : Formula P n (m + 1)) : Formula P n m

/-- **MSO+U sentences.** For a type $P$ of unary predicate symbols, the MSO+U formulas with no
individual variable and no set variable in scope.

Source: as defined on the repository page `monadic-second-order-logic-with-the-unbounding.md` in
`graph/roadmap/Logic/model-theory/undecidable-theories/monadic-second-order-theories/`,
which credits [M. Bojańczyk, P. Parys and S. Toruńczyk, *The MSO+U Theory of (N, <) Is
Undecidable* (§1, pp. 21:1–2 (formation, semantics and the weak fragment))][bojanczyk2016msou]
(not read; unverified). -/
abbrev Sentence (P : Type u) := Formula P 0 0

namespace Formula

variable {P : Type u}

/-- **Monadic second-order formulas as MSO+U formulas.** For a type $P$ of unary predicate
symbols, a formula of monadic second-order logic over linear orders with $n$ individual and $m$
set variables in scope, read as the MSO+U formula with the same atomic formulas, connectives and
quantifiers and no unbounding quantifier.

Source: as defined on the repository page `monadic-second-order-logic-with-the-unbounding.md` in
`graph/roadmap/Logic/model-theory/undecidable-theories/monadic-second-order-theories/`,
which credits [M. Bojańczyk, P. Parys and S. Toruńczyk, *The MSO+U Theory of (N, <) Is
Undecidable* (§1, pp. 21:1–2 (formation, semantics and the weak fragment))][bojanczyk2016msou]
(not read; unverified). -/
def ofFormula : {n m : ℕ} → MonadicOrder.Formula P n m → Formula P n m
  | _, _, .bot => .bot
  | _, _, .eq x y => .eq x y
  | _, _, .lt x y => .lt x y
  | _, _, .pred p x => .pred p x
  | _, _, .mem x s => .mem x s
  | _, _, .imp φ ψ => .imp (ofFormula φ) (ofFormula ψ)
  | _, _, .all φ => .all (ofFormula φ)
  | _, _, .allSet φ => .allSet (ofFormula φ)

/-- **Satisfaction of MSO+U formulas.** Let $M$ be a model, a nonempty linear order with domain
$D$ and an interpretation of each unary predicate symbol, choose whether ordinary set quantifiers
range over all subsets of $D$ (full MSO+U) or only over its finite subsets (the weak variant
WMSO+U), and let $\nu$ assign points to the individual variables and sets of points to the set
variables. Atomic formulas, implication and the two ordinary quantifiers have their meaning in
monadic second-order logic, and

$$
M,\nu\models\mathsf U X\,\varphi
\quad\Longleftrightarrow\quad
\forall n\in\mathbb N\;\exists S\subseteq D\;\bigl(S\text{ is finite}\ \land\ |S|\ge n\ \land\
M,\nu[X:=S]\models\varphi\bigr).
$$

The witness may depend on $n$, and the unbounding quantifier ranges over finite sets in both
variants.

Source: as defined on the repository page `monadic-second-order-logic-with-the-unbounding.md` in
`graph/roadmap/Logic/model-theory/undecidable-theories/monadic-second-order-theories/`,
which credits [M. Bojańczyk, P. Parys and S. Toruńczyk, *The MSO+U Theory of (N, <) Is
Undecidable* (§1, pp. 21:1–2 (formation, semantics and the weak fragment))][bojanczyk2016msou]
(not read; unverified). -/
@[expose] def realize (M : Model.{u, v} P) (mode : SetQuantification) :
    {n m : ℕ} → Formula P n m → (Fin n → M.Carrier) → (Fin m → Set M.Carrier) → Prop
  | _, _, .bot, _, _ => False
  | _, _, .eq x y, elem, _ => elem x = elem y
  | _, _, .lt x y, elem, _ => M.order.lt (elem x) (elem y)
  | _, _, .pred p x, elem, _ => elem x ∈ M.predicate p
  | _, _, .mem x s, elem, sets => elem x ∈ sets s
  | _, _, .imp φ ψ, elem, sets => φ.realize M mode elem sets → ψ.realize M mode elem sets
  | _, _, .all φ, elem, sets => ∀ a, φ.realize M mode (Fin.cons a elem) sets
  | _, _, .allSet φ, elem, sets => ∀ s, mode.allows s → φ.realize M mode elem (Fin.cons s sets)
  | _, _, .unbounding φ, elem, sets =>
      ∀ k : ℕ, ∃ S : Set M.Carrier, S.Finite ∧ k ≤ S.ncard ∧ φ.realize M mode elem (Fin.cons S sets)

/-- **Truth of MSO+U sentences.** An MSO+U sentence holds in a model $M$, a nonempty linear order
on a domain $D$ with, for each predicate symbol $p$, a unary predicate $P_p \subseteq D$, with
ordinary set quantifiers ranging over all subsets or only over the finite subsets of $D$, when it
is satisfied under the empty assignments, since it has no free variables.

Source: as defined on the repository page `monadic-second-order-logic-with-the-unbounding.md` in
`graph/roadmap/Logic/model-theory/undecidable-theories/monadic-second-order-theories/`,
which credits [M. Bojańczyk, P. Parys and S. Toruńczyk, *The MSO+U Theory of (N, <) Is
Undecidable* (§1, pp. 21:1–2 (formation, semantics and the weak fragment))][bojanczyk2016msou]
(not read; unverified). -/
@[expose] def holds (φ : Sentence P) (M : Model.{u, v} P) (mode : SetQuantification) :
    Prop :=
  φ.realize M mode Fin.elim0 Fin.elim0

variable (M : Model.{u, v} P) (mode : SetQuantification) {n m : ℕ}
  (elem : Fin n → M.Carrier) (sets : Fin m → Set M.Carrier)

/-- **Satisfaction clause of the unbounding quantifier.** In MSO+U, a formula $\mathsf U X\,\varphi$
is satisfied in a model $M$, a nonempty linear order on a domain $D$ with a unary predicate
$P_p \subseteq D$ for each predicate symbol $p$, under an assignment $\nu$ and with either range of
ordinary set quantifiers, exactly when for every natural number $k$ some finite $S \subseteq D$
with at least $k$ elements satisfies $\varphi$ under $\nu[X := S]$, where $X$ is the newest set
variable; the witness may depend on $k$.

Source: [M. Bojańczyk, P. Parys and S. Toruńczyk, *The MSO+U Theory of (N, <) Is
Undecidable* (§1, pp. 21:1–2 (formation, semantics and the weak fragment))][bojanczyk2016msou]
(not read; unverified). -/
@[simp] theorem realize_unbounding (φ : Formula P n (m + 1)) :
    (unbounding φ).realize M mode elem sets ↔
      ∀ k : ℕ, ∃ S : Set M.Carrier, S.Finite ∧ k ≤ S.ncard ∧
        φ.realize M mode elem (Fin.cons S sets) := by
  simp only [realize]

/-- **Monadic second-order formulas keep their satisfaction.** In every model $M$, with either
range of set quantifiers and under every assignment, a formula of monadic second-order logic
over linear orders is satisfied exactly when its reading as an MSO+U formula is.

Source: derived here. -/
theorem realize_ofFormula (φ : MonadicOrder.Formula P n m) :
    (ofFormula φ).realize M mode elem sets ↔ φ.realize M mode elem sets := by
  induction φ with
  | bot => simp only [ofFormula, realize, MonadicOrder.Formula.realize]
  | eq x y => simp only [ofFormula, realize, MonadicOrder.Formula.realize]
  | lt x y => simp only [ofFormula, realize, MonadicOrder.Formula.realize]
  | pred p x => simp only [ofFormula, realize, MonadicOrder.Formula.realize]
  | mem x s => simp only [ofFormula, realize, MonadicOrder.Formula.realize]
  | imp φ ψ ihφ ihψ => simp only [ofFormula, realize, MonadicOrder.Formula.realize, ihφ, ihψ]
  | all φ ih => simp only [ofFormula, realize, MonadicOrder.Formula.realize, ih]
  | allSet φ ih => simp only [ofFormula, realize, MonadicOrder.Formula.realize, ih]

/-- **Monadic second-order sentences keep their truth.** In every model $M$, with either range
of set quantifiers, a sentence of monadic second-order logic over linear orders holds exactly
when its reading as an MSO+U sentence holds.

Source: derived here. -/
theorem holds_ofFormula (φ : MonadicOrder.Sentence P) :
    (ofFormula φ).holds M mode ↔ φ.holds M mode :=
  realize_ofFormula M mode Fin.elim0 Fin.elim0 φ

end Formula

/-- **MSO+U data.** For a finite alphabet $A$: the truth of MSO+U sentences over $A$ in models,
nonempty linear orders with an interpretation of each letter, with ordinary set quantifiers over
all subsets or only over finite subsets; the clause of the unbounding quantifier, which ranges
over finite sets of every size; and the extension of monadic second-order logic, under which an
S1S or WS1S sentence, a pure order sentence of the full or weak monadic theory of
$(\mathbb N, <)$, is exactly one whose reading as an MSO+U sentence holds in $(\mathbb N, <)$
with all, respectively finite, subsets as the range of set quantifiers. The encoding of the
extension through S1S and WS1S is introduced here.

Source: as defined on the repository page `monadic-second-order-logic-with-the-unbounding.md` in
`graph/roadmap/Logic/model-theory/undecidable-theories/monadic-second-order-theories/`,
which credits [M. Bojańczyk, P. Parys and S. Toruńczyk, *The MSO+U Theory of (N, <) Is
Undecidable* (§1, pp. 21:1–2 (formation, semantics and the weak fragment))][bojanczyk2016msou]
(not read; unverified). -/
structure MSOUnboundingData (A : Type u) [Finite A] where
  /-- The truth of an MSO+U sentence in a model, with the chosen range of set quantifiers. -/
  holds : Sentence A → Model.{u, v} A → SetQuantification → Prop
  /-- Defining property of truth: satisfaction under the empty assignments. -/
  holds_iff : ∀ φ M mode, holds φ M mode ↔ φ.holds M mode
  /-- The unbounding quantifier: for each $k$ a finite witness of size at least $k$, possibly
  depending on $k$, under either range of set quantifiers. -/
  realize_unbounding : ∀ (M : Model.{u, v} A) mode {n m : ℕ} (φ : Formula A n (m + 1))
    (elem : Fin n → M.Carrier) (sets : Fin m → Set M.Carrier),
    (Formula.unbounding φ).realize M mode elem sets ↔
      ∀ k : ℕ, ∃ S : Set M.Carrier, S.Finite ∧ k ≤ S.ncard ∧
        φ.realize M mode elem (Fin.cons S sets)
  /-- Full set quantifiers extend S1S: an order sentence lies in the full monadic theory of
  $(\mathbb N, <)$ exactly when its MSO+U reading holds there with all subsets. -/
  s1s_iff : ∀ φ : MonadicOrder.Sentence Empty,
    φ ∈ (msoOverWords (A := A)).s1s ↔ (Formula.ofFormula φ).holds (Model.pure ℕ) .full
  /-- Weak set quantifiers extend WS1S: an order sentence lies in the weak monadic theory of
  $(\mathbb N, <)$ exactly when its MSO+U reading holds there with finite subsets. -/
  ws1s_iff : ∀ φ : MonadicOrder.Sentence Empty,
    φ ∈ (msoOverWords (A := A)).ws1s ↔ (Formula.ofFormula φ).holds (Model.pure ℕ) .weak

/-- **The unbounding quantifier in full monadic second-order logic.** For a finite alphabet
$A$, MSO+U adds to monadic second-order logic one formation rule: for a formula $\varphi$ and a set
variable $X$, $\mathsf U X\,\varphi$ is a formula, which binds only $X$. Here monadic second-order
logic is over linear orders: a model $M$ is a nonempty linear order on a domain $D$ with, for each
letter $a \in A$, a unary predicate $P_a \subseteq D$, and formulas are built from $x = y$, $x < y$,
$P_a(x)$ and $x \in X$ with falsity, implication and quantifiers over points and over sets. In such
a model $M$, under an assignment $\nu$ of the other free variables,

$$
M,\nu\models\mathsf U X\,\varphi
\quad\Longleftrightarrow\quad
\forall n\in\mathbb N\;\exists S\subseteq D\;\bigl(S\text{ is finite}\ \land\ |S|\ge n\ \land\
M,\nu[X:=S]\models\varphi\bigr),
$$

where the witness may depend on $n$, so a single infinite witness does not meet the definition.
Ordinary set quantifiers range over all subsets of $D$ in full MSO+U and over its finite subsets in
the weak variant WMSO+U. Its last two components tie MSO+U to monadic second-order logic over
$(\mathbb N, <)$: a pure order sentence belongs to S1S, respectively WS1S, the full or weak monadic
theory of $(\mathbb N, <)$, exactly when its reading as an MSO+U sentence holds in $(\mathbb N, <)$
in full MSO+U, respectively in WMSO+U. The encoding of the extension through S1S and WS1S is
introduced here.

Source: as defined on the repository page `monadic-second-order-logic-with-the-unbounding.md` in
`graph/roadmap/Logic/model-theory/undecidable-theories/monadic-second-order-theories/`,
which credits [M. Bojańczyk, P. Parys and S. Toruńczyk, *The MSO+U Theory of (N, <) Is
Undecidable* (§1, pp. 21:1–2 (formation, semantics and the weak fragment))][bojanczyk2016msou]
(not read; unverified). -/
def msoUnbounding {A : Type u} [Finite A] : MSOUnboundingData.{u, v} A where
  holds φ M mode := φ.holds M mode
  holds_iff _ _ _ := Iff.rfl
  realize_unbounding M mode _ _ φ elem sets := Formula.realize_unbounding M mode elem sets φ
  s1s_iff φ := by
    rw [(msoOverWords (A := A)).s1s_eq, Formula.holds_ofFormula]
    rfl
  ws1s_iff φ := by
    rw [(msoOverWords (A := A)).ws1s_eq, Formula.holds_ofFormula]
    rfl

end Cslib.Logic.MSOUnbounding
