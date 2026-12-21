/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.PDL.FischerLadnerClosure
public import Mathlib.Data.List.Dedup

/-!
# Bounded model search for propositional dynamic logic

This file defines computable bounded finite-model search procedures `satSearch` and `validSearch`
for propositional dynamic logic (PDL) over natural-number atomic proposition names and
natural-number atomic program names, kept in two distinct sorts.

Given a formula $\varphi$, the procedure computes the world bound
$B = 2^{|\operatorname{FL}(\varphi)|}$ from `Cslib.PDL.fischerLadnerClosure`, collects the
deduplicated lists of proposition and atomic program names occurring anywhere in $\varphi$
(including inside tests and iterations), and for each $n$ from $1$ through $B$ enumerates every
assignment of an $n$-bit truth vector to each collected proposition and an $n \times n$ Boolean
matrix to each collected atomic program, interpreting all other symbols as empty. Each formula is
evaluated as an $n$-bit truth vector and each program as an $n \times n$ Boolean matrix by mutual
recursion on syntax, with iteration computed as the Boolean union of the identity matrix and
powers $1$ through $n - 1$ of the body matrix.

## Main definitions

* `Cslib.PDL.satSearch`: bounded finite-model satisfiability search up to
  $2^{|\operatorname{FL}(\varphi)|}$ worlds.
* `Cslib.PDL.validSearch`: bounded finite-model validity search, defined as the Boolean negation
  of `satSearch` applied to $\varphi \to \bot$.

## Implementation notes

Auxiliary definitions live in `Cslib.PDL.BoundedModelSearch` as exposed computable functions so
that downstream correctness proofs can unfold them directly. Inside
`BoundedModelSearch.searchBound`, a local computable `DecidableEq` binding (built from
`BoundedModelSearch.decEqFormula` and `BoundedModelSearch.decEqProgram`) supplies the decidable
equality needed by `fischerLadnerClosure` without introducing a global instance outside
`CSLibExt.Logics.PDL.Basic`.
Assignment enumeration is implemented by short-circuiting structural recursion over `Fin` and
`List ℕ` so that `satSearch` returns `true` as soon as a satisfying assignment is found.

## References

* [A. Platzer, *Lecture Notes on Theory of Dynamic Logic* (Theorem 4,
  p. L25.4)][platzer2010dltheo]
* [D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic* (§5.2, pp. 167–168;
  §6.2, Theorem 6.5 and its decidability corollary, pp. 198–199; §8.1,
  p. 211)][harel2000dynamic] (not read; unverified)
-/

@[expose] public section

namespace Cslib
namespace PDL

namespace BoundedModelSearch

mutual

-- Computable decidable equality for PDL formulas.
@[nolint docBlame]
def decEqFormula {Atom Label : Type*} [DecidableEq Atom] [DecidableEq Label] :
    (φ ψ : Formula Atom Label) → Decidable (φ = ψ)
  | .atom a, .atom b =>
      if h : a = b then isTrue (congrArg Formula.atom h)
      else isFalse (fun heq => h (Formula.atom.inj heq))
  | .bot, .bot => isTrue rfl
  | .imp φ₁ ψ₁, .imp φ₂ ψ₂ =>
      match decEqFormula φ₁ φ₂, decEqFormula ψ₁ ψ₂ with
      | isTrue h₁, isTrue h₂ => isTrue (by rw [h₁, h₂])
      | isFalse h₁, _ => isFalse (fun heq => h₁ (Formula.imp.inj heq).1)
      | _, isFalse h₂ => isFalse (fun heq => h₂ (Formula.imp.inj heq).2)
  | .box α₁ φ₁, .box α₂ φ₂ =>
      match decEqProgram α₁ α₂, decEqFormula φ₁ φ₂ with
      | isTrue h₁, isTrue h₂ => isTrue (by rw [h₁, h₂])
      | isFalse h₁, _ => isFalse (fun heq => h₁ (Formula.box.inj heq).1)
      | _, isFalse h₂ => isFalse (fun heq => h₂ (Formula.box.inj heq).2)
  | .atom _, .bot | .atom _, .imp _ _ | .atom _, .box _ _
  | .bot, .atom _ | .bot, .imp _ _ | .bot, .box _ _
  | .imp _ _, .atom _ | .imp _ _, .bot | .imp _ _, .box _ _
  | .box _ _, .atom _ | .box _ _, .bot | .box _ _, .imp _ _ =>
      isFalse (fun h => by cases h)

-- Computable decidable equality for PDL programs.
@[nolint docBlame]
def decEqProgram {Atom Label : Type*} [DecidableEq Atom] [DecidableEq Label] :
    (α β : Program Atom Label) → Decidable (α = β)
  | .atomic a, .atomic b =>
      if h : a = b then isTrue (congrArg Program.atomic h)
      else isFalse (fun heq => h (Program.atomic.inj heq))
  | .seq α₁ β₁, .seq α₂ β₂ =>
      match decEqProgram α₁ α₂, decEqProgram β₁ β₂ with
      | isTrue h₁, isTrue h₂ => isTrue (by rw [h₁, h₂])
      | isFalse h₁, _ => isFalse (fun heq => h₁ (Program.seq.inj heq).1)
      | _, isFalse h₂ => isFalse (fun heq => h₂ (Program.seq.inj heq).2)
  | .choice α₁ β₁, .choice α₂ β₂ =>
      match decEqProgram α₁ α₂, decEqProgram β₁ β₂ with
      | isTrue h₁, isTrue h₂ => isTrue (by rw [h₁, h₂])
      | isFalse h₁, _ => isFalse (fun heq => h₁ (Program.choice.inj heq).1)
      | _, isFalse h₂ => isFalse (fun heq => h₂ (Program.choice.inj heq).2)
  | .star α₁, .star α₂ =>
      match decEqProgram α₁ α₂ with
      | isTrue h => isTrue (congrArg Program.star h)
      | isFalse h => isFalse (fun heq => h (Program.star.inj heq))
  | .test φ₁, .test φ₂ =>
      match decEqFormula φ₁ φ₂ with
      | isTrue h => isTrue (congrArg Program.test h)
      | isFalse h => isFalse (fun heq => h (Program.test.inj heq))
  | .atomic _, .seq _ _ | .atomic _, .choice _ _ | .atomic _, .star _ | .atomic _, .test _
  | .seq _ _, .atomic _ | .seq _ _, .choice _ _ | .seq _ _, .star _ | .seq _ _, .test _
  | .choice _ _, .atomic _ | .choice _ _, .seq _ _ | .choice _ _, .star _ | .choice _ _, .test _
  | .star _, .atomic _ | .star _, .seq _ _ | .star _, .choice _ _ | .star _, .test _
  | .test _, .atomic _ | .test _, .seq _ _ | .test _, .choice _ _ | .test _, .star _ =>
      isFalse (fun h => by cases h)

end

mutual

-- Raw list of atomic proposition names occurring anywhere in a formula.
@[nolint docBlame]
def formulaAtomsRaw {Atom Label : Type*} : Formula Atom Label → List Atom
  | .atom a => [a]
  | .bot => []
  | .imp φ ψ => formulaAtomsRaw φ ++ formulaAtomsRaw ψ
  | .box α φ => programAtomsRaw α ++ formulaAtomsRaw φ

-- Raw list of atomic proposition names occurring anywhere in a program.
@[nolint docBlame]
def programAtomsRaw {Atom Label : Type*} : Program Atom Label → List Atom
  | .atomic _ => []
  | .seq α β => programAtomsRaw α ++ programAtomsRaw β
  | .choice α β => programAtomsRaw α ++ programAtomsRaw β
  | .star α => programAtomsRaw α
  | .test φ => formulaAtomsRaw φ

end

mutual

-- Raw list of atomic program names occurring anywhere in a formula.
@[nolint docBlame]
def formulaLabelsRaw {Atom Label : Type*} : Formula Atom Label → List Label
  | .atom _ => []
  | .bot => []
  | .imp φ ψ => formulaLabelsRaw φ ++ formulaLabelsRaw ψ
  | .box α φ => programLabelsRaw α ++ formulaLabelsRaw φ

-- Raw list of atomic program names occurring anywhere in a program.
@[nolint docBlame]
def programLabelsRaw {Atom Label : Type*} : Program Atom Label → List Label
  | .atomic a => [a]
  | .seq α β => programLabelsRaw α ++ programLabelsRaw β
  | .choice α β => programLabelsRaw α ++ programLabelsRaw β
  | .star α => programLabelsRaw α
  | .test φ => formulaLabelsRaw φ

end

-- Deduplicated list of atomic proposition names occurring anywhere in `φ`.
@[nolint docBlame]
def formulaAtoms (φ : Formula ℕ ℕ) : List ℕ :=
  (formulaAtomsRaw φ).dedup

-- Deduplicated list of atomic program names occurring anywhere in `φ`.
@[nolint docBlame]
def formulaLabels (φ : Formula ℕ ℕ) : List ℕ :=
  (formulaLabelsRaw φ).dedup

-- The small-model world bound `2 ^ |FL(φ)|`.
@[nolint docBlame]
def searchBound (φ : Formula ℕ ℕ) : ℕ :=
  letI : DecidableEq (Formula ℕ ℕ) := decEqFormula
  2 ^ ((fischerLadnerClosure (Atom := ℕ) (Label := ℕ)).1 φ).card

-- The `n`-by-`n` Boolean identity matrix.
@[nolint docBlame]
def boolMatId (n : ℕ) : Fin n → Fin n → Bool :=
  fun i j => decide (i = j)

-- Entrywise Boolean disjunction of two `n`-by-`n` Boolean matrices.
@[nolint docBlame]
def boolMatUnion {n : ℕ} (m₁ m₂ : Fin n → Fin n → Bool) : Fin n → Fin n → Bool :=
  fun i j => m₁ i j || m₂ i j

-- Boolean matrix composition in execution order: `(i, j)` holds when some `k` has
-- `m₁ i k = true` and `m₂ k j = true`.
@[nolint docBlame]
def boolMatComp {n : ℕ} (m₁ m₂ : Fin n → Fin n → Bool) : Fin n → Fin n → Bool :=
  fun i j => (List.finRange n).any fun k => m₁ i k && m₂ k j

-- The `k`-th Boolean power of an `n`-by-`n` Boolean matrix, with `0`-th power the identity.
@[nolint docBlame]
def boolMatPow {n : ℕ} (m : Fin n → Fin n → Bool) : ℕ → Fin n → Fin n → Bool
  | 0 => boolMatId n
  | k + 1 => boolMatComp m (boolMatPow m k)

-- Boolean union of the identity and powers `1` through `k` of `m`.
@[nolint docBlame]
def boolMatStarAux {n : ℕ} (m : Fin n → Fin n → Bool) : ℕ → Fin n → Fin n → Bool
  | 0 => boolMatId n
  | k + 1 => boolMatUnion (boolMatStarAux m k) (boolMatPow m (k + 1))

-- Boolean union of the identity and powers `1` through `n - 1` of an `n`-by-`n` Boolean matrix.
@[nolint docBlame]
def boolMatStar {n : ℕ} (m : Fin n → Fin n → Bool) : Fin n → Fin n → Bool :=
  boolMatStarAux m (n - 1)

mutual

-- Evaluate a PDL formula as an `n`-bit truth vector on worlds `0, ..., n - 1`.
@[nolint docBlame]
def evalFormula {n : ℕ} (val : ℕ → Fin n → Bool) (rel : ℕ → Fin n → Fin n → Bool) :
    Formula ℕ ℕ → Fin n → Bool
  | .atom a => val a
  | .bot => fun _ => false
  | .imp φ ψ => fun w => !(evalFormula val rel φ w) || evalFormula val rel ψ w
  | .box α φ =>
      let m := evalProgram val rel α
      let v := evalFormula val rel φ
      fun w => (List.finRange n).all fun u => !(m w u) || v u

-- Evaluate a PDL program as an `n`-by-`n` Boolean matrix on worlds `0, ..., n - 1`.
@[nolint docBlame]
def evalProgram {n : ℕ} (val : ℕ → Fin n → Bool) (rel : ℕ → Fin n → Fin n → Bool) :
    Program ℕ ℕ → Fin n → Fin n → Bool
  | .atomic a => rel a
  | .seq α β => boolMatComp (evalProgram val rel α) (evalProgram val rel β)
  | .choice α β => boolMatUnion (evalProgram val rel α) (evalProgram val rel β)
  | .star α => boolMatStar (evalProgram val rel α)
  | .test φ =>
      let v := evalFormula val rel φ
      fun w u => if w = u then v w else false

end

-- Short-circuiting search over all `k`-bit truth vectors `Fin k → Bool`.
@[nolint docBlame]
def existsFinBool : (k : ℕ) → ((Fin k → Bool) → Bool) → Bool
  | 0, P => P Fin.elim0
  | k + 1, P =>
      existsFinBool k (fun f => P (Fin.cons false f)) ||
      existsFinBool k (fun f => P (Fin.cons true f))

-- Short-circuiting search over all `k`-by-`n` Boolean matrices `Fin k → Fin n → Bool`.
@[nolint docBlame]
def existsFinMat (n : ℕ) : (k : ℕ) → ((Fin k → Fin n → Bool) → Bool) → Bool
  | 0, P => P Fin.elim0
  | k + 1, P =>
      existsFinBool n fun row =>
        existsFinMat n k fun rows => P (Fin.cons row rows)

-- Short-circuiting search assigning an `n`-bit truth vector to each proposition name in the list,
-- leaving all other proposition names at their initial assignment.
@[nolint docBlame]
def existsValAssign (n : ℕ) :
    List ℕ → (ℕ → Fin n → Bool) → ((ℕ → Fin n → Bool) → Bool) → Bool
  | [], val, P => P val
  | a :: as, val, P =>
      existsFinBool n fun v =>
        existsValAssign n as (fun p => if p = a then v else val p) P

-- Short-circuiting search assigning an `n`-by-`n` Boolean matrix to each atomic program name in
-- the list, leaving all other atomic program names at their initial assignment.
@[nolint docBlame]
def existsRelAssign (n : ℕ) :
    List ℕ → (ℕ → Fin n → Fin n → Bool) → ((ℕ → Fin n → Fin n → Bool) → Bool) → Bool
  | [], rel, P => P rel
  | a :: as, rel, P =>
      existsFinMat n n fun m =>
        existsRelAssign n as (fun b => if b = a then m else rel b) P

-- Search all assignments to `atoms` and `labels` on `n` worlds `0, ..., n - 1`, interpreting all
-- other symbols as empty, and return `true` as soon as some world satisfies `φ`.
@[nolint docBlame]
def satSearchAt (atoms labels : List ℕ) (φ : Formula ℕ ℕ) (n : ℕ) : Bool :=
  existsValAssign n atoms (fun _ _ => false) fun val =>
    existsRelAssign n labels (fun _ _ _ => false) fun rel =>
      let v := evalFormula val rel φ
      (List.finRange n).any v

end BoundedModelSearch

/-- **Bounded satisfiability model search for PDL.** Let $\varphi$ be a propositional dynamic logic
formula whose atomic propositions and atomic programs are named by natural numbers in two distinct
sorts. Let $B = 2^{|\operatorname{FL}(\varphi)|}$, where $\operatorname{FL}(\varphi)$ is the
Fischer–Ladner closure of $\varphi$, and collect the finite sets of proposition names and atomic
program names occurring anywhere in $\varphi$ (including inside tests and iterations).

To compute $\operatorname{satSearch}(\varphi)$, the procedure searches each world count
$n \in \{1, \dots, B\}$ on the worlds $0, \dots, n - 1$:

1. It enumerates every assignment of an $n$-bit truth vector to each collected atomic proposition
   and an $n \times n$ Boolean matrix to each collected atomic program, interpreting every symbol
   outside the collected sets as empty (all-false vector or all-false matrix).
2. For each assignment, it evaluates $\varphi$ as an $n$-bit vector and each subprogram as an
   $n \times n$ Boolean matrix by mutual recursion on the syntax: an atomic proposition evaluates
   to its assigned vector, an atomic program to its assigned matrix, falsity $\bot$ to the
   all-false vector, implication $\psi \to \chi$ to pointwise Boolean implication, and a box
   $[\alpha]\psi$ at world $w$ to the conjunction of the bits of $\psi$ over all worlds $u$ with
   $(w, u)$ true in the matrix of $\alpha$ (which is `true` when $w$ has no successors). Program
   choice $\alpha \cup \beta$ evaluates to entrywise disjunction, sequence $\alpha ; \beta$ to
   Boolean matrix composition in execution order (first $\alpha$, then $\beta$), a test $\theta?$
   to the diagonal matrix of the guard vector of $\theta$, and iteration $\alpha^*$ to the Boolean
   union of the $n \times n$ identity matrix and powers $1$ through $n - 1$ of the matrix of
   $\alpha$ (for $n = 1$, this is the $1 \times 1$ identity matrix).
3. It returns `true` as soon as some assignment for some $n \in \{1, \dots, B\}$ produces a vector
   with a `true` bit, and returns `false` if the finite enumeration is exhausted.

Source: bounded finite-model enumeration with state bound $2^{|\operatorname{FL}(\varphi)|}$
follows [A. Platzer, *Lecture Notes on Theory of Dynamic Logic* (Theorem 4,
p. L25.4)][platzer2010dltheo]; also credited to [D. Harel, D. Kozen and J. Tiuryn,
*Dynamic Logic* (§5.2, pp. 167–168; §6.2, Theorem 6.5 and its decidability corollary,
pp. 198–199; §8.1, p. 211)][harel2000dynamic] (not read; unverified). The explicit representation
over natural-number names, collected symbol lists, Boolean vector and matrix evaluation, and
recursive short-circuiting search is introduced here. -/
def satSearch (φ : Formula ℕ ℕ) : Bool :=
  (List.range' 1 (BoundedModelSearch.searchBound φ)).any
    (BoundedModelSearch.satSearchAt
      (BoundedModelSearch.formulaAtoms φ)
      (BoundedModelSearch.formulaLabels φ) φ)

/-- **Bounded validity model search for PDL.** Let $\varphi$ be a propositional dynamic logic
formula whose atomic propositions and atomic programs are named by natural numbers in two distinct
sorts. Then $\operatorname{validSearch}(\varphi)$ is the Boolean negation of
$\operatorname{satSearch}(\varphi \to \bot)$, where $\varphi \to \bot$ represents the negation
$\neg \varphi$ and $\operatorname{satSearch}$ is the bounded finite-model satisfiability search up
to $2^{|\operatorname{FL}(\varphi \to \bot)|}$ worlds.

Source: introduced here as the Boolean negation of the bounded satisfiability search on
$\varphi \to \bot$; bounded finite-model enumeration for PDL follows
[A. Platzer, *Lecture Notes on Theory of Dynamic Logic* (Theorem 4,
p. L25.4)][platzer2010dltheo], and is also credited to [D. Harel, D. Kozen and J. Tiuryn,
*Dynamic Logic* (§5.2, pp. 167–168; §6.2, Theorem 6.5 and its decidability corollary,
pp. 198–199; §8.1, p. 211)][harel2000dynamic] (not read; unverified). -/
def validSearch (φ : Formula ℕ ℕ) : Bool :=
  !satSearch (.imp φ .bot)

end PDL
end Cslib
