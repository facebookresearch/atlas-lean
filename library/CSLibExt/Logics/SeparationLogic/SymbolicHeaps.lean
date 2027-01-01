/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finmap

/-!
# Symbolic heaps with list segments

Symbolic heaps describe the shape of a heap of linked cells: equations and disequations between
pointer expressions, together with a separating conjunction of points-to formulas and list
segments. This module gives their syntax, their semantics on states made of a stack and a finite
heap, and the validity of entailments between them.

## Conventions

A value is an element of `Option L`: an l-value `some l`, or $\mathit{nil}$, written `none`.
A heap is a `Finmap` from `L` to values; $\ast$ splits it with `Finmap.Disjoint` and `∪`.
Pure and spatial formulas are lists, read as conjunctions and separating conjunctions, with the
empty spatial list for $\mathrm{emp}$. The fresh variable of $\mathrm{ls}^{n+1}$ ranges over values.

## References

* J. Berdine, C. Calcagno and P. W. O'Hearn, "A decidable fragment of separation logic",
  *FSTTCS 2004*, LNCS 3328, Springer, 2004, pp. 97–109; extended version, Section 2 and Table 1
  (not read; unverified)
-/

@[expose] public section

namespace Cslib.Logic.SeparationLogic.SymbolicHeaps

/-- **Expressions.** An expression is $\mathit{nil}$ or a variable: $E ::= \mathit{nil} \mid x$.

Source: J. Berdine, C. Calcagno and P. W. O'Hearn, "A decidable fragment of separation logic",
*FSTTCS 2004*, LNCS 3328, Springer, 2004, pp. 97–109; extended version, Section 2 and Table 1
(not read; unverified). -/
inductive Expr (V : Type*) where
  /-- The constant $\mathit{nil}$. -/
  | nil
  /-- A variable $x$. -/
  | var (x : V)

/-- **Atomic pure formulas.** An atomic pure formula is an equation $E = E'$ or a disequation
$E \ne E'$ between expressions.

Source: J. Berdine, C. Calcagno and P. W. O'Hearn, "A decidable fragment of separation logic",
*FSTTCS 2004*, LNCS 3328, Springer, 2004, pp. 97–109; extended version, Section 2 and Table 1
(not read; unverified). -/
inductive PureAtom (V : Type*) where
  /-- The equation $E = E'$. -/
  | eq (E E' : Expr V)
  /-- The disequation $E \ne E'$. -/
  | ne (E E' : Expr V)

/-- **Simple spatial formulas.** A simple spatial formula is a points-to formula $E \mapsto E'$ or
a list segment $\mathrm{ls}(E, E')$, for expressions $E$ and $E'$.

Source: J. Berdine, C. Calcagno and P. W. O'Hearn, "A decidable fragment of separation logic",
*FSTTCS 2004*, LNCS 3328, Springer, 2004, pp. 97–109; extended version, Section 2 and Table 1
(not read; unverified). -/
inductive SpatialAtom (V : Type*) where
  /-- The points-to formula $E \mapsto E'$. -/
  | pointsTo (E E' : Expr V)
  /-- The list segment $\mathrm{ls}(E, E')$. -/
  | ls (E E' : Expr V)

/-- **Symbolic heaps.** A pure formula $\Pi$ is a conjunction of equations and disequations, a
spatial formula $\Sigma$ is a separating conjunction of simple spatial formulas, with
$\mathrm{emp}$ the empty one, and a symbolic heap is a pair $\Pi \mid \Sigma$.

Source: J. Berdine, C. Calcagno and P. W. O'Hearn, "A decidable fragment of separation logic",
*FSTTCS 2004*, LNCS 3328, Springer, 2004, pp. 97–109; extended version, Section 2 and Table 1
(not read; unverified). -/
structure SymbolicHeap (V : Type*) where
  /-- The pure part $\Pi$, the conjunction of these equations and disequations. -/
  pure : List (PureAtom V)
  /-- The spatial part $\Sigma$, the separating conjunction of these simple spatial formulas. -/
  spatial : List (SpatialAtom V)

/-- **Stacks.** A stack maps every variable to a value, where a value is an l-value or
$\mathit{nil}$, and $\mathit{nil}$ is not an l-value.

Source: J. Berdine, C. Calcagno and P. W. O'Hearn, "A decidable fragment of separation logic",
*FSTTCS 2004*, LNCS 3328, Springer, 2004, pp. 97–109; extended version, Section 2 and Table 1
(not read; unverified). -/
abbrev Stack (V L : Type*) := V → Option L

/-- **Heaps.** A heap is a finite partial function from l-values to values, where a value is an
l-value or $\mathit{nil}$, and $\mathit{nil}$ is not an l-value.

Source: J. Berdine, C. Calcagno and P. W. O'Hearn, "A decidable fragment of separation logic",
*FSTTCS 2004*, LNCS 3328, Springer, 2004, pp. 97–109; extended version, Section 2 and Table 1
(not read; unverified). -/
abbrev Heap (L : Type*) := Finmap (fun _ : L => Option L)

/-- **Value of an expression.** In a stack $s$, the value of $\mathit{nil}$ is $\mathit{nil}$ and
the value of a variable $x$ is $s(x)$.

Source: J. Berdine, C. Calcagno and P. W. O'Hearn, "A decidable fragment of separation logic",
*FSTTCS 2004*, LNCS 3328, Springer, 2004, pp. 97–109; extended version, Section 2 and Table 1
(not read; unverified). -/
def Expr.eval {V L : Type*} (s : Stack V L) : Expr V → Option L
  | .nil => none
  | .var x => s x

variable {V L : Type*} [DecidableEq L]

/-- **The list segments $\mathrm{ls}^n$.** For values $a$ and $b$ and a heap $h$,
$\mathrm{ls}^0(a, b)$ holds in $h$ when $a = b$ and $h$ is empty, and $\mathrm{ls}^{n+1}(a, b)$
holds in $h$ when $a \ne b$ and, for some value $v$, the heap $h$ splits into disjoint parts $h_1$
and $h_2$ such that $h_1$ is the single cell at $a$ holding $v$ and $\mathrm{ls}^n(v, b)$ holds in
$h_2$.

Source: J. Berdine, C. Calcagno and P. W. O'Hearn, "A decidable fragment of separation logic",
*FSTTCS 2004*, LNCS 3328, Springer, 2004, pp. 97–109; extended version, Section 2 and Table 1
(not read; unverified). -/
def lsN : ℕ → Option L → Option L → Heap L → Prop
  | 0, a, b, h => a = b ∧ h = ∅
  | n + 1, a, b, h => a ≠ b ∧ ∃ (v : Option L) (h₁ h₂ : Heap L), h₁.Disjoint h₂ ∧ h = h₁ ∪ h₂ ∧
      (∃ l, a = some l ∧ h₁ = Finmap.singleton l v) ∧ lsN n v b h₂

/-- **Satisfaction of atomic pure formulas.** A stack $s$ satisfies an equation $E = E'$ when $E$
and $E'$ have the same value in $s$, and a disequation $E \ne E'$ when their values differ.

Source: J. Berdine, C. Calcagno and P. W. O'Hearn, "A decidable fragment of separation logic",
*FSTTCS 2004*, LNCS 3328, Springer, 2004, pp. 97–109; extended version, Section 2 and Table 1
(not read; unverified). -/
def PureAtom.Holds (s : Stack V L) : PureAtom V → Prop
  | .eq E E' => E.eval s = E'.eval s
  | .ne E E' => E.eval s ≠ E'.eval s

/-- **Satisfaction of simple spatial formulas.** In a state made of a stack $s$ and a heap $h$,
$E \mapsto E'$ holds when $h$ is the single cell at the value of $E$, which is then an l-value,
holding the value of $E'$, and $\mathrm{ls}(E, E')$ holds when $\mathrm{ls}^n$ holds in $h$ at the
values of $E$ and $E'$ for some $n$.

Source: J. Berdine, C. Calcagno and P. W. O'Hearn, "A decidable fragment of separation logic",
*FSTTCS 2004*, LNCS 3328, Springer, 2004, pp. 97–109; extended version, Section 2 and Table 1
(not read; unverified). -/
def SpatialAtom.Holds (s : Stack V L) (h : Heap L) : SpatialAtom V → Prop
  | .pointsTo E E' => ∃ l, E.eval s = some l ∧ h = Finmap.singleton l (E'.eval s)
  | .ls E E' => ∃ n, lsN n (E.eval s) (E'.eval s) h

/-- **Satisfaction of spatial formulas.** In a state made of a stack $s$ and a heap $h$,
$\mathrm{emp}$ holds when $h$ is empty, and $P \ast \Sigma$, for a simple spatial formula $P$ and a
spatial formula $\Sigma$, holds when $h$ splits into disjoint parts $h_1$ and $h_2$ such that $P$
holds in $h_1$ and $\Sigma$ holds in $h_2$.

Source: J. Berdine, C. Calcagno and P. W. O'Hearn, "A decidable fragment of separation logic",
*FSTTCS 2004*, LNCS 3328, Springer, 2004, pp. 97–109; extended version, Section 2 and Table 1
(not read; unverified). -/
def spatialHolds (s : Stack V L) : List (SpatialAtom V) → Heap L → Prop
  | [], h => h = ∅
  | P :: rest, h => ∃ h₁ h₂ : Heap L, h₁.Disjoint h₂ ∧ h = h₁ ∪ h₂ ∧ P.Holds s h₁ ∧
      spatialHolds s rest h₂

/-- **Satisfaction of symbolic heaps.** A state made of a stack $s$ and a heap $h$ satisfies a
symbolic heap $\Pi \mid \Sigma$ when $s$ satisfies every equation and disequation of $\Pi$ and
$\Sigma$ holds in the state.

Source: J. Berdine, C. Calcagno and P. W. O'Hearn, "A decidable fragment of separation logic",
*FSTTCS 2004*, LNCS 3328, Springer, 2004, pp. 97–109; extended version, Section 2 and Table 1
(not read; unverified). -/
def SymbolicHeap.Satisfies (s : Stack V L) (h : Heap L) (φ : SymbolicHeap V) : Prop :=
  (∀ π ∈ φ.pure, π.Holds s) ∧ spatialHolds s φ.spatial h

/-- **Valid entailments.** For l-values in a type $L$, an entailment
$\Pi \mid \Sigma \vdash \Pi' \mid \Sigma'$ between symbolic heaps is valid when every state, made
of a stack and a heap over $L$, that satisfies $\Pi \mid \Sigma$ also satisfies
$\Pi' \mid \Sigma'$.

Source: J. Berdine, C. Calcagno and P. W. O'Hearn, "A decidable fragment of separation logic",
*FSTTCS 2004*, LNCS 3328, Springer, 2004, pp. 97–109; extended version, Section 2 and Table 1
(not read; unverified). -/
def SymbolicHeap.EntailmentValid (L : Type*) [DecidableEq L] (φ ψ : SymbolicHeap V) : Prop :=
  ∀ (s : Stack V L) (h : Heap L), φ.Satisfies s h → ψ.Satisfies s h

end Cslib.Logic.SeparationLogic.SymbolicHeaps
