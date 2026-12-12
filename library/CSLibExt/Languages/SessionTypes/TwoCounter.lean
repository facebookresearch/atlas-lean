/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Set.BooleanAlgebra
public import Mathlib.Order.FixedPoints

/-!
# Two-counter session types

A finite table of deterministic equations unfolds type names applied to two natural numbers.
Contractiveness requires a finite chain of head unfoldings. Formation, equivalence and duality
are the greatest relations closed backwards under their respective rules.

The rules adapt Figures 1–3 and the two-counter paragraph of Section 2 of Simon J. Gay,
Diogo Poças and Vasco T. Vasconcelos, *The Different Shades of Infinite Session Types*,
FoSSaCS 2022, <https://doi.org/10.1007/978-3-030-99253-8_18> (arXiv:2201.08275v1).
The two-counter pattern syntax makes explicit the wildcard used in Example 6. For duality,
identifier unfolding uses the same contractiveness side conditions as equivalence; the
payloads are compared by equivalence, not by duality. The language characterization in
Theorem 5 is not part of these definitions.
-/

@[expose] public section

namespace Cslib.SessionTypes.TwoCounter

/-- Input or output polarity, used for messages and for external or internal choice. -/
inductive Polarity where
  | input
  | output
  deriving DecidableEq

/-- Exchange the two polarities. -/
def Polarity.flip : Polarity → Polarity
  | .input => .output
  | .output => .input

/-- A term built out of zero, successor and variables from `V`. -/
inductive CounterTerm (V : Type*) where
  | zero
  | succ (t : CounterTerm V)
  | var (v : V)

/-- Substitute the counter variables and evaluate the resulting numeral. -/
def CounterTerm.eval {V : Type*} (env : V → ℕ) : CounterTerm V → ℕ
  | .zero => 0
  | .succ t => (t.eval env).succ
  | .var v => env v

/-- Counter patterns match zero, a successor (binding its predecessor), or any numeral
(binding that numeral). -/
inductive Pattern where
  | zero
  | succ
  | any
  deriving DecidableEq

/-- The local variable of a binding pattern; a zero pattern binds no variable. -/
def Pattern.Var : Pattern → Type
  | .zero => Empty
  | .succ | .any => Unit

/-- If the pattern matches the given counter, return its substitution environment. -/
def Pattern.bind : (p : Pattern) → ℕ → Option (p.Var → ℕ)
  | .zero, 0 => some Empty.elim
  | .zero, _ + 1 => none
  | .succ, 0 => none
  | .succ, n + 1 => some fun _ => n
  | .any, n => some fun _ => n

/-- Finite syntax parametrized by the type `C` of arguments to type identifiers. A choice
has a finite set of distinct labels and one continuation for each of its labels. -/
inductive Expr (Id Label C : Type*) where
  | «end»
  | message (polarity : Polarity) (payload next : Expr Id Label C)
  | choice (polarity : Polarity) (labels : Finset Label)
      (branches : (l : Label) → l ∈ labels → Expr Id Label C)
  | call (name : Id) (first second : C)

/-- Change the arguments of identifier calls, including in payloads and branches. -/
def Expr.mapCounters {Id Label C D : Type*} (f : C → D) :
    Expr Id Label C → Expr Id Label D
  | .end => .end
  | .message dir a b => .message dir (a.mapCounters f) (b.mapCounters f)
  | .choice dir labels branches => .choice dir labels fun l h => (branches l h).mapCounters f
  | .call x a b => .call x (f a) (f b)

/-- Closed syntax uses numeral arguments. -/
abbrev Closed (Id Label : Type*) := Expr Id Label ℕ

/-- A partial table indexed by identifier and pattern pair. A right-hand side can refer only to
variables bound by its patterns. -/
abbrev EquationTable (Id Label : Type*) :=
  Id → (p q : Pattern) → Option (Expr Id Label (CounterTerm (p.Var ⊕ q.Var)))

/-- Match one equation against a call and instantiate its right-hand side. -/
def EquationTable.matchAt {Id Label : Type*} (table : EquationTable Id Label) (x : Id)
    (a b : ℕ) (p q : Pattern) : Option (Closed Id Label) :=
  match p.bind a, q.bind b, table x p q with
  | some left, some right, some rhs =>
    some (rhs.mapCounters (CounterTerm.eval (Sum.elim left right)))
  | _, _, _ => none

/-- A two-counter session-type equation system over finitely many identifiers. Each equation
matches two counter patterns and substitutes their bindings into its finite right-hand side.
At most one pattern pair has a matching equation for any identifier and pair of numerals. -/
structure EquationSystem (Id Label : Type*) [Finite Id] where
  /-- The equations and their scoped bodies. -/
  table : EquationTable Id Label
  /-- No call matches two distinct equations. -/
  unique : ∀ {x a b p q p' q' t u},
    table.matchAt x a b p q = some t → table.matchAt x a b p' q' = some u → (p, q) = (p', q')

namespace EquationSystem

variable {Id Label : Type*} [Finite Id] (S : EquationSystem Id Label)

/-- The head step from a call to the instantiated body of its matching equation, if any. -/
inductive Unfolds : Closed Id Label → Closed Id Label → Prop where
  | call {x a b p q t} : S.table.matchAt x a b p q = some t → Unfolds (.call x a b) t

/-- Two head unfoldings of the same call give the same instantiated body. -/
theorem Unfolds.deterministic {t u v : Closed Id Label} (hu : S.Unfolds t u)
    (hv : S.Unfolds t v) : u = v := by
  cases hu with
  | call hu =>
    cases hv with
    | call hv =>
      obtain ⟨hp, hq⟩ := Prod.mk.inj (S.unique hu hv)
      cases hp
      cases hq
      exact Option.some.inj (hu.symm.trans hv)

/-- An identifier call is contractive exactly when finitely many head unfoldings reveal
`end`, a message, or a choice. No condition is imposed on the children of a head constructor. -/
inductive Contractive : Closed Id Label → Prop where
  | «end» : Contractive .end
  | message {dir a b} : Contractive (.message dir a b)
  | choice {dir ls bs} : Contractive (.choice dir ls bs)
  | unfold {t u} : S.Unfolds t u → Contractive u → Contractive t

/-- One layer of the formation rules, with `P` supplying the recursive premises. -/
inductive FormationRule (P : Set (Closed Id Label)) : Closed Id Label → Prop where
  | «end» : FormationRule P .end
  | message {dir a b} : a ∈ P → b ∈ P → FormationRule P (.message dir a b)
  | choice {dir ls bs} : (∀ l h, bs l h ∈ P) → FormationRule P (.choice dir ls bs)
  | unfold {t u} : S.Unfolds t u → S.Contractive u → u ∈ P → FormationRule P t

/-- The monotone operator on sets of closed expressions induced by the formation rules. -/
def formation : Set (Closed Id Label) →o Set (Closed Id Label) where
  toFun P := {t | S.FormationRule P t}
  monotone' := by
    intro P Q h t ht
    cases ht with
    | «end» => exact .end
    | message ha hb => exact .message (h ha) (h hb)
    | choice hb => exact .choice fun l hl => h (hb l hl)
    | unfold hu hc hp => exact .unfold hu hc (h hp)

/-- A well-formed two-counter session type belongs to the greatest fixed point of the
formation rules. Messages require both payload and continuation to be types, choices require
all branches to be types, and a call must unfold to a contractive type. -/
def IsType (t : Closed Id Label) : Prop := t ∈ S.formation.gfp

/-- One layer of the comparison rules, for a map on polarities and separate relations
on payload pairs and continuation pairs. Symmetric unfolding requires a contractive body. -/
inductive ComparisonRule (orient : Polarity → Polarity)
    (Payload Next : Set (Closed Id Label × Closed Id Label)) :
    Closed Id Label × Closed Id Label → Prop where
  | «end» : ComparisonRule orient Payload Next (.end, .end)
  | message {dir a b c d} : (a, c) ∈ Payload → (b, d) ∈ Next →
      ComparisonRule orient Payload Next (.message dir a b, .message (orient dir) c d)
  | choice {dir ls bs cs} : (∀ l h, (bs l h, cs l h) ∈ Next) →
      ComparisonRule orient Payload Next (.choice dir ls bs, .choice (orient dir) ls cs)
  | unfoldLeft {t u v} : S.Unfolds t u → S.Contractive u → (u, v) ∈ Next →
      ComparisonRule orient Payload Next (t, v)
  | unfoldRight {t u v} : S.Unfolds t u → S.Contractive u → (v, u) ∈ Next →
      ComparisonRule orient Payload Next (v, t)

/-- Enlarging either premise relation preserves an enabled comparison rule. -/
theorem ComparisonRule.mono {orient : Polarity → Polarity}
    {P Q R T : Set (Closed Id Label × Closed Id Label)} (hp : P ⊆ Q) (hr : R ⊆ T)
    {pair} (h : S.ComparisonRule orient P R pair) : S.ComparisonRule orient Q T pair := by
  cases h with
  | «end» => exact .end
  | message ha hb => exact .message (hp ha) (hr hb)
  | choice hb => exact .choice fun l hl => hr (hb l hl)
  | unfoldLeft hu hc hn => exact .unfoldLeft hu hc (hr hn)
  | unfoldRight hu hc hn => exact .unfoldRight hu hc (hr hn)

/-- Equivalence compares children using the same relation and preserves polarities. -/
def equivalence : Set (Closed Id Label × Closed Id Label) →o
    Set (Closed Id Label × Closed Id Label) where
  toFun R := {pair | S.ComparisonRule id R R pair}
  monotone' := by
    intro P Q h pair hp
    exact ComparisonRule.mono S h h hp

/-- The greatest relation that compares matching constructors with the same polarity and
label set, comparing both message components and every branch recursively. Identifiers may
unfold on either side to a contractive body. -/
def Equivalent (t u : Closed Id Label) : Prop := (t, u) ∈ S.equivalence.gfp

/-- Duality uses opposite polarities and compares payloads by equivalence. -/
def duality : Set (Closed Id Label × Closed Id Label) →o
    Set (Closed Id Label × Closed Id Label) where
  toFun R := {pair | S.ComparisonRule Polarity.flip S.equivalence.gfp R pair}
  monotone' := by
    intro P Q h pair hp
    exact ComparisonRule.mono S (fun _ hmem => hmem) h hp

/-- The greatest relation pairing `end` with `end`, messages of opposite polarity with
equivalent payloads and dual continuations, and choices of opposite polarity with identical
label sets and dual branches. Identifiers may unfold on either side to a contractive body. -/
def Dual (t u : Closed Id Label) : Prop := (t, u) ∈ S.duality.gfp

end EquationSystem
end Cslib.SessionTypes.TwoCounter
