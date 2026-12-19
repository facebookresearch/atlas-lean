/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Defs

/-!
# Background theories in typed first-order logic

A signature specifies the sorts of the inputs and output of every symbol. Background-theory
validity is semantic: a formula must hold in every interpretation in the theory under every
assignment of its typed free variables.

Source: R. Alur et al., *Syntax-Guided Synthesis*, FMCAD 2013,
[Section II, Background Theory](https://www.cis.upenn.edu/~alur/SyGuS13.pdf).
-/

@[expose] public section

universe u v w x

namespace TypedFirstOrder

/-- A many-sorted first-order signature on the type `σ` of sorts. -/
structure Signature (σ : Type u) where
  /-- Function symbols indexed by argument sorts and result sort. The empty list gives constants. -/
  Functions : List σ → σ → Type v
  /-- Relation symbols indexed by argument sorts. -/
  Relations : List σ → Type v

variable {σ : Type u} {L : Signature.{u, v} σ}

/-- An interpretation assigns a nonempty carrier to each sort and interprets every symbol. -/
structure Interpretation (L : Signature.{u, v} σ) where
  /-- The carrier of each sort. -/
  Carrier : σ → Type w
  /-- Every sort has at least one value. -/
  nonempty_carrier (s : σ) : Nonempty (Carrier s)
  /-- A function symbol acts on tuples of the specified sorts. -/
  function {dom : List σ} {s : σ} :
    L.Functions dom s → ((i : Fin dom.length) → Carrier (dom.get i)) → Carrier s
  /-- A relation symbol is a predicate on tuples of the specified sorts. -/
  RelMap {dom : List σ} : L.Relations dom → ((i : Fin dom.length) → Carrier (dom.get i)) → Prop

/-- A reference to a bound variable of sort `s` in a list of enclosing bound sorts. -/
inductive BoundVariable : List σ → σ → Type u
  | zero {Δ : List σ} {s : σ} : BoundVariable (s :: Δ) s
  | succ {Δ : List σ} {s t : σ} : BoundVariable Δ s → BoundVariable (t :: Δ) s

/-- A term with free variables in the family `Γ` and bound variables of sorts listed in `Δ`. -/
inductive Term (L : Signature.{u, v} σ) (Γ : σ → Type x) (Δ : List σ) : σ → Type (max u v x)
  | free {s : σ} : Γ s → Term L Γ Δ s
  | bound {s : σ} : BoundVariable Δ s → Term L Γ Δ s
  | app {dom : List σ} {s : σ} :
      L.Functions dom s → ((i : Fin dom.length) → Term L Γ Δ (dom.get i)) → Term L Γ Δ s

/-- Formulas use equality within a sort, relation symbols, falsity, implication, and sorted
universal quantification. These connectives suffice for classical first-order logic. -/
inductive Formula (L : Signature.{u, v} σ) (Γ : σ → Type x) : List σ → Type (max u v x)
  | falsum {Δ : List σ} : Formula L Γ Δ
  | equal {Δ : List σ} {s : σ} : Term L Γ Δ s → Term L Γ Δ s → Formula L Γ Δ
  | atom {Δ dom : List σ} :
      L.Relations dom → ((i : Fin dom.length) → Term L Γ Δ (dom.get i)) → Formula L Γ Δ
  | implies {Δ : List σ} : Formula L Γ Δ → Formula L Γ Δ → Formula L Γ Δ
  | all {Δ : List σ} (s : σ) : Formula L Γ (s :: Δ) → Formula L Γ Δ

variable {Γ : σ → Type x} {Δ : List σ}

/-- Evaluate a term on assignments of its free and bound variables. -/
def Term.eval (M : Interpretation.{u, v, w} L) (free : ∀ s, Γ s → M.Carrier s)
    (bound : ∀ {s}, BoundVariable Δ s → M.Carrier s) :
    {s : σ} → Term L Γ Δ s → M.Carrier s
  | s, .free a => free s a
  | _, .bound i => bound i
  | _, .app f args => M.function f (fun i ↦ eval M free bound (args i))

/-- Extend a bound-variable assignment by the value of a newly bound variable. -/
def Interpretation.extendBound (M : Interpretation.{u, v, w} L) {t : σ} (a : M.Carrier t)
    (bound : ∀ {s}, BoundVariable Δ s → M.Carrier s) :
    ∀ {s}, BoundVariable (t :: Δ) s → M.Carrier s
  | _, .zero => a
  | _, .succ i => bound i

/-- Truth in an interpretation with assignments for the free and bound variables. -/
def Formula.Realize (M : Interpretation.{u, v, w} L) (free : ∀ s, Γ s → M.Carrier s) :
    {Δ : List σ} → (∀ {s}, BoundVariable Δ s → M.Carrier s) → Formula L Γ Δ → Prop
  | _, _, .falsum => False
  | _, bound, .equal t u => t.eval M free bound = u.eval M free bound
  | _, bound, .atom r args => M.RelMap r (fun i ↦ (args i).eval M free bound)
  | _, bound, .implies p q => Realize M free bound p → Realize M free bound q
  | _, bound, .all s p => ∀ a : M.Carrier s, Realize M free (M.extendBound a bound) p

/-- A background theory is a nonempty class of interpretations of a fixed typed signature. -/
structure BackgroundTheory (L : Signature.{u, v} σ) where
  /-- The interpretations allowed by the background theory. -/
  interpretations : Set (Interpretation.{u, v, w} L)
  /-- At least one interpretation is allowed. -/
  nonempty : interpretations.Nonempty

/-- A formula is valid in a background theory if it holds in every allowed interpretation under
all assignments of its typed free variables. -/
def BackgroundTheory.Valid (T : BackgroundTheory.{u, v, w} L) (φ : Formula L Γ []) : Prop :=
  ∀ M ∈ T.interpretations, ∀ free : (∀ s, Γ s → M.Carrier s),
    φ.Realize M free (fun {s} (i : BoundVariable ([] : List σ) s) ↦ by cases i)

end TypedFirstOrder
