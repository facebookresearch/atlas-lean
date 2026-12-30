/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Logic.StrictEncompassment
public import MathlibExt.Logic.TermRewritingSystems
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Dependency pairs of term rewriting systems

We extend a first-order language by a disjoint copy of just the defined function symbols.
A dependency pair records a call on the right of a rule, marking the two roots but not the
symbols in their arguments. We prove finiteness for finite rule sets by bounding the calls
in each rule by the subterms of its right-hand side.
-/

@[expose] public section

namespace FirstOrder.Language.TermRewritingWanted

open MathlibExt.Logic.StrictEncompassmentWanted (IsSubterm)

variable {L : Language} {V : Type*}

/-- A function symbol is defined if it heads the left side of some rule of `R`. The remaining
function symbols are constructors. -/
def IsDefinedSymbol (R : Set (L.Term V × L.Term V)) {n : ℕ} (f : L.Functions n) : Prop :=
  ∃ (args : Fin n → L.Term V) (r : L.Term V), (.func f args, r) ∈ R

/-- The language of fresh tuple symbols, one of arity `n` per defined symbol of arity `n`.
The extended signature is the disjoint sum `L.sum (tupleSymbols R)`. -/
def tupleSymbols (R : Set (L.Term V × L.Term V)) : Language where
  Functions n := {f : L.Functions n // IsDefinedSymbol R f}
  Relations _ := Empty

/-- A variable has no defined root. An application has a defined root precisely when its
function symbol heads some left-hand side in `R`. -/
def HasDefinedRoot (R : Set (L.Term V × L.Term V)) : L.Term V → Prop
  | .var _ => False
  | .func f _ => IsDefinedSymbol R f

/-- Replace a defined root by its tuple symbol. Embed all arguments using the original
signature, even when they contain occurrences of defined symbols. -/
def markRoot (R : Set (L.Term V × L.Term V)) :
    (t : L.Term V) → HasDefinedRoot R t → (L.sum (tupleSymbols R)).Term V
  | .var _, h => False.elim h
  | .func f args, h => .func (Sum.inr ⟨f, h⟩) (fun i => LHom.sumInl.onTerm (args i))

variable (R : {S : Set (L.Term V × L.Term V) // (termRewritingSemantics L V).isSystem S})

/-- Every rule in a term rewriting system has a defined symbol at its left root. -/
theorem definedRoot_of_mem {l r : L.Term V} (h : (l, r) ∈ R.val) : HasDefinedRoot R.val l := by
  cases l with
  | var x => exact ((R.property _ _ h).1 x rfl).elim
  | func f args => exact ⟨args, r, h⟩

/-- **Dependency pairs** of a term rewriting system `R`. For each rule `l → r` and each
subterm `t` of `r` (possibly `r` itself) whose root heads a left-hand side in `R`, take the
pair obtained from `l` and `t` by replacing just their roots with the corresponding fresh
tuple symbols of the same arity. Repeated occurrences contribute only one copy of a pair.

Source: [T. Arts and J. Giesl, *Termination of term rewriting using dependency pairs*
(§2.1, Definitions 1 and 3)][arts2000dependency] (not read; unverified). -/
def dependencyPairs : Set ((L.sum (tupleSymbols R.val)).Term V ×
    (L.sum (tupleSymbols R.val)).Term V) :=
  ⋃ rule, ⋃ h : rule ∈ R.val,
    {p | ∃ (t : L.Term V) (ht : IsSubterm t rule.2 ∧ HasDefinedRoot R.val t),
      (markRoot R.val rule.1 (definedRoot_of_mem R h), markRoot R.val t ht.2) = p}

/-- The set of subterms of any first-order term, including the term itself, is finite. -/
theorem finite_subterms (t : L.Term V) : {s | IsSubterm s t}.Finite := by
  induction t with
  | var x => exact Set.finite_singleton (.var x : L.Term V)
  | func f args ih =>
    refine ((Set.finite_iUnion ih).insert (.func f args)).subset ?_
    intro s hs
    rcases hs with h | ⟨i, hi⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩)

/-- A term rewriting system with finitely many rules has finitely many dependency pairs.
No finiteness assumption on the signature or the set of variables is needed. -/
theorem finite_dependencyPairs (hR : R.val.Finite) : (dependencyPairs R).Finite := by
  apply hR.biUnion'
  intro rule h
  have hf : {t | IsSubterm t rule.2 ∧ HasDefinedRoot R.val t}.Finite :=
    (finite_subterms rule.2).subset fun _ ht => ht.1
  exact hf.dependent_image fun t ht =>
    (markRoot R.val rule.1 (definedRoot_of_mem R h), markRoot R.val t ht.2)

end FirstOrder.Language.TermRewritingWanted
