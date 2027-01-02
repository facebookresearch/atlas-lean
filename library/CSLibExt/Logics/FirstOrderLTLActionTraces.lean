/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Partrec
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Encodable.Basic

/-!
# First-order LTL over action traces

`LTL^FO` is a first-order temporal logic for runtime monitoring. Over a sorted signature with
function symbols, uninterpreted operators and interpreted operators, its formulas are built from
atoms of both kinds of operators with negation, conjunction, next, until and a quantifier
`∀(x₁, …, xₙ) : p. φ` that ranges only over the arguments of the actions `p(d₁, …, dₙ)` observed
at the current position. Formulas are evaluated on first-order temporal structures: a nonempty,
finite or infinite trace of events, finite sets of actions, together with a sequence of
first-order structures with common domains and functions whose interpreted operators may change
from one position to the next. This module defines the signatures, terms, formulas, structures,
traces, temporal structures, the satisfaction relation, sentences and satisfiability.

## Main definitions

* `Signature`: sorted signatures `Γ = (S, F, R)` with `R = U ∪ I`.
* `Term`, `Formula`: well-sorted terms and formulas of `LTL^FO_Γ`.
* `Structure`: `Γ`-structures, with computable functions and relations.
* `TemporalStructure`: first-order temporal structures `(Ā, w)`.
* `Formula.Holds`, `Formula.IsSentence`, `TemporalStructure.Satisfies`, `Formula.Satisfiable`.

## Implementation notes

* Sorts, function symbols, uninterpreted operators and interpreted operators are four types, so
  `R = U ∪ I` is their sum and the disjointness conditions hold by construction. Arities are lists
  of sorts.
* The variables of sort `s` are the pairs `(s, n)` with `n : ℕ`: an infinite supply of each sort.
* A domain is a nonempty type with an encoding into `ℕ` (`Encodable`), which makes it finite or
  countable. A function or relation on tuples is computable when a computable function on `ℕ`
  maps the code of each argument tuple, the code of the list of the codes of its entries, to the
  code of its value, or decides the relation on these codes.
* Mathlib's first-order languages (`FirstOrder.Language`) are single-sorted and have no temporal
  operators, so this module defines its own sorted syntax and semantics.
* Main's many-sorted frameworks, `MathlibExt.ModelTheory.ManySorted` (`Signature`, `Structure`)
  and `TypedFirstOrder`, split no predicate symbols into uninterpreted and interpreted ones and
  ask for no finiteness of the signature and no computability of the structure, so they are not
  reused either.
* A temporal structure keeps one family of domains and functions and gives the interpreted
  operators at every position `i`; `TemporalStructure.structureAt i` is the structure `A_i`. Its
  trace has a length `len : ℕ∞` with `0 < len`, and events `ev i` for every `i`; only the
  positions `i < len` matter.
* In `∀(x₁, …, xₙ) : p. φ` the bound variables are updated one after the other, so if a variable
  occurs twice the later binding wins; the page's union of bindings takes them distinct.

## References

* [A. Bauer, J.-C. Küster and G. Vegliach, *From propositional to first-order
  monitoring*][bauer2013propositionalArxiv]
-/

@[expose] public section

namespace Cslib.FirstOrderLTL

/-- **Sorted signatures.** A sorted signature `Γ = (S, F, R)` has a finite nonempty set `S` of
sorts, a finite set `F` of function symbols, whose `0`-ary members are the constants, and a
finite set `R = U ∪ I` of predicate symbols, the uninterpreted operators `U` and the interpreted
operators `I`; `F`, `U` and `I` are pairwise disjoint. Each symbol has an arity over `S`: a list
of argument sorts and, for a function symbol, a result sort.

Source: [A. Bauer, J.-C. Küster and G. Vegliach, *From propositional to first-order monitoring*
(§3, p. 5)][bauer2013propositionalArxiv]. -/
structure Signature where
  /-- The sorts `S`. -/
  Srt : Type
  /-- The function symbols `F`. -/
  Fn : Type
  /-- The uninterpreted operators `U`. -/
  UOp : Type
  /-- The interpreted operators `I`. -/
  IOp : Type
  /-- There are finitely many sorts. -/
  finite_srt : Finite Srt
  /-- There is a sort. -/
  nonempty_srt : Nonempty Srt
  /-- There are finitely many function symbols. -/
  finite_fn : Finite Fn
  /-- There are finitely many uninterpreted operators. -/
  finite_uop : Finite UOp
  /-- There are finitely many interpreted operators. -/
  finite_iop : Finite IOp
  /-- The argument sorts of a function symbol. -/
  fnArgs : Fn → List Srt
  /-- The result sort of a function symbol. -/
  fnRes : Fn → Srt
  /-- The argument sorts of an uninterpreted operator. -/
  uopArgs : UOp → List Srt
  /-- The argument sorts of an interpreted operator. -/
  iopArgs : IOp → List Srt

variable {Γ : Signature}

/-- **Terms.** `Term Γ s` is the type of the well-sorted terms of sort `s`: the variable `(s, n)`
for each `n : ℕ`, and the application of a function symbol to terms of its argument sorts, of
its result sort.

Source: [A. Bauer, J.-C. Küster and G. Vegliach, *From propositional to first-order monitoring*
(§3, p. 5)][bauer2013propositionalArxiv]. -/
inductive Term (Γ : Signature) : Γ.Srt → Type where
  /-- The variable `(s, n)` of sort `s`. -/
  | var (s : Γ.Srt) (n : ℕ) : Term Γ s
  /-- A function symbol applied to terms of its argument sorts. -/
  | app (f : Γ.Fn) (args : (i : Fin (Γ.fnArgs f).length) → Term Γ ((Γ.fnArgs f).get i)) :
      Term Γ (Γ.fnRes f)

/-- **Formulas.** The well-sorted formulas of `LTL^FO_Γ`: atoms `p(t₁, …, tₙ)` of an
uninterpreted operator `p` and `r(t₁, …, tₙ)` of an interpreted operator `r`, with terms of the
argument sorts; negation; conjunction; next `X φ`; until `φ U ψ`; and `∀(x₁, …, xₙ) : p. φ`,
where `x_j` is the variable `(τ_j, k_j)` of the `j`-th argument sort `τ_j` of `p`.

Source: [A. Bauer, J.-C. Küster and G. Vegliach, *From propositional to first-order monitoring*
(§3, p. 5)][bauer2013propositionalArxiv]. -/
inductive Formula (Γ : Signature) : Type where
  /-- The atom `p(t₁, …, tₙ)` of an uninterpreted operator `p`. -/
  | uatom (p : Γ.UOp) (ts : (i : Fin (Γ.uopArgs p).length) → Term Γ ((Γ.uopArgs p).get i))
  /-- The atom `r(t₁, …, tₙ)` of an interpreted operator `r`. -/
  | iatom (r : Γ.IOp) (ts : (i : Fin (Γ.iopArgs r).length) → Term Γ ((Γ.iopArgs r).get i))
  /-- Negation `¬ φ`. -/
  | not (φ : Formula Γ)
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : Formula Γ)
  /-- Next `X φ`. -/
  | next (φ : Formula Γ)
  /-- Until `φ U ψ`. -/
  | until (φ ψ : Formula Γ)
  /-- The quantifier `∀(x₁, …, xₙ) : p. φ`, binding the variables `(τ_j, ks j)`, where `τ_j` is
  the `j`-th argument sort of `p`. -/
  | forallAct (p : Γ.UOp) (ks : Fin (Γ.uopArgs p).length → ℕ) (φ : Formula Γ)

/-- The variables of a term, as pairs of a sort and an index.

Source: derived here. -/
def Term.vars : {s : Γ.Srt} → Term Γ s → Set (Γ.Srt × ℕ)
  | _, .var s n => {(s, n)}
  | _, .app _ args => ⋃ i, (args i).vars

/-- **Free variables.** The free variables of a formula: those of its terms, except the variables
bound by a quantifier `∀(x₁, …, xₙ) : p.` around them.

Source: [A. Bauer, J.-C. Küster and G. Vegliach, *From propositional to first-order monitoring*
(§3, p. 6)][bauer2013propositionalArxiv]. -/
def Formula.freeVars : Formula Γ → Set (Γ.Srt × ℕ)
  | .uatom _ ts => ⋃ i, (ts i).vars
  | .iatom _ ts => ⋃ i, (ts i).vars
  | .not φ => φ.freeVars
  | .and φ ψ => φ.freeVars ∪ ψ.freeVars
  | .next φ => φ.freeVars
  | .until φ ψ => φ.freeVars ∪ ψ.freeVars
  | .forallAct p ks φ => φ.freeVars \ Set.range fun j => ((Γ.uopArgs p).get j, ks j)

/-- **Sentences.** A sentence is a formula without free variables.

Source: [A. Bauer, J.-C. Küster and G. Vegliach, *From propositional to first-order monitoring*
(§3, p. 6)][bauer2013propositionalArxiv]. -/
def Formula.IsSentence (φ : Formula Γ) : Prop :=
  φ.freeVars = ∅

/-- **The existential quantifier.** `∃(x₁, …, xₙ) : p. φ` abbreviates
`¬ ∀(x₁, …, xₙ) : p. ¬ φ`.

Source: [A. Bauer, J.-C. Küster and G. Vegliach, *From propositional to first-order monitoring*
(§3, p. 7)][bauer2013propositionalArxiv]. -/
def Formula.existsAct (p : Γ.UOp) (ks : Fin (Γ.uopArgs p).length → ℕ) (φ : Formula Γ) :
    Formula Γ :=
  .not (.forallAct p ks (.not φ))

/-- The code of a tuple of elements of encodable types: the code of the list of the codes of its
entries.

Source: derived here. -/
def tupleCode {n : ℕ} {D : Fin n → Type} [∀ i, Encodable (D i)] (a : (i : Fin n) → D i) : ℕ :=
  Encodable.encode (List.ofFn fun i => Encodable.encode (a i))

/-- A function on tuples is computable when some computable function on `ℕ` sends the code of
each argument tuple to the code of the value.

Source: derived here. -/
def ComputableOnTuples {n : ℕ} {D : Fin n → Type} [∀ i, Encodable (D i)] {E : Type} [Encodable E]
    (g : ((i : Fin n) → D i) → E) : Prop :=
  ∃ c : ℕ → ℕ, Computable c ∧ ∀ a, c (tupleCode a) = Encodable.encode (g a)

/-- A relation on tuples is computable when some computable function on `ℕ` decides it on the
codes of the tuples.

Source: derived here. -/
def DecidableOnTuples {n : ℕ} {D : Fin n → Type} [∀ i, Encodable (D i)]
    (r : ((i : Fin n) → D i) → Prop) : Prop :=
  ∃ c : ℕ → Bool, Computable c ∧ ∀ a, (c (tupleCode a) = true ↔ r a)

/-- **Structures.** A `Γ`-structure assigns to each sort a nonempty set that is finite or
countable (here a nonempty type with an encoding into `ℕ`), to each function symbol a function
from the product of the sets of its argument sorts to the set of its result sort (for a constant,
an element of that set), and to each interpreted operator a relation on the product of the sets
of its argument sorts; these functions and relations are computable.

Source: [A. Bauer, J.-C. Küster and G. Vegliach, *From propositional to first-order monitoring*
(§3, p. 5)][bauer2013propositionalArxiv]. -/
structure Structure (Γ : Signature) where
  /-- The set of each sort. -/
  dom : Γ.Srt → Type
  /-- Each set is finite or countable, through an encoding into `ℕ`. -/
  enc : ∀ s, Encodable (dom s)
  /-- Each set is nonempty. -/
  nonempty : ∀ s, Nonempty (dom s)
  /-- The function of each function symbol. -/
  fn : (f : Γ.Fn) → ((i : Fin (Γ.fnArgs f).length) → dom ((Γ.fnArgs f).get i)) → dom (Γ.fnRes f)
  /-- The relation of each interpreted operator. -/
  rel : (r : Γ.IOp) → ((i : Fin (Γ.iopArgs r).length) → dom ((Γ.iopArgs r).get i)) → Prop
  /-- The functions are computable. -/
  fn_computable : ∀ f, @ComputableOnTuples _ _ (fun _ => enc _) _ (enc _) (fn f)
  /-- The relations are computable. -/
  rel_computable : ∀ r, @DecidableOnTuples _ _ (fun _ => enc _) (rel r)

/-- **Actions.** For a family `dom` of sets of the sorts, an action is a pair `(p, d)` of an
uninterpreted operator `p` and a tuple `d` of elements of the sets of its argument sorts.

Source: [A. Bauer, J.-C. Küster and G. Vegliach, *From propositional to first-order monitoring*
(§3, p. 5)][bauer2013propositionalArxiv]. -/
abbrev Action (Γ : Signature) (dom : Γ.Srt → Type) : Type :=
  (p : Γ.UOp) × ((i : Fin (Γ.uopArgs p).length) → dom ((Γ.uopArgs p).get i))

/-- **First-order temporal structures.** A first-order temporal structure `(Ā, w)` has a trace
`w`, a nonempty sequence of events of length `len`, finite or infinite (`len : ℕ∞`, `0 < len`),
each event `ev i` a finite set of actions, and a sequence `Ā = A₀ A₁ ⋯` of `Γ`-structures, one
for each position, with the same sets of the sorts and the same functions of the function
symbols; the relations `rel i` of the interpreted operators at position `i` may change from one
position to the next. The events and relations at positions `i ≥ len` play no role in
satisfaction from a position `i < len`, such as `TemporalStructure.Satisfies` at `0`; a direct
`Formula.Holds` call at a position `i ≥ len` reads them.

Source: [A. Bauer, J.-C. Küster and G. Vegliach, *From propositional to first-order monitoring*
(§3, pp. 5–6, and Definition 1 in §2, p. 2, for nonempty traces)][bauer2013propositionalArxiv]. -/
structure TemporalStructure (Γ : Signature) where
  /-- The common set of each sort. -/
  dom : Γ.Srt → Type
  /-- Each set is finite or countable, through an encoding into `ℕ`. -/
  enc : ∀ s, Encodable (dom s)
  /-- Each set is nonempty. -/
  nonempty : ∀ s, Nonempty (dom s)
  /-- The common function of each function symbol. -/
  fn : (f : Γ.Fn) → ((i : Fin (Γ.fnArgs f).length) → dom ((Γ.fnArgs f).get i)) → dom (Γ.fnRes f)
  /-- The functions are computable. -/
  fn_computable : ∀ f, @ComputableOnTuples _ _ (fun _ => enc _) _ (enc _) (fn f)
  /-- The relation of each interpreted operator at each position. -/
  rel : ℕ → (r : Γ.IOp) → ((i : Fin (Γ.iopArgs r).length) → dom ((Γ.iopArgs r).get i)) → Prop
  /-- The relations are computable at each position. -/
  rel_computable : ∀ i r, @DecidableOnTuples _ _ (fun _ => enc _) (rel i r)
  /-- The length `|w|` of the trace. -/
  len : ℕ∞
  /-- The trace is nonempty. -/
  len_pos : 0 < len
  /-- The event `w_i` at each position. -/
  ev : ℕ → Set (Action Γ dom)
  /-- Each event is a finite set of actions. -/
  ev_finite : ∀ i, (ev i).Finite

namespace TemporalStructure

/-- The `Γ`-structure `A_i` of a temporal structure at position `i`.

Source: derived here. -/
def structureAt (M : TemporalStructure Γ) (i : ℕ) : Structure Γ where
  dom := M.dom
  enc := M.enc
  nonempty := M.nonempty
  fn := M.fn
  rel := M.rel i
  fn_computable := M.fn_computable
  rel_computable := M.rel_computable i

/-- A valuation gives each variable `(s, n)` an element of the set of its sort.

Source: [A. Bauer, J.-C. Küster and G. Vegliach, *From propositional to first-order monitoring*
(§3, p. 6)][bauer2013propositionalArxiv]. -/
abbrev Valuation (M : TemporalStructure Γ) : Type :=
  (s : Γ.Srt) → ℕ → M.dom s

open Classical in
/-- The valuation that agrees with `v` except that the variable `(s, n)` takes the value `a`.

Source: derived here. -/
noncomputable def Valuation.update {M : TemporalStructure Γ} (v : M.Valuation) (s : Γ.Srt)
    (n : ℕ) (a : M.dom s) : M.Valuation :=
  fun s' n' => if h : s = s' ∧ n = n' then h.1 ▸ a else v s' n'

open Classical in
/-- Updating a valuation at the variable `(s, n)` updates, as a function of the sort, its value at
`s`, itself updated, as a function of the index, at `n`.

Source: derived here. -/
theorem Valuation.update_eq_update_update {M : TemporalStructure Γ} (v : M.Valuation)
    (s : Γ.Srt) (n : ℕ) (a : M.dom s) :
    v.update s n a = Function.update v s (Function.update (v s) n a) := by
  funext s' n'
  by_cases hs : s' = s
  · subst hs
    by_cases hn : n' = n
    · subst hn
      simp [Valuation.update]
    · simp [Valuation.update, hn, Ne.symm hn]
  · simp [Valuation.update, hs, Ne.symm hs]

/-- The valuation after binding the variables `(τ_j, ks j)` of an action `(p, d)` to the values
`d j`, for `j = 0, 1, …` in turn.

Source: derived here. -/
noncomputable def Valuation.bind {M : TemporalStructure Γ} (v : M.Valuation) (p : Γ.UOp)
    (ks : Fin (Γ.uopArgs p).length → ℕ)
    (d : (i : Fin (Γ.uopArgs p).length) → M.dom ((Γ.uopArgs p).get i)) : M.Valuation :=
  (List.finRange (Γ.uopArgs p).length).foldl (fun w j => w.update _ (ks j) (d j)) v

/-- The value of a term under a valuation.

Source: [A. Bauer, J.-C. Küster and G. Vegliach, *From propositional to first-order monitoring*
(§3, p. 6)][bauer2013propositionalArxiv]. -/
def evalTerm (M : TemporalStructure Γ) (v : M.Valuation) : {s : Γ.Srt} → Term Γ s → M.dom s
  | _, .var s n => v s n
  | _, .app f args => M.fn f fun i => M.evalTerm v (args i)

end TemporalStructure

open TemporalStructure in
/-- **Satisfaction at a position.** `φ.Holds M v i` says that `φ` holds at position `i` of the
temporal structure `M` under the valuation `v`: `p(t₁, …, tₙ)` when the action of `p` on the
values of the terms is in the event at `i`; `r(t₁, …, tₙ)` when these values are in the relation
of `r` at `i`; negation and conjunction classically; `X φ` when `i + 1 < |w|` and `φ` holds at
`i + 1`; `φ U ψ` when `ψ` holds at some position `k ≥ i` of the trace and `φ` holds at every `j`
with `i ≤ j < k`; and `∀(x₁, …, xₙ) : p. φ` when, for every action `(p, (d₁, …, dₙ))` in the
event at `i`, `φ` holds at `i` under `v.bind p ks d`, which binds `x₁, …, xₙ` to `d₁, …, dₙ`
from left to right, so that a variable occurring more than once among them takes the value of
its last occurrence. For distinct variables this is the page's simultaneous assignment; formulas
that repeat a variable in a quantifier extend the page's syntax. From a position `i < |w|` the
clauses reach only positions of the trace, so the events and relations at positions `≥ |w|` do
not matter there.

Source: [A. Bauer, J.-C. Küster and G. Vegliach, *From propositional to first-order monitoring*
(§3, p. 6)][bauer2013propositionalArxiv], with the reading of `X` and `U` at the end of a finite
trace chosen by the ATLAS roadmap page *First-order LTL over action traces*. -/
def Formula.Holds (M : TemporalStructure Γ) : Formula Γ → M.Valuation → ℕ → Prop
  | .uatom p ts, v, i => (⟨p, fun j => M.evalTerm v (ts j)⟩ : Action Γ M.dom) ∈ M.ev i
  | .iatom r ts, v, i => M.rel i r fun j => M.evalTerm v (ts j)
  | .not φ, v, i => ¬ φ.Holds M v i
  | .and φ ψ, v, i => φ.Holds M v i ∧ ψ.Holds M v i
  | .next φ, v, i => ((i + 1 : ℕ) : ℕ∞) < M.len ∧ φ.Holds M v (i + 1)
  | .until φ ψ, v, i =>
    ∃ k, i ≤ k ∧ (k : ℕ∞) < M.len ∧ ψ.Holds M v k ∧ ∀ j, i ≤ j → j < k → φ.Holds M v j
  | .forallAct p ks φ, v, i =>
    ∀ d, (⟨p, d⟩ : Action Γ M.dom) ∈ M.ev i → φ.Holds M (v.bind p ks d) i

/-- **Satisfaction.** A temporal structure satisfies a formula `ψ` when `ψ` holds at position `0`
under every valuation. The page defines this for sentences, which it evaluates under the empty
valuation.

Source: [A. Bauer, J.-C. Küster and G. Vegliach, *From propositional to first-order monitoring*
(§3, p. 6)][bauer2013propositionalArxiv]. -/
def TemporalStructure.Satisfies (M : TemporalStructure Γ) (ψ : Formula Γ) : Prop :=
  ∀ v, ψ.Holds M v 0

/-- **Satisfiability.** A formula is satisfiable when some first-order temporal structure
satisfies it. The page defines this for sentences.

Source: [A. Bauer, J.-C. Küster and G. Vegliach, *From propositional to first-order monitoring*
(§3, p. 6)][bauer2013propositionalArxiv]. -/
def Formula.Satisfiable (ψ : Formula Γ) : Prop :=
  ∃ M : TemporalStructure Γ, M.Satisfies ψ

end Cslib.FirstOrderLTL
