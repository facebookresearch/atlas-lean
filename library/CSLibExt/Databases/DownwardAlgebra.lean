/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Logic.RelationCalculus

/-!
# The one-symbol Downward Algebra

The Downward Algebra used in the SPARQL reductions has a single binary relation
symbol. We compare its semantics with the calculus of relations, translating
subtraction into complement and union in the target calculus.
-/

@[expose] public section

namespace Cslib.Databases.DownwardAlgebra

/-- Expressions of the Downward Algebra are generated from the single binary
relation symbol `R` by union, difference and composition.

Source: [X. Zhang, J. Van den Bussche and F. Picalausa, *On the Satisfiability
Problem for SPARQL Patterns* (§4, pp. 412–413, between Theorem 11 and
Example 12)][zhang2016sparql] (not read; unverified). -/
inductive Expr
  /-- The sole relation symbol. -/
  | rel
  /-- Binary union. -/
  | union (e f : Expr)
  /-- Subtract the second relation from the first. -/
  | diff (e f : Expr)
  /-- Follow the first relation and then the second. -/
  | comp (e f : Expr)

namespace Expr

variable {X : Type*}

/-- Interpret the one symbol by an arbitrary relation `J` on `X`. Every expression
denotes a relation on the same carrier. Union and difference act on sets of ordered
pairs. Composition uses `SetRel.comp` in left-to-right order, so `(x,z)` belongs to
the composite when some `y` satisfies `(x,y)` in the first relation and `(y,z)` in
the second.

Source: [X. Zhang, J. Van den Bussche and F. Picalausa, *On the Satisfiability
Problem for SPARQL Patterns* (§4, pp. 412–413, between Theorem 11 and
Example 12)][zhang2016sparql] (not read; unverified). -/
def eval (J : SetRel X X) : Expr → SetRel X X
  | .rel => J
  | .union e f => e.eval J ∪ f.eval J
  | .diff e f => e.eval J \ f.eval J
  | .comp e f => (e.eval J).comp (f.eval J)

/-- Translate to the calculus of relations over one letter, expressing
`e − f` there as the complement of the union of the complement of `e` with `f`. -/
def toTerm : Expr → RelationCalculus.Term Unit
  | .rel => .letter ()
  | .union e f => .union e.toTerm f.toTerm
  | .diff e f => .compl (.union (.compl e.toTerm) f.toTerm)
  | .comp e f => .comp e.toTerm f.toTerm

/-- Evaluating the translation by `RelationCalculus.Term.eval` gives the same
relation as evaluating the original expression, for every interpretation `J`. -/
theorem eval_toTerm (e : Expr) (J : SetRel X X) :
    e.toTerm.eval (fun _ => J) = e.eval J := by
  induction e <;> simp only [toTerm, RelationCalculus.Term.eval, eval, Set.compl_union,
    compl_compl, Set.sdiff_eq, *]

/-- In any output pair the first coordinate belongs to the domain of `J`
and the second to its codomain. -/
theorem endpoints (e : Expr) {J : SetRel X X} {x z : X} (h : (x, z) ∈ e.eval J) :
    x ∈ J.dom ∧ z ∈ J.cod := by
  induction e generalizing x z with
  | rel => exact ⟨SetRel.mem_dom.mpr ⟨z, h⟩, SetRel.mem_cod.mpr ⟨x, h⟩⟩
  | union e f he hf => exact Or.elim h he hf
  | diff e f he _ => exact he h.1
  | comp e f he hf =>
    obtain ⟨y, hxy, hyz⟩ := SetRel.mem_comp.mp h
    exact ⟨(he hxy).1, (hf hyz).2⟩

end Expr

end Cslib.Databases.DownwardAlgebra
