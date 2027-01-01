/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.Tree.PortTerms
import Mathlib.Tactic.FinCases

/-! # Tests for terms over a ranked alphabet and equivalence relative to a tree language -/

namespace Cslib.Automata.TreeTerms

open FirstOrder FirstOrder.Language

private inductive Sym : ℕ → Type where
  | c : Sym 0
  | a : Sym 2

private abbrev L : Language where
  Functions := Sym
  Relations := fun _ ↦ Empty

/-- The leaf `c`, a tree over the alphabet. -/
private def leaf : L.Term Empty :=
  .func Sym.c ![]

/-- The binary term `a(*, *)`. -/
private def fork : PortTree L :=
  .func (Sum.inl Sym.a) ![port, port]

/-- The unary term `a(*, c)`. -/
private def leftHole : PortTree L :=
  .func (Sum.inl Sym.a) ![port, ofTree leaf]

private theorem leaf_mem : ofTree leaf ∈ terms L 0 := by
  rw [← range_ofTree]
  exact ⟨leaf, rfl⟩

/-- The term `a(*, *)` has two ports. -/
private theorem fork_mem : fork ∈ terms L 2 := by
  rw [mem_terms_iff, fork, numPorts_func, Fin.sum_univ_two]
  simp

/-- The term `a(*, c)` has one port. -/
private theorem leftHole_mem : leftHole ∈ terms L 1 := by
  have h0 : numPorts (ofTree leaf) = 0 := mem_terms_iff.mp leaf_mem
  rw [mem_terms_iff, leftHole, numPorts_func, Fin.sum_univ_two]
  simp [h0]

/-- Filling both ports of `a(*, *)` with trees gives a term without ports. -/
example : substPorts fork ![ofTree leaf, ofTree leaf] ∈ terms L 0 := by
  have h0 : numPorts (ofTree leaf) = 0 := mem_terms_iff.mp leaf_mem
  rw [mem_terms_iff, numPorts_substPorts fork_mem, Fin.sum_univ_two]
  simp [h0]

/-- Filling the ports of `a(*, *)` with the unary term `a(*, c)` and the tree `c` gives a unary
term. -/
example : substPorts fork ![leftHole, ofTree leaf] ∈ terms L 1 := by
  have h0 : numPorts (ofTree leaf) = 0 := mem_terms_iff.mp leaf_mem
  have h1 : numPorts leftHole = 1 := mem_terms_iff.mp leftHole_mem
  rw [mem_terms_iff, numPorts_substPorts fork_mem, Fin.sum_univ_two]
  simp [h0, h1]

/-- Substitution fills the ports from left to right: two different fillers of `a(*, *)` land in
order, `a(*, *)(c, a(*, c)) = a(c, a(*, c))`. -/
example :
    substPorts fork ![ofTree leaf, leftHole] = .func (Sum.inl Sym.a) ![ofTree leaf, leftHole] := by
  have h0 : (Finset.Iio (0 : Fin 2)) = ∅ := by decide
  have h1 : (Finset.Iio (1 : Fin 2)) = {0} := by decide
  rw [substPorts_eq_fillFrom, fork, fillFrom_func]
  congr 1
  funext i
  fin_cases i
  · simp [h0]
  · simp [h1]

/-- Nested ports are numbered from left to right across the whole term:
`a(a(*, *), *)(t₁, t₂, t₃) = a(a(t₁, t₂), t₃)` for any three fillers; with different ones this
fixes their order. -/
example (t₁ t₂ t₃ : PortTree L) :
    substPorts (.func (Sum.inl Sym.a) ![fork, port]) ![t₁, t₂, t₃] =
      .func (Sum.inl Sym.a) ![.func (Sum.inl Sym.a) ![t₁, t₂], t₃] := by
  have hfork : numPorts fork = 2 := mem_terms_iff.mp fork_mem
  have h0 : (Finset.Iio (0 : Fin 2)) = ∅ := by decide
  have h1 : (Finset.Iio (1 : Fin 2)) = {0} := by decide
  rw [substPorts_eq_fillFrom, fillFrom_func]
  congr 1
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [fork, fillFrom_func]
    congr 1
    funext j
    fin_cases j
    · simp [h0]
    · simp [h0, h1]
  · simp [h1, hfork]

/-- Equivalence relative to any tree language is reflexive on binary terms. -/
example (T : Set (L.Term Empty)) (t : terms L 2) : LEquivalent T t t :=
  (lEquivalent_iff T t t).2 fun _ _ _ => Iff.rfl

/-- Relative to the language of all trees, any two binary terms are equivalent. -/
example (t t' : terms L 2) : LEquivalent Set.univ t t' := by
  rw [lEquivalent_iff]
  intro s hs ss
  have hmem : ∀ u ∈ terms L 0, u ∈ ofTree '' (Set.univ : Set (L.Term Empty)) := by
    intro u hu
    rw [← range_ofTree] at hu
    obtain ⟨τ, rfl⟩ := hu
    exact ⟨τ, trivial, rfl⟩
  have hfill : ∀ r ∈ terms L 2, substPorts s ![substPorts r (ofTree ∘ ss)] ∈ terms L 0 := by
    intro r hr
    have hz : ∀ i, numPorts ((ofTree ∘ ss) i) = 0 := fun i => by
      have : ofTree (ss i) ∈ terms L 0 := by rw [← range_ofTree]; exact ⟨ss i, rfl⟩
      exact mem_terms_iff.mp this
    have hr0 : numPorts (substPorts r (ofTree ∘ ss)) = 0 := by
      rw [numPorts_substPorts hr]
      exact Finset.sum_eq_zero fun i _ => hz i
    rw [mem_terms_iff, numPorts_substPorts hs]
    simp [hr0]
  exact ⟨fun _ => hmem _ (hfill t'.1 t'.2), fun _ => hmem _ (hfill t.1 t.2)⟩

end Cslib.Automata.TreeTerms
