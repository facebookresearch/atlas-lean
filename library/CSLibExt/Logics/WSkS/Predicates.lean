/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.WSkS
import Mathlib.Data.List.Infix
import Mathlib.Data.Finset.Insert

/-!
# Definable predicates in weak monadic logic of successors

The prefix formula below uses only successor and membership atoms, not the primitive prefix
atom. The finite set of all prefixes of a word witnesses the converse implication. The set
predicates use the same weak semantics and keep all other free variables in scope.

## Reference

* H. Comon et al., [*Tree Automata Techniques and Applications*](https://inria.hal.science/hal-03367725),
  November 18, 2008, §3.3.3, pp. 88–89.
-/

@[expose] public section

namespace Cslib.Logic.WSkS.Formula

/-- Implication abbreviates the negation of the conjunction of its antecedent and the
negation of its consequent.

Sources: Comon et al., *Tree Automata Techniques and Applications* (2008), §3.3.1. -/
def impl {k n m : ℕ} (p q : Formula k n m) : Formula k n m := .neg (.conj p (.neg q))

/-- An implication is true precisely when truth of the antecedent implies truth of the consequent.

Sources: Comon et al., *Tree Automata Techniques and Applications* (2008), §§3.3.1–2. -/
@[simp] theorem realize_impl {k n m : ℕ} (p q : Formula k n m) (x : Fin n → Node k)
    (A : Fin m → Finset (Node k)) : (p.impl q).Realize x A ↔ (p.Realize x A → q.Realize x A) := by
  classical
  simp [impl, Realize]

/-- Conjoin a list of formulas, using truth (the negation of falsity) for the empty list.

Sources: Comon et al., *Tree Automata Techniques and Applications* (2008), §3.3.3
(finite conjunctions). -/
def conjoin {k n m : ℕ} : List (Formula k n m) → Formula k n m
  | [] => .neg .bot
  | p :: ps => .conj p (conjoin ps)

/-- The finite conjunction holds exactly when every formula in the list holds.

Sources: Derived here from the semantics in Comon et al., *Tree Automata Techniques and
Applications* (2008), §3.3.2. -/
@[simp] theorem realize_conjoin {k n m : ℕ} (ps : List (Formula k n m)) (x : Fin n → Node k)
    (A : Fin m → Finset (Node k)) : (conjoin ps).Realize x A ↔ ∀ p ∈ ps, p.Realize x A := by
  induction ps with
  | nil => simp [conjoin, Realize]
  | cons p ps ih => simp [conjoin, Realize, ih]

/-- The formula for `X ⊆ Y`: every node belonging to `X` belongs to `Y`.

Sources: Comon et al., *Tree Automata Techniques and Applications* (2008), §3.3.3, p. 88. -/
def subset {k n m : ℕ} (X Y : Fin m) : Formula k n m :=
  .allNode ((mem (.var 0) X).impl (mem (.var 0) Y))

/-- The subset formula defines inclusion of the two assigned finite sets.

Sources: Comon et al., *Tree Automata Techniques and Applications* (2008), §3.3.3, p. 88. -/
@[simp] theorem realize_subset {k n m : ℕ} (X Y : Fin m) (x : Fin n → Node k)
    (A : Fin m → Finset (Node k)) :
    (subset X Y).Realize x A ↔ A X ⊆ A Y := by
  simp [subset, Realize, Term.eval, Finset.subset_iff]

/-- The emptiness test says that no node belongs to the indicated set variable.

Sources: Comon et al., *Tree Automata Techniques and Applications* (2008), §3.3.3, p. 89
(emptiness; here expressed using a node quantifier). -/
def emptySet {k n m : ℕ} (X : Fin m) : Formula k n m := .allNode (.neg (.mem (.var 0) X))

/-- The emptiness test holds exactly when the selected finite set is empty.

Sources: Comon et al., *Tree Automata Techniques and Applications* (2008), §3.3.3, p. 89. -/
@[simp] theorem realize_emptySet {k n m : ℕ} (X : Fin m) (x : Fin n → Node k)
    (A : Fin m → Finset (Node k)) :
    (emptySet X).Realize x A ↔ A X = ∅ := by
  simpa [emptySet, Realize, Term.eval] using
    (Finset.eq_empty_iff_forall_notMem (s := A X)).symm

/-- The singleton test asks for a member `u` of the set to which every member is equal.

Sources: Comon et al., *Tree Automata Techniques and Applications* (2008), §3.3.3, p. 89
(singletons; here expressed using node quantifiers). -/
def singletonSet {k n m : ℕ} (X : Fin m) : Formula k n m :=
  .exNode (.conj (.mem (.var 0) X) (.allNode ((mem (.var 0) X).impl (.eq (.var 0) (.var 1)))))

/-- The singleton test holds exactly when the chosen finite set is `{u}` for some word `u`.

Sources: Comon et al., *Tree Automata Techniques and Applications* (2008), §3.3.3, p. 89. -/
@[simp] theorem realize_singletonSet {k n m : ℕ} (X : Fin m) (x : Fin n → Node k)
    (A : Fin m → Finset (Node k)) : (singletonSet X).Realize x A ↔ ∃ u, A X = {u} := by
  simp [singletonSet, Realize, Term.eval, Finset.eq_singleton_iff_unique_mem]

/-- A predecessor-closed set contains `z` whenever it contains the successor `zi`, in each
of the `k` directions. The formula contains no prefix atom.

Sources: Comon et al., *Tree Automata Techniques and Applications* (2008), §3.3.3, p. 88. -/
def predecessorClosed {k n m : ℕ} (X : Fin m) : Formula k n m :=
  .allNode (conjoin (List.ofFn fun i : Fin k =>
    (mem (.succ i (.var 0)) X).impl (mem (.var 0) X)))

/-- Predecessor closure means closure under deletion of one final letter, in any direction.

Sources: Comon et al., *Tree Automata Techniques and Applications* (2008), §3.3.3, p. 88. -/
@[simp] theorem realize_predecessorClosed {k n m : ℕ} (X : Fin m) (x : Fin n → Node k)
    (A : Fin m → Finset (Node k)) : (predecessorClosed X).Realize x A ↔
      ∀ (z : Node k) (i : Fin k), z ++ [i] ∈ A X → z ∈ A X := by
  simp [predecessorClosed, Realize, List.mem_ofFn, Term.eval]

/-- The successor-only prefix test says that every predecessor-closed finite set containing
node variable `y` contains node variable `x`.

Sources: Comon et al., *Tree Automata Techniques and Applications* (2008), §3.3.3, p. 88. -/
def prefixFromSuccessors {k n m : ℕ} (x y : Fin n) : Formula k n m :=
  .allSet ((conj (.mem (.var y) 0) (predecessorClosed 0)).impl (.mem (.var x) 0))

private theorem mem_of_append_mem {k : ℕ} {U : Finset (Node k)}
    (closed : ∀ (z : Node k) (i : Fin k), z ++ [i] ∈ U → z ∈ U) (u v : Node k)
    (h : u ++ v ∈ U) : u ∈ U := by
  induction v generalizing u with
  | nil => simpa using h
  | cons a v ih => exact closed u a (ih (u ++ [a]) (by simpa using h))

/-- The successor-only test defines precisely the reflexive prefix order. For the forward
implication it suffices to test the finite set of prefixes of `y`; the reverse implication
iterates deletion of a final letter. This also covers the root-only tree at `k = 0`.

Sources: Comon et al., *Tree Automata Techniques and Applications* (2008), §3.3.3, p. 88;
the finite-witness proof is supplied here. -/
@[simp] theorem realize_prefixFromSuccessors {k n m : ℕ} (i j : Fin n) (x : Fin n → Node k)
    (A : Fin m → Finset (Node k)) : (prefixFromSuccessors i j).Realize x A ↔ x i <+: x j := by
  simp only [prefixFromSuccessors, Realize, realize_impl, realize_predecessorClosed, Term.eval,
    Fin.cons_zero]
  constructor
  · intro h
    let U := (x j).inits.toFinset
    have hu (w : Node k) : w ∈ U ↔ w <+: x j := by simp [U, List.mem_inits]
    apply (hu _).mp
    refine h U ⟨(hu _).mpr ⟨[], List.append_nil _⟩, fun z b hz => (hu _).mpr ?_⟩
    exact (show z <+: z ++ [b] from ⟨[b], rfl⟩).trans ((hu _).mp hz)
  · rintro ⟨v, hv⟩ U ⟨hy, hU⟩
    exact mem_of_append_mem hU (x i) v (hv.symm ▸ hy)

end Cslib.Logic.WSkS.Formula
