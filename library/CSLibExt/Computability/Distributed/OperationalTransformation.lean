/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic

/-!
# Operational transformation convergence conditions

Primitive updates are partial maps on a shared state. A supplied concurrency relation
identifies operations issued in a common context. The two convergence conditions compare,
respectively, final states after two updates and a third operation transformed along two paths.
These definitions do not specify how replicas deliver or integrate remote operations.

## References

- A. Imine, M. Rusinowitch, G. Oster, and P. Molli, *Formal design and verification of
  operational transformation algorithms for copies convergence*, Theor. Comput. Sci. 351
  (2006), 167–183, <https://doi.org/10.1016/j.tcs.2005.09.066>, §§2.2–2.3.
-/

@[expose] public section

namespace Cslib.Distributed.OperationalTransformation

/-- A shared object with partial primitive updates and a symmetric relation identifying
concurrent operations issued from a common state.
Source: Imine–Rusinowitch–Oster–Molli (2006), §2.2, Definitions 2.3–2.5 and 2.9. -/
structure System (State Op : Type*) where
  /-- Apply one operation, returning `none` when its precondition fails. -/
  step : State → Op → Option State
  /-- The pair of operations is concurrent in the given state. -/
  concurrent : State → Op → Op → Prop
  /-- Concurrency does not depend on the order in which the two operations are named. -/
  concurrent_symm : ∀ s a b, concurrent s a b → concurrent s b a

variable {State Op : Type*} (M : System State Op)

/-- Execute a history in list order, returning `none` as soon as an operation is illegal.
Source: Imine–Rusinowitch–Oster–Molli (2006), §2.2, Definitions 2.4–2.5. -/
def System.runFrom (s : State) (h : List Op) : Option State :=
  h.foldlM M.step s

/-- A history is legal in a state if it executes successfully from that state.
Source: Imine–Rusinowitch–Oster–Molli (2006), §2.2, Definition 2.5. -/
def System.LegalFrom (s : State) (h : List Op) : Prop := ∃ t, M.runFrom s h = some t

/-- Equivalent histories have equal lengths and legal executions with the same resulting state.
Two illegal histories are not equivalent just because both fail.
Source: Imine–Rusinowitch–Oster–Molli (2006), §2.2, Definition 2.6. -/
def System.Equivalent (s : State) (h k : List Op) : Prop :=
  h.length = k.length ∧ ∃ t, M.runFrom s h = some t ∧ M.runFrom s k = some t

/-- The original operations are concurrent and individually legal in their common state.
Source: Imine–Rusinowitch–Oster–Molli (2006), §2.2, Definition 2.9. -/
def System.PairContext (s : State) (a b : Op) : Prop :=
  M.concurrent s a b ∧ M.LegalFrom s [a] ∧ M.LegalFrom s [b]

/-- Swapping the original operations does not change whether they share a concurrent context.
Source: Imine–Rusinowitch–Oster–Molli (2006), §2.2, Definition 2.9, for the common context;
the equivalence is derived here from symmetry of concurrency. -/
theorem System.pairContext_swap {s : State} {a b : Op} :
    M.PairContext s a b ↔ M.PairContext s b a :=
  ⟨fun ⟨hc, ha, hb⟩ => ⟨M.concurrent_symm s a b hc, hb, ha⟩,
    fun ⟨hc, hb, ha⟩ => ⟨M.concurrent_symm s b a hc, ha, hb⟩⟩

/-- The three original operations are pairwise concurrent and legal in the same state.
Source: Imine–Rusinowitch–Oster–Molli (2006), §2.2, Definitions 2.9 and 2.12. -/
def System.TripleContext (s : State) (a b c : Op) : Prop :=
  M.PairContext s a b ∧ M.PairContext s c a ∧ M.PairContext s c b

/-- The transformed remote operation is legal after the original local operation executes.
The condition only constrains the function on admissible concurrent pairs.
Source: Imine–Rusinowitch–Oster–Molli (2006), §2.2, Definition 2.9. -/
def System.LegalTransformation (transform : Op → Op → Op) : Prop :=
  ∀ s a b t, M.PairContext s a b → M.step s b = some t →
    M.LegalFrom t [transform a b]

/-- Transform one operation through a history, from its first operation to its last.
Source: Imine–Rusinowitch–Oster–Molli (2006), §2.3, Definition 2.13, the single-operation case. -/
def transformThrough (transform : Op → Op → Op) (a : Op) (h : List Op) : Op :=
  h.foldl transform a

/-- The two possible original-first, transformed-second histories are equivalent at this state.
Source: Imine–Rusinowitch–Oster–Molli (2006), §2.2, Definition 2.11. -/
def System.C1At (transform : Op → Op → Op) (s : State) (a b : Op) : Prop :=
  M.Equivalent s [a, transform b a] [b, transform a b]

/-- C1 requires the two histories of `C1At` to agree for every admissible pair.
Source: Imine–Rusinowitch–Oster–Molli (2006), §2.2, Definition 2.11. -/
def System.C1 (transform : Op → Op → Op) : Prop :=
  ∀ s a b, M.PairContext s a b → M.C1At transform s a b

/-- If both two-site executions succeed, C1 for that pair is equivalent to equality of their
final states. Both histories already have length two.
Source: Imine–Rusinowitch–Oster–Molli (2006), §2.2, Definitions 2.6 and 2.11, for the two
histories and their equivalence; the final-state criterion under these hypotheses is
derived here. -/
theorem System.c1At_iff_final_states_eq {transform : Op → Op → Op} {s x y : State} {a b : Op}
    (ha : M.runFrom s [a, transform b a] = some x)
    (hb : M.runFrom s [b, transform a b] = some y) : M.C1At transform s a b ↔ x = y := by
  constructor
  · rintro ⟨_, t, ht, ht'⟩
    exact Option.some.inj (ha.symm.trans (ht.trans (ht'.symm.trans hb)))
  · rintro rfl
    exact ⟨rfl, x, ha, hb⟩

/-- The nested transformations of the third operation agree along the two histories.
Source: Imine–Rusinowitch–Oster–Molli (2006), §2.2, Definition 2.12. -/
def C2At (transform : Op → Op → Op) (a b c : Op) : Prop :=
  transform (transform c a) (transform b a) = transform (transform c b) (transform a b)

/-- C2 requires this equality for all three operations in a common context.
This is an algebraic condition, not a theorem about a particular delivery algorithm.
Source: Imine–Rusinowitch–Oster–Molli (2006), §2.2, Definition 2.12. -/
def System.C2 (transform : Op → Op → Op) : Prop :=
  ∀ s a b c, M.TripleContext s a b c → C2At transform a b c

/-- The nested equation for C2 is the equality obtained by transforming through the two
length-two histories of C1.
Source: Imine–Rusinowitch–Oster–Molli (2006), Definitions 2.12–2.13, for the nested equation
and transformation along a history; their equivalence in this formulation is derived here. -/
theorem c2At_iff_transformThrough_eq (transform : Op → Op → Op) (a b c : Op) :
    C2At transform a b c ↔
      transformThrough transform c [a, transform b a] =
        transformThrough transform c [b, transform a b] := Iff.rfl

end Cslib.Distributed.OperationalTransformation
