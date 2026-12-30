/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Computability.Automata.Tree.WeightedStrongBimonoid
import Mathlib.Tactic

/-! # Tests for weighted tree automata over strong bimonoids -/

namespace Cslib.Automata

open FirstOrder
open Unification.FirstOrderTerms (Symbol)

/-! ### Strong bimonoids -/

/-- The natural numbers with addition and multiplication, a semiring with `0 ≠ 1`. -/
private instance instStrongBimonoidNat : StrongBimonoid ℕ :=
  { (inferInstance : CommSemiring ℕ) with zero_ne_one := Nat.zero_ne_one }

-- A semiring with `0 ≠ 1`, here `ℕ`, is a strong bimonoid; its operations are computable.
example : StrongBimonoid.IsComputable ℕ :=
  ⟨Primrec.nat_add.to_comp, Primrec.nat_mul.to_comp⟩

/-! ### A monadic ranked alphabet: a constant `a` and a unary symbol `f` -/

/-- One symbol of rank `0` and one of rank `1`. -/
private def L₁ : Language where
  Functions
    | 0 => Unit
    | 1 => Unit
    | _ => Empty
  Relations _ := Empty

private instance (n : ℕ) : Finite (L₁.Functions n) := by
  rcases n with _ | _ | n
  · exact inferInstanceAs (Finite Unit)
  · exact inferInstanceAs (Finite Unit)
  · exact inferInstanceAs (Finite Empty)

/-- The alphabet `L₁` has finitely many symbols, all of rank less than `2`. -/
private instance : Finite (Symbol L₁) := by
  apply finite_ranked_symbols_of_arity_lt L₁ 2
  intro n f
  rcases n with _ | _ | n
  · decide
  · decide
  · exact f.elim

/-- The constant `a`. -/
private def a : L₁.Term Empty := .func (show L₁.Functions 0 from ()) Fin.elim0

/-- The unary symbol `f` applied to a tree. -/
private def f (t : L₁.Term Empty) : L₁.Term Empty := .func (show L₁.Functions 1 from ()) ![t]

/-- One state; the constant has weight `1` and the unary symbol has weight `2`. -/
private def doubling : WeightedTreeAutomaton L₁ ℕ Unit where
  transition {k} _ _ _ := if k = 0 then 1 else 2
  rootWeight _ := 1

namespace WeightedTreeAutomaton

-- The initial algebra semantics doubles the weight at each `f`: `f (f a)` has weight `4`.
example : doubling.initialAlgebraSemantics (f (f a)) = 4 := by
  decide

-- With one state the tree `f a` has a single run, of weight `1 * 2`, times the root weight `1`.
example : doubling.runSemantics (f a) = 2 := by
  rw [runSemantics, finsum_unique]
  decide

-- The homomorphism into the vector algebra is the only map satisfying its recursive equations.
example {L : Language} {B Q : Type*} [StrongBimonoid B] [Finite (Symbol L)] [Fintype Q] [Nonempty Q]
    (A : WeightedTreeAutomaton L B Q) (g : L.Term Empty → Q → B)
    (hg : ∀ {k : ℕ} (σ : L.Functions k) (ts : Fin k → L.Term Empty),
      g (.func σ ts) = A.vectorAlgebraOp σ fun i ↦ g (ts i)) :
    g = A.vectorAlgebraHom := by
  funext t
  induction t with
  | var x => exact x.elim
  | func σ ts ih =>
    rw [hg, vectorAlgebraHom]
    exact congrArg (A.vectorAlgebraOp σ) (funext ih)

-- A weighted tree automaton is i-equivalent to itself.
example : doubling.IEquivalent doubling := rfl

/-- Two states `0` and `1`; every transition goes to the state `0` with weight `1`, and to the
state `1` with weight `0`. -/
private def toZero : WeightedTreeAutomaton L₁ ℕ (Fin 2) where
  transition _ _ q := if q = 0 then 1 else 0
  rootWeight _ := 1

-- This automaton is crisp-deterministic.
example : toZero.IsCrispDeterministic := by
  refine ⟨fun k qs σ q q' hq hq' ↦ ?_, fun k qs σ ↦ ⟨0, ⟨rfl, fun q' hq' ↦ ?_⟩, ?_⟩⟩
  · simp only [toZero, ne_eq, ite_eq_right_iff, Classical.not_imp] at hq hq'
    rw [hq.1, hq'.1]
  · simp [toZero, hq']
  · rintro q ⟨hq, -⟩
    by_contra h
    simp [toZero, h] at hq

-- The doubling automaton is bottom-up deterministic but not crisp-deterministic, since the
-- symbol `f` has transition weight `2`.
example : doubling.IsBottomUpDeterministic := fun _ _ _ _ _ _ _ ↦ Subsingleton.elim _ _

example : ¬ doubling.IsCrispDeterministic := by
  rintro ⟨-, h⟩
  obtain ⟨q, ⟨hq, -⟩, -⟩ := h (k := 1) ![()] (show L₁.Functions 1 from ())
  simp [doubling] at hq

-- A crisp-deterministic automaton is bottom-up deterministic, by definition.
example {L : Language} {B Q : Type*} [StrongBimonoid B] [Finite (Symbol L)] [Finite Q] [Nonempty Q]
    (A : WeightedTreeAutomaton L B Q) (h : A.IsCrispDeterministic) : A.IsBottomUpDeterministic :=
  h.1

end WeightedTreeAutomaton

end Cslib.Automata
