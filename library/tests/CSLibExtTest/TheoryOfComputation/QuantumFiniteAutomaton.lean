/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.QuantumFiniteAutomaton
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Tests for realtime quantum finite automata

A one-state automaton whose Kraus families are the identity and whose accepting projection is
the identity accepts every word with probability `1`. A two-state automaton that flips its
basis state on each letter, leaves it unchanged on both end-markers, and accepts on the second
basis state accepts the one-letter word with probability `1` and the empty word with probability
`0`: the letter is applied once, between the two end-markers, after the initial basis
projector. Every semantics of the two-state automaton is the one constructed, so it gives the
same acceptance probabilities.
-/

namespace CSLibExtTest.TheoryOfComputation.QuantumFiniteAutomaton

open TheoryOfComputation.QuantumFiniteAutomatonWanted
open Cslib.RealtimeA1CAWanted

example : extendInput [true, false] =
    [.marker .left, .sym true, .sym false, .marker .right] := rfl

example : extendInput ([] : List Bool) = [.marker .left, .marker .right] := rfl

/-! ### A one-state automaton that accepts every word -/

private noncomputable def oneState : RealtimeQFA Bool Unit where
  initialBasis := ()
  krausCount _ := 1
  kraus _ _ := 1
  kraus_complete _ := by simp
  accepting := 1
  rejecting := 0
  accepting_hermitian := Matrix.isHermitian_one
  rejecting_hermitian := Matrix.isHermitian_zero
  accepting_idempotent := Matrix.one_mul 1
  rejecting_idempotent := Matrix.zero_mul 0
  measurement_orthogonal := Matrix.one_mul 0
  measurement_complete := add_zero 1

private theorem oneState_acceptanceProbability (w : List Bool) :
    (quantum_finite_automaton_semantics oneState).acceptanceProbability w = 1 := by
  have h := (quantum_finite_automaton_semantics oneState).acceptance_eq w
  rw [show oneState.accepting = 1 from rfl, Matrix.one_mul,
    (quantum_finite_automaton_semantics oneState).density_trace] at h
  exact_mod_cast h

example (w : List Bool) :
    w ∈ (quantum_finite_automaton_semantics oneState).universalLanguage := by
  rw [(quantum_finite_automaton_semantics oneState).universal_eq]
  exact oneState_acceptanceProbability w

example (w : List Bool) :
    w ∈ (quantum_finite_automaton_semantics oneState).nondeterministicLanguage := by
  rw [(quantum_finite_automaton_semantics oneState).nondeterministic_eq]
  simp [oneState_acceptanceProbability]

/-! ### A two-state automaton that flips its basis state on each letter -/

-- The flip `X`: the permutation matrix of the transposition of the two basis states.
private def flip : Matrix (Fin 2) (Fin 2) ℂ :=
  (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2)).permMatrix ℂ

private theorem flip_mul_single_zero :
    flip * Matrix.single 0 0 1 * flip.conjTranspose = Matrix.single 1 1 1 := by
  simp [flip, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]

private noncomputable def flipQFA : RealtimeQFA Unit (Fin 2) where
  initialBasis := 0
  krausCount _ := 1
  kraus
    | .sym _, _ => flip
    | .marker _, _ => 1
  kraus_complete
    | .sym _ => by
      change ∑ _k : Fin 1, flip.conjTranspose * flip = 1
      rw [Fin.sum_univ_one, flip, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
        mul_inv_cancel, Matrix.permMatrix_one]
    | .marker _ => by simp
  accepting := Matrix.single 1 1 1
  rejecting := Matrix.single 0 0 1
  accepting_hermitian := by simp [Matrix.IsHermitian, Matrix.conjTranspose_single]
  rejecting_hermitian := by simp [Matrix.IsHermitian, Matrix.conjTranspose_single]
  accepting_idempotent := by simp
  rejecting_idempotent := by simp
  measurement_orthogonal := by simp
  measurement_complete := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

-- The density of the flip automaton is unchanged by an end-marker.
private theorem flipQFA_density_marker (xs : List (ExtSym Unit)) (m : EndMarker) :
    (quantum_finite_automaton_semantics flipQFA).density (xs ++ [.marker m]) =
      (quantum_finite_automaton_semantics flipQFA).density xs := by
  rw [(quantum_finite_automaton_semantics flipQFA).density_step]
  change ∑ _k : Fin 1, (1 : Matrix (Fin 2) (Fin 2) ℂ) *
      (quantum_finite_automaton_semantics flipQFA).density xs *
      (1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = _
  rw [Fin.sum_univ_one, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

private theorem flipQFA_acceptanceProbability_one_letter :
    (quantum_finite_automaton_semantics flipQFA).acceptanceProbability [()] = 1 := by
  set S := quantum_finite_automaton_semantics flipQFA
  have hd : S.density (extendInput [()]) = Matrix.single 1 1 1 := by
    rw [show extendInput [()] = ([] ++ [.marker .left]) ++ [.sym ()] ++ [.marker .right]
      from rfl, flipQFA_density_marker, S.density_step, flipQFA_density_marker,
      S.density_initial]
    change ∑ _k : Fin 1, flip * Matrix.single 0 0 1 * flip.conjTranspose = _
    rw [Fin.sum_univ_one, flip_mul_single_zero]
  have h := S.acceptance_eq [()]
  rw [hd, show flipQFA.accepting = Matrix.single 1 1 1 from rfl,
    Matrix.single_mul_single_same, mul_one, Matrix.trace_single_eq_same] at h
  exact_mod_cast h

private theorem flipQFA_acceptanceProbability_empty :
    (quantum_finite_automaton_semantics flipQFA).acceptanceProbability [] = 0 := by
  set S := quantum_finite_automaton_semantics flipQFA
  have hd : S.density (extendInput []) = Matrix.single 0 0 1 := by
    rw [show extendInput ([] : List Unit) = ([] ++ [.marker .left]) ++ [.marker .right]
      from rfl, flipQFA_density_marker, flipQFA_density_marker, S.density_initial]
    rfl
  have h := S.acceptance_eq []
  rw [hd, show flipQFA.accepting = Matrix.single 1 1 1 from rfl] at h
  simpa using h

example : [()] ∈ (quantum_finite_automaton_semantics flipQFA).universalLanguage := by
  rw [(quantum_finite_automaton_semantics flipQFA).universal_eq]
  exact flipQFA_acceptanceProbability_one_letter

example : [] ∉ (quantum_finite_automaton_semantics flipQFA).nondeterministicLanguage := by
  rw [(quantum_finite_automaton_semantics flipQFA).nondeterministic_eq]
  simp [flipQFA_acceptanceProbability_empty]

/-! ### Uniqueness of the semantics -/

example (S : RealtimeQFASemantics flipQFA) : S = quantum_finite_automaton_semantics flipQFA :=
  Subsingleton.elim _ _

example (S : RealtimeQFASemantics flipQFA) : S.acceptanceProbability [()] = 1 := by
  rw [Subsingleton.elim S (quantum_finite_automaton_semantics flipQFA)]
  exact flipQFA_acceptanceProbability_one_letter

end CSLibExtTest.TheoryOfComputation.QuantumFiniteAutomaton
