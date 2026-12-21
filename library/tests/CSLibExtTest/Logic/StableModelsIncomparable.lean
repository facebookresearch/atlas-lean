/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logic.StableModelsIncomparable

/-!
# Tests for stable-model incomparability

These examples use
`MetaMathlibExt.Logic.StableModelsIncomparableWanted.isAntichain_stableModels` to exclude
inclusion between distinct stable models and to identify a stable model comparable with
the stable model of a positive dependency chain.

## Test programs

- `CSLibExtTest.Logic.StableModelsIncomparable.choiceProgram` has two mutually
  default-negated atoms, with stable models `{0}` and `{1}`.
- `CSLibExtTest.Logic.StableModelsIncomparable.chainProgram` has a fact and two positive
  dependencies, with stable model `{0, 1, 2}`.
- `CSLibExtTest.Logic.StableModelsIncomparable.choice_zero_stable` and
  `CSLibExtTest.Logic.StableModelsIncomparable.choice_one_stable` establish the two
  stable models used to test both directions of incomparability.
- `CSLibExtTest.Logic.StableModelsIncomparable.chain_stable` establishes the model
  used in the inclusion-to-equality examples.

## References

- V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.),
  *Principles of Knowledge Representation*, CSLI Publications, 1996, pp. 69–127,
  https://www.cs.utexas.edu/~vl/papers/flp.ps, Proposition 3.1.
- P. Hitzler, *Operator-based semantics for logic programs*, lecture notes, TU Dresden,
  winter semester 2004/05, https://people.cs.ksu.edu/~hitzler/topics/teaching/ws04/plecture.pdf,
  Theorem 2.25(i) (the Gelfond–Lifschitz operator is antitonic).
-/

namespace CSLibExtTest.Logic.StableModelsIncomparable

open MetaMathlibExt.Complexity.NPComplete.StableModelExistence
open MetaMathlibExt.Logic.StableModelsIncomparableWanted
open Cslib.Algorithms.SAT.Horn (close)

private def choiceProgram : StableModelExistenceInstance := [(0, [], [1]), (1, [], [0])]

private def chainProgram : StableModelExistenceInstance := [(0, [], []), (1, [0], []), (2, [1], [])]

example : reduct choiceProgram {0} = [[(0, true)]] := by decide

example : reduct choiceProgram {1} = [[(1, true)]] := by decide

private theorem choice_zero_stable : IsStableModel choiceProgram {0} := by
  have hr : reduct choiceProgram {0} = [[(0, true)]] := by decide
  unfold IsStableModel
  rw [hr, close.eq_1, ite_eq_right (by decide), close.eq_1, ite_eq_left (by decide)]
  decide

private theorem choice_one_stable : IsStableModel choiceProgram {1} := by
  have hr : reduct choiceProgram {1} = [[(1, true)]] := by decide
  unfold IsStableModel
  rw [hr, close.eq_1, ite_eq_right (by decide), close.eq_1, ite_eq_left (by decide)]
  decide

example : ¬ ({0} : Finset ℕ) ⊆ {1} ∧ ¬ ({1} : Finset ℕ) ⊆ {0} := by
  have h := isAntichain_stableModels choiceProgram
  constructor
  · intro hsub
    have heq := h.eq choice_zero_stable choice_one_stable hsub
    exact (by decide : ({0} : Finset ℕ) ≠ {1}) heq
  · intro hsub
    have heq := h.eq choice_one_stable choice_zero_stable hsub
    exact (by decide : ({1} : Finset ℕ) ≠ {0}) heq

private theorem chain_stable : IsStableModel chainProgram {0, 1, 2} := by
  have hr : reduct chainProgram {0, 1, 2} =
      [[(0, true)], [(1, true), (0, false)], [(2, true), (1, false)]] := by decide
  unfold IsStableModel
  rw [hr, close.eq_1, ite_eq_right (by decide), close.eq_1, ite_eq_right (by decide),
    close.eq_1, ite_eq_right (by decide), close.eq_1, ite_eq_left (by decide)]
  decide

example (M : Finset ℕ) (hM : IsStableModel chainProgram M)
    (hsub : M ⊆ {0, 1, 2}) : M = {0, 1, 2} :=
  (isAntichain_stableModels chainProgram).eq hM chain_stable hsub

example (M : Finset ℕ) (hM : IsStableModel chainProgram M)
    (hsub : ({0, 1, 2} : Finset ℕ) ⊆ M) : M = {0, 1, 2} :=
  (isAntichain_stableModels chainProgram).eq' hM chain_stable hsub

end CSLibExtTest.Logic.StableModelsIncomparable
