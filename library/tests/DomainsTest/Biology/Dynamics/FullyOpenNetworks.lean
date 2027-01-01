/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.FullyOpenNetworks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for fully open networks

With inflow and outflow rates `2, 3` and rate `1` for `2 X → 3 X`, the field vanishes at
both `1` and `2`. The two-species shape needs strict growth in both coordinates, and an
extra species prevents an atom even if its coefficient is zero on both sides.
-/

namespace DomainsTest.Biology.Dynamics.FullyOpenNetworks

open Domains.Biology.Dynamics.FullyOpenNetworks
open MathlibExt.Biology.Dynamics.ComplexBalanced

private def net : ReactionNetwork (Fin 1) (Fin 3) where
  src := ![![0], ![1], ![2]]
  prod := ![![1], ![0], ![3]]

private theorem fullyOpen : IsFullyOpen net := by
  intro i
  fin_cases i
  exact ⟨⟨0, by decide, by decide⟩, ⟨1, by decide, by decide⟩⟩

example : net.stoichiometricSubspace = ⊤ := stoichiometricSubspace_eq_top net fullyOpen

private theorem oneNonFlow : HasOneNonFlow net ![2] ![3] false := by
  refine ⟨by decide, ?_, ?_⟩
  · unfold IsFlowReaction
    decide
  intro c d h
  constructor
  · rintro ⟨r, rfl, rfl⟩
    fin_cases r
    · exact (h ⟨0, Or.inl ⟨by decide, by decide⟩⟩).elim
    · exact (h ⟨0, Or.inr ⟨by decide, by decide⟩⟩).elim
    · exact Or.inl ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hrev, _⟩)
    · exact ⟨2, rfl, rfl⟩
    · cases hrev

example : ¬ HasOneNonFlow net ![2] ![3] true := by
  intro h
  have hnf : ¬ IsFlowReaction ![3] ![2] := by unfold IsFlowReaction; decide
  have hrev := (h.2.2 _ _ hnf).mpr (Or.inr ⟨rfl, rfl, rfl⟩)
  unfold ReactionNetwork.Reacts at hrev
  exact (by decide : ¬ ∃ r, net.src r = ![3] ∧ net.prod r = ![2]) hrev

-- Discard the second species, its flows and the reverse reaction.
private def larger : ReactionNetwork (Fin 2) (Fin 6) where
  src := ![![0, 0], ![1, 0], ![2, 1], ![3, 0], ![0, 0], ![0, 1]]
  prod := ![![1, 0], ![0, 0], ![3, 0], ![2, 1], ![0, 1], ![0, 0]]

example : IsEmbeddedNetwork larger net := by
  refine ⟨⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩, fun j => ⟨?_, j.castLE (by decide),
    ?_, ?_⟩⟩ <;> fin_cases j <;> decide

example : HasEmbeddedAtom net := by
  refine ⟨1, 3, net, ![2], ![3], ?_, fullyOpen, oneNonFlow, ?_⟩
  · refine ⟨Function.Embedding.refl _, fun j => ⟨?_, j, rfl, rfl⟩⟩
    fin_cases j <;> decide
  · unfold IsAtomForm
    decide

example : AdmitsMultistationarity net false := by
  refine ⟨![2, 3, 1], ![1], ![2], ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩
  · intro r
    fin_cases r <;> norm_num
  · intro h
    have heq := congrFun h 0
    norm_num at heq
  · intro i
    fin_cases i
    norm_num
  · intro i
    fin_cases i
    norm_num
  all_goals
    funext i
    fin_cases i
    norm_num [ReactionNetwork.massActionField, net, Fin.sum_univ_succ, Fin.prod_univ_one]

example : IsAtomForm ![1, 1] ![2, 3] := by unfold IsAtomForm; decide
example : ¬ IsAtomForm ![1, 1] ![2, 1] := by unfold IsAtomForm; decide
example : ¬ IsAtomForm ![2, 0] ![3, 0] := by unfold IsAtomForm; decide
example : ¬ IsAtomForm ![1] ![2] := by unfold IsAtomForm; decide

end DomainsTest.Biology.Dynamics.FullyOpenNetworks
