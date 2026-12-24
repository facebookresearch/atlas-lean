/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.OptimalLeftDeepJoinTreeCrossProductsMemNP
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Logic.Equiv.Basic

/-! # Tests of the left-deep join verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.OptimalLeftDeepJoinTreeCrossProducts

open MetaMathlibExt.BitstringEncoding

example : optimalLeftDeepJoinTreeCrossProductsDec ∈ Cslib.Complexity.NP :=
  optimalLeftDeepJoinTreeCrossProducts_mem_NP

private def check (i : OptimalLeftDeepJoinTreeCrossProductsInstance) (order : List ℕ) : Bool :=
  verify (bitEncode i, bitEncode order)

-- Use the verifier's specifications at the framing boundary rather than unfolding other modules.
private theorem check_spec (i : OptimalLeftDeepJoinTreeCrossProductsInstance) (order : List ℕ) :
    check i order ↔ (WellFormed i ∧ ValidOrder i order) ∧
      withinBound (bitEncode i) (bitEncode order) := by
  simp only [check, verify, bitDecode_bitEncode, Option.isSome_some, Bool.and_eq_true, true_and]
  rw [wellFormedRaw_spec (bitDecode_bitEncode i),
    orderRaw_spec (bitDecode_bitEncode i) (bitDecode_bitEncode order)]

private theorem check_perm {i : OptimalLeftDeepJoinTreeCrossProductsInstance} {order : List ℕ}
    (π : Equiv.Perm (Relation i)) (h : List.ofFn (Fin.val ∘ π) = order) (hi : WellFormed i) :
    check i order ↔ cOut i π ≤ i.2.2 := by
  subst order
  rw [check_spec, withinBound_spec (bitDecode_bitEncode i) (bitDecode_bitEncode _) hi]
  simp only [hi, perm_validOrder, and_self, true_and]

private theorem rejects_malformed {i : OptimalLeftDeepJoinTreeCrossProductsInstance}
    (order : List ℕ) (hi : ¬ WellFormed i) : check i order = false := by
  apply Bool.eq_false_iff.mpr
  exact fun h => hi ((check_spec i order).mp h).1.1

private abbrev three : OptimalLeftDeepJoinTreeCrossProductsInstance :=
  ([2, 3, 5], [(0, 1, 1, 2), (1, 2, 1, 3)], 8)

-- With these selectivities the cost is 8 in the first order and 10 in the second.
example : check three [0, 1, 2] = true := by
  exact (check_perm (Equiv.refl (Relation three)) rfl (by simp [WellFormed])).mpr (by decide +kernel)

example : check three [1, 2, 0] = false := by
  let π : Equiv.Perm (Relation three) := (Equiv.swap 0 1).trans (Equiv.swap 0 2)
  apply Bool.eq_false_iff.mpr
  exact fun h => (by decide +kernel : ¬ cOut three π ≤ three.2.2)
    ((check_perm π rfl (by simp [WellFormed])).mp h)

-- A one-relation tree costs zero. A repeated index does not certify a permutation.
example : check ([5], [], 0) [0] = true := by
  apply (check_perm (Equiv.refl _) rfl (by simp [WellFormed])).mpr
  decide +kernel

example : check ([1, 1], [], 9) [0, 0] = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have ho := ((check_spec _ _).mp h).1.2
  simp [ValidOrder] at ho

-- A positive fractional cost cannot pass a zero bound.
example : check ([1, 1], [(0, 1, 1, 2)], 0) [0, 1] = false := by
  let i : OptimalLeftDeepJoinTreeCrossProductsInstance := ([1, 1], [(0, 1, 1, 2)], 0)
  apply Bool.eq_false_iff.mpr
  intro h
  exact (by decide +kernel : ¬ cOut i (Equiv.refl _) ≤ i.2.2)
    ((check_perm (Equiv.refl _) rfl (by simp [i, WellFormed])).mp h)

-- Reject both a zero denominator and duplicate selectivity keys.
example : check ([1, 1], [(0, 1, 1, 0)], 9) [0, 1] = false :=
  rejects_malformed _ (by simp [WellFormed])

example : check ([1, 1], [(0, 1, 1, 2), (0, 1, 1, 3)], 9) [0, 1] = false :=
  rejects_malformed _ (by simp [WellFormed])

example : verify ([true], []) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.OptimalLeftDeepJoinTreeCrossProducts
