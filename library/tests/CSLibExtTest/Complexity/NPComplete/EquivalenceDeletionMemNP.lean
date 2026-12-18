/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.EquivalenceDeletionMemNP

/-!
# EQUIVALENCE DELETION belongs to NP: tests

The theorem in the form stated for the problem; the check of certificates on small instances; the
verifier on encodings, including a certificate that writes a variable in a noncanonical way; and a
no-instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.EquivalenceDeletionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.EquivalenceDeletion

-- The theorem, in the form stated for the problem.
example : equivalenceDeletionDec ∈ Cslib.Complexity.NP :=
  equivalenceDeletion_mem_NP

-- `x₀ ≡ x₁` and `x₀ ≡ ¬x₁`: every assignment violates one of them.
private abbrev pair (K : ℕ) : EquivalenceDeletionInstance :=
  (2, [((0, true), (1, true)), ((0, true), (1, false))], K)

-- With `x₀` and `x₁` true, the first is kept and the second deleted.
example : check (pair 1) ([0, 1], [true, false]) = true := by decide

-- Keeping the violated equivalence is rejected.
example : check (pair 1) ([0, 1], [true, true]) = false := by decide

-- Deleting both needs `K = 2`.
example : check (pair 1) ([0, 1], [false, false]) = false := by decide

example : check (pair 2) ([0, 1], [false, false]) = true := by decide

-- The bits must match the equivalences one for one.
example : check (pair 1) ([0, 1], [true]) = false := by decide

-- The verifier on encodings.
example :
    verify (bitEncode (pair 1), bitEncode (([0, 1], [true, false]) : Certificate)) = true := by
  decide +kernel

example :
    verify (bitEncode (pair 1), bitEncode (([0, 1], [true, true]) : Certificate)) = false := by
  decide +kernel

-- The payload `[false]` decodes to `2`, whose canonical payload is `[false, true]`.
example : Computability.decodeNat [false] = 2 ∧ Computability.encodeNat 2 = [false, true] := by
  decide

-- A certificate that lists the true variable `2` as `[false]` is accepted for `x₂ ≡ ¬x₁`, whose
-- encoding writes `2` as `[false, true]`.
example : verify (bitEncode ((3, [((2, true), (1, false))], 1) : EquivalenceDeletionInstance),
    delimit (delimit [false]) ++ bitEncode [true]) = true := by
  decide +kernel

-- `x₀ ≡ ¬x₀` twice: every assignment violates both, so the bound `1` gives a no-instance.
example : equivalenceDeletionDec
    (bitEncode ((1, [((0, true), (0, false)), ((0, true), (0, false))], 1) :
      EquivalenceDeletionInstance)) = false := by
  have h : ¬ EquivalenceDeletionFeasible ((1, [((0, true), (0, false)), ((0, true), (0, false))],
      1) : EquivalenceDeletionInstance) := by
    rintro ⟨assign, -, kept, hsub, hlen, hsat⟩
    have hk : kept = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun e he => ?_
      have hs := hsat e he
      have heC := hsub.subset he
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at heC
      subst heC
      simp only [EquivSatisfied, Cslib.Logic.LegacyPL.CNFLiteral.satisfies_def] at hs
      cases assign.getD 0 false <;> simp at hs
    subst hk
    simp at hlen
  simp [equivalenceDeletionDec, bitDecode_bitEncode, h]

end CSLibExtTest.Complexity.NPComplete.EquivalenceDeletionMemNP
