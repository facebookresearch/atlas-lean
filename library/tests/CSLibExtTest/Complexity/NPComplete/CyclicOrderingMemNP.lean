/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CyclicOrderingMemNP

/-!
# CYCLIC ORDERING NP membership tests

The tests decide a yes-instance with one triple, a no-instance that asks for both orientations of
the same three elements, a malformed instance and an undecodable bit string, and they extract the
verifier that NP membership provides. They also decode an instance whose element `2` is written
`[false]`, a binary form other than the canonical `[false, true]`, and check that the verifier
accepts it as it accepts the canonical encoding.

`rejects_all` is adapted from the rejection argument of the membership tests of CONJUNCTIVE BOOLEAN
QUERY (`CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`), and the yes-instance
`one` with its witness from the CYCLIC ORDERING definition tests
(`CSLibExtTest.Complexity.NPComplete.CyclicOrderingDefs`).
-/

namespace CSLibExtTest.Complexity.NPComplete.CyclicOrderingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CyclicOrdering

-- Three elements and the triple `(0, 1, 2)`, which the identity puts in cyclic order.
private abbrev one : CyclicOrderingInstance := (3, [(0, 1, 2)])

-- Three elements and the triples `(0, 1, 2)` and `(0, 2, 1)`, which no one-to-one map puts both in
-- cyclic order.
private abbrev both : CyclicOrderingInstance := (3, [(0, 1, 2), (0, 2, 1)])

private theorem one_accepted : cyclicOrderingDec (bitEncode one) = true := by
  classical
  simp only [cyclicOrderingDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, id, Function.injective_id, by decide⟩

private theorem both_rejected : cyclicOrderingDec (bitEncode both) = false := by
  classical
  simp only [cyclicOrderingDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, f, -, hf⟩
  have h₁ := hf 0 1 2 (by simp)
  have h₂ := hf 0 2 1 (by simp)
  simp only [Fin.lt_def] at h₁ h₂
  omega

-- Two no-instances rejected before any search: a triple with a repeated element, which makes the
-- instance malformed, and `[true]`, which encodes no instance.
example : cyclicOrderingDec (bitEncode ((3, [(0, 0, 1)]) : CyclicOrderingInstance)) = false ∧
    cyclicOrderingDec [true] = false := by
  refine ⟨?_, rfl⟩
  classical
  simp only [cyclicOrderingDec, bitDecode_bitEncode]
  exact decide_eq_false fun h => (h.1 (0, 0, 1) List.mem_cons_self).2.2.2.1 rfl

-- The instance `one` with its element `2` written `[false]`: the decoder reads a missing leading
-- bit as `1`, so `[false]` is the number `2`.
private def oneWritten : List Bool :=
  delimit [true, true] ++ delimit (delimit [] ++ (delimit [true] ++ [false]))

-- `oneWritten` is not the canonical encoding of `one`, yet decodes to it.
private theorem decode_oneWritten :
    oneWritten ≠ bitEncode one ∧ bitDecode (α := CyclicOrderingInstance) oneWritten = some one := by
  decide

private theorem oneWritten_accepted : cyclicOrderingDec oneWritten = true := by
  simpa [cyclicOrderingDec, decode_oneWritten.2] using one_accepted

-- No certificate within the bound passes the verifier on a no-instance.
private theorem rejects_all {R : List Bool × List Bool → Bool} {p : Polynomial ℕ} {x : List Bool}
    (h : ∀ x, cyclicOrderingDec x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true)
    (hx : cyclicOrderingDec x = false) (w : List Bool) (hw : w.length ≤ p.eval x.length) :
    R (x, w) = false := by
  cases hr : R (x, w) with
  | false => rfl
  | true =>
    have ha := (h x).mpr ⟨w, hw, hr⟩
    rw [hx] at ha
    contradiction

-- A verifier `R` with bound `p` for CYCLIC ORDERING accepts a certificate within the bound for both
-- encodings of `one`, and rejects every certificate within the bound for `both`.
private theorem verifier_on_tests {p : Polynomial ℕ} {R : List Bool × List Bool → Bool}
    (h : ∀ x, cyclicOrderingDec x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) :
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode one).length ∧ R (bitEncode one, w) = true) ∧
      (∃ w : List Bool, w.length ≤ p.eval oneWritten.length ∧ R (oneWritten, w) = true) ∧
      ∀ w : List Bool, w.length ≤ p.eval (bitEncode both).length → R (bitEncode both, w) = false :=
  ⟨(h _).mp one_accepted, (h _).mp oneWritten_accepted, rejects_all h both_rejected⟩

-- The verifier and bound that `cyclicOrdering_mem_NP` provides are such a pair.
example := verifier_on_tests (Classical.choose_spec (Classical.choose_spec cyclicOrdering_mem_NP)).2

end CSLibExtTest.Complexity.NPComplete.CyclicOrderingMemNP
