/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.QuantifiedCSP

/-!
# Tests for quantified constraint satisfaction

On the edge template `K₂ = graphTemplate 2 [(0, 1)]`, the sentence `∀ x₀ ∃ x₁ E(x₀, x₁)` is true
and `∃ x₀ ∀ x₁ E(x₀, x₁)` is false; on `K₂ + 1` the first one is false, as the new element has no
edge, while `∃ x₀ ∃ x₁ E(x₀, x₁)` stays true. `qcspDec` accepts the encoding of a true sentence
and rejects the encodings of a false sentence, of a pair whose prefix leaves a variable
unquantified, of a pair over another signature, and of the sentence with no variables. The
relations of the Boolean 3-clause template are `{0, 1}³ \ {t}`, and small quantified 3-CNF
formulas get their expected values. `addIsolatedElement` keeps templates well formed and its new
element appears in no relation; with the empty domain, `CSP(A)` rejects every bitstring while
`QCSP(A + 1)` accepts `∃ x₀ ⊤`, so that no reduction from `QCSP(A + 1)` to `CSP(A)` exists.
-/

namespace CSLibExtTest.Computability.Complexity.QuantifiedCSP

open MetaMathlibExt.Complexity.CSP MetaMathlibExt.Complexity.QCSP
open MetaMathlibExt.BitstringEncoding

/-- The edge template `K₂`, one binary relation listing `(0, 1)` and `(1, 0)`. -/
abbrev K2 : FinRelStruct := graphTemplate 2 [(0, 1)]

/-- The matrix `E(x₀, x₁)`: two variables and one atom. -/
abbrev edge01 : FinRelStruct := ([2], 2, [[[0, 1]]])

-- With the empty prefix, evaluation is the homomorphism condition.
example (A X : FinRelStruct) (i : ℕ) (f : ℕ → ℕ) : EvalQCSP A X [] i f ↔ IsHom X A f :=
  Iff.rfl

-- `∀ x₀ ∃ x₁ E(x₀, x₁)` holds in `K₂`.
example : EvalQCSP K2 edge01 [false, true] 0 (fun _ ↦ 0) := by
  simp only [EvalQCSP, IsHom]
  decide

-- `∃ x₀ ∀ x₁ E(x₀, x₁)` fails in `K₂`: the order of the quantifiers matters.
example : ¬ EvalQCSP K2 edge01 [true, false] 0 (fun _ ↦ 0) := by
  simp only [EvalQCSP, IsHom]
  decide

-- `∀ x₀ ∃ x₁ E(x₀, x₁)` fails in `K₂ + 1`: the new element `2` has no edge.
example : ¬ EvalQCSP (addIsolatedElement K2) edge01 [false, true] 0 (fun _ ↦ 0) := by
  simp only [EvalQCSP, IsHom, addIsolatedElement]
  decide

-- `∃ x₀ ∃ x₁ E(x₀, x₁)` holds in `K₂ + 1`.
example : EvalQCSP (addIsolatedElement K2) edge01 [true, true] 0 (fun _ ↦ 0) := by
  simp only [EvalQCSP, IsHom, addIsolatedElement]
  decide

-- `qcspDec` accepts the encoding of `∀ x₀ ∃ x₁ E(x₀, x₁)` for `K₂`.
example : qcspDec K2 (bitEncode (([false, true], edge01) : List Bool × FinRelStruct)) = true := by
  simp only [qcspDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold StructWellFormed SigWellFormed; decide, rfl, rfl, ?_⟩
  simp only [EvalQCSP, IsHom]
  decide

-- `qcspDec` rejects the encoding of `∃ x₀ ∀ x₁ E(x₀, x₁)` for `K₂`.
example : qcspDec K2 (bitEncode (([true, false], edge01) : List Bool × FinRelStruct)) = false := by
  simp only [qcspDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, -, -, h⟩
  simp only [EvalQCSP, IsHom] at h
  revert h
  decide

-- A prefix that leaves the variable `x₁` unquantified is rejected.
example : qcspDec K2 (bitEncode (([true], edge01) : List Bool × FinRelStruct)) = false := by
  simp only [qcspDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, -, h, -⟩
  exact absurd h (by decide)

-- A matrix over another signature is rejected.
example : qcspDec K2 (bitEncode (([true], (([1], 1, [[]]) : FinRelStruct)) :
    List Bool × FinRelStruct)) = false := by
  simp only [qcspDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, h, -, -⟩
  exact absurd h (by decide)

-- The sentence with no variables (an empty prefix and no atoms) is rejected.
example : qcspDec K2 (bitEncode (([], (([2], 0, [[]]) : FinRelStruct)) :
    List Bool × FinRelStruct)) = false := by
  simp only [qcspDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨h, -, -, -⟩
  exact absurd h.2.1 (lt_irrefl 0)

-- The relation of the symbol `0` is `{0, 1}³ \ {(0, 0, 0)}`, the clause `x₁ ∨ x₂ ∨ x₃`, and that
-- of the symbol `7` is `{0, 1}³ \ {(1, 1, 1)}`, the clause `¬x₁ ∨ ¬x₂ ∨ ¬x₃`.
example : boolean3ClauseTemplate.2.2.getD 0 [] =
    [[0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]] := by
  decide

example : boolean3ClauseTemplate.2.2.getD 7 [] =
    [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0]] := by
  decide

/-- The 3-CNF matrix `(x₀ ∨ x₁ ∨ x₁) ∧ (¬x₀ ∨ ¬x₁ ∨ ¬x₁)` over the Boolean 3-clause relations. -/
abbrev xorMatrix : FinRelStruct :=
  (List.replicate 8 3, 2, [[[0, 1, 1]], [], [], [], [], [], [], [[0, 1, 1]]])

-- `∀ x₀ ∃ x₁ (x₀ ∨ x₁ ∨ x₁) ∧ (¬x₀ ∨ ¬x₁ ∨ ¬x₁)` is true: take `x₁ = ¬x₀`.
example : EvalQCSP boolean3ClauseTemplate xorMatrix [false, true] 0 (fun _ ↦ 0) := by
  simp only [EvalQCSP, IsHom, boolean3ClauseTemplate]
  decide

-- `∃ x₀ ∀ x₁ (x₀ ∨ x₁ ∨ x₁) ∧ (¬x₀ ∨ ¬x₁ ∨ ¬x₁)` is false: take `x₁ = x₀`.
example : ¬ EvalQCSP boolean3ClauseTemplate xorMatrix [true, false] 0 (fun _ ↦ 0) := by
  simp only [EvalQCSP, IsHom, boolean3ClauseTemplate]
  decide

-- `K₂ + 1` is the template `([2], 3, …)` with the same edge list.
example : addIsolatedElement K2 = ([2], 3, [[[0, 1], [1, 0]]]) := rfl

/-- `K₂` is a well-formed template. -/
theorem templateWellFormed_K2 : TemplateWellFormed K2 := by
  unfold TemplateWellFormed StructWellFormed SigWellFormed
  decide

example : TemplateWellFormed (addIsolatedElement K2) :=
  templateWellFormed_addIsolatedElement templateWellFormed_K2

-- The new element `2` of `K₂ + 1` is an entry of no edge.
example (t : List ℕ) (ht : t ∈ (addIsolatedElement K2).2.2.getD 0 []) : 2 ∉ t :=
  notMem_of_mem_addIsolatedElement templateWellFormed_K2 ht

/-- A template with the empty domain and one unary relation, necessarily empty. It is not well
formed. -/
abbrev emptyDomain : FinRelStruct := ([1], 0, [[]])

example : ¬ TemplateWellFormed emptyDomain := by
  unfold TemplateWellFormed StructWellFormed SigWellFormed
  decide

/-- `CSP` of the empty-domain template rejects every bitstring. -/
theorem cspDec_emptyDomain (x : List Bool) : cspDec emptyDomain x = false := by
  unfold cspDec
  split
  · simp only [decide_eq_false_iff_not]
    rintro ⟨-, hpos, -, f, hf, -, -⟩
    exact absurd (hf 0 hpos) (Nat.not_lt_zero _)
  · rfl

/-- `QCSP` of the `+ 1` template of the empty-domain template accepts `∃ x₀ ⊤`, a sentence with
one variable and no atoms. -/
theorem qcspDec_addIsolatedElement_emptyDomain :
    qcspDec (addIsolatedElement emptyDomain)
      (bitEncode (([true], (([1], 1, [[]]) : FinRelStruct)) : List Bool × FinRelStruct)) =
        true := by
  simp only [qcspDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold StructWellFormed SigWellFormed; decide, rfl, rfl, ?_⟩
  simp only [EvalQCSP, IsHom, addIsolatedElement]
  decide

-- So no function at all, polynomial-time or not, reduces `QCSP(A + 1)` to `CSP(A)` for the
-- empty-domain template `A`.
example : ¬ Cslib.Complexity.PolyManyOneRed (qcspDec (addIsolatedElement emptyDomain))
    (cspDec emptyDomain) := by
  rintro ⟨r, -, hr⟩
  have h := hr (bitEncode (([true], (([1], 1, [[]]) : FinRelStruct)) : List Bool × FinRelStruct))
  rw [qcspDec_addIsolatedElement_emptyDomain, cspDec_emptyDomain] at h
  exact Bool.noConfusion h

end CSLibExtTest.Computability.Complexity.QuantifiedCSP
