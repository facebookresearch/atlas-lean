/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumDisjunctiveNormalFormMemNP

/-!
# MINIMUM DISJUNCTIVE NORMAL FORM NP membership tests

The tests decide four instances: the truth table of `u₀` over the variables `u₀, u₁` with one of
its rows listed twice, accepted with one disjunct; the truth table over no variable that is true
at the empty truth assignment, accepted with one empty disjunct; no truth assignment over a
thousand variables, accepted with no disjunct; and the exclusive or of `u₀` and `u₁`, rejected
with one disjunct. They then use the verifier that NP membership provides: it accepts a
certificate within its polynomial bound on two bit strings that decode to the first instance, one
of which writes `n = 2` as the noncanonical `[false]`, and accepts none on the last instance.
The statement of that example includes that the verifier decides the language with the bound.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumDisjunctiveNormalFormMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm
open MetaMathlibExt.Complexity.KeyTheorems.KarpLuby (dnfSat)

-- A bit string that decodes to a well-formed instance with a witness is a yes-instance.
private theorem accepted_of_decode {x : List Bool} {i : MinimumDisjunctiveNormalFormInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : MinimumDisjunctiveNormalFormFeasible i) : minimumDisjunctiveNormalFormDec x = true := by
  simpa [minimumDisjunctiveNormalFormDec, hx] using And.intro hw hf

-- `u₀` over `u₀, u₁`, true exactly at `(1, 1)`, listed twice, and `(1, 0)`.
private abbrev firstVar : MinimumDisjunctiveNormalFormInstance :=
  (2, [[true, true], [true, false], [true, true]], 1)

private theorem firstVar_wellFormed : WellFormed firstVar :=
  ⟨by simp, Nat.one_pos⟩

-- The one-disjunct DNF `u₀`: a truth assignment of length 2 satisfies it exactly when its first
-- entry is `true`, which is when it is listed.
private theorem firstVar_feasible : MinimumDisjunctiveNormalFormFeasible firstVar := by
  refine ⟨[[(0, true)]], Nat.le_refl 1, by simp, ?_⟩
  rintro (_ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩) h
  all_goals simp only [List.length_cons, List.length_nil] at h
  · omega
  · omega
  · cases b <;> cases c <;> simp [dnfSat]
  · omega

example : minimumDisjunctiveNormalFormDec (bitEncode firstVar) = true :=
  accepted_of_decode (bitDecode_bitEncode _) firstVar_wellFormed firstVar_feasible

-- No variable: the empty truth assignment is listed, and the DNF with one empty disjunct is true
-- at it.
example : minimumDisjunctiveNormalFormDec
    (bitEncode ((0, [[]], 1) : MinimumDisjunctiveNormalFormInstance)) = true := by
  refine accepted_of_decode (bitDecode_bitEncode _) ⟨by simp, Nat.one_pos⟩
    ⟨[[]], Nat.le_refl 1, by simp, fun a ha => ?_⟩
  rw [List.eq_nil_of_length_eq_zero ha]
  simp [dnfSat]

-- No truth assignment over a thousand variables: the DNF with no disjunct is true at none.
example : minimumDisjunctiveNormalFormDec
    (bitEncode ((1000, [], 1) : MinimumDisjunctiveNormalFormInstance)) = true :=
  accepted_of_decode (bitDecode_bitEncode _) ⟨by simp, Nat.one_pos⟩
    ⟨[], Nat.zero_le 1, by simp, fun a _ => by simp [dnfSat]⟩

-- The exclusive or of `u₀` and `u₁`, true exactly at `(0, 1)` and `(1, 0)`: a disjunct true at
-- both has no literal on `u₀` or `u₁`, so it is also true at `(1, 1)`.
private abbrev xorOne : MinimumDisjunctiveNormalFormInstance :=
  (2, [[false, true], [true, false]], 1)

private theorem xorOne_rejected :
    minimumDisjunctiveNormalFormDec (bitEncode xorOne) = false := by
  simp only [minimumDisjunctiveNormalFormDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, E, hE, hvars, hsem⟩
  obtain ⟨t, ht, h₁⟩ := (hsem [true, false] rfl).2 (by decide)
  obtain ⟨t', ht', h₂⟩ := (hsem [false, true] rfl).2 (by decide)
  have htt : t' = t := by
    rcases E with _ | ⟨t₀, _ | ⟨t₁, E⟩⟩
    · simp at ht
    · simp only [List.mem_singleton] at ht ht'
      rw [ht, ht']
    · simp at hE
  subst htt
  have hsat : ∀ p ∈ t', [true, true].getD p.1 false = p.2 := by
    intro p hp
    have hv := hvars t' ht p hp
    have e₁ := h₁ p hp
    have e₂ := h₂ p hp
    obtain ⟨v, b⟩ := p
    rcases v with _ | _ | v
    · cases b <;> simp_all
    · cases b <;> simp_all
    · change v + 1 + 1 < 2 at hv
      omega
  exact absurd ((hsem [true, true] rfl).1 ⟨t', ht, hsat⟩) (by decide)

-- Writing `n = 2` as the noncanonical bit string `[false]`, where the canonical encoding writes
-- `[false, true]`, gives a second bit string that decodes to `firstVar`. NP membership provides a
-- polynomial bound `p` and a polynomial-time verifier `R` of the language: a bit string `x` is a
-- yes-instance exactly when `R` accepts `x` with some certificate of at most `p(|x|)` bits. Such a
-- verifier accepts a certificate within the bound on both bit strings that decode to `firstVar`,
-- and none on `xorOne`. Taking `p` and `R` from the membership statement is adapted from the last
-- example of the tests of `ConjunctiveBooleanQueryMemNP`.
example : delimit [false] ++ bitEncode firstVar.2 ≠ bitEncode firstVar ∧
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      (∀ x, minimumDisjunctiveNormalFormDec x = true ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) ∧
      (∀ x ∈ [bitEncode firstVar, delimit [false] ++ bitEncode firstVar.2],
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) ∧
      ∀ w : List Bool, w.length ≤ p.eval (bitEncode xorOne).length →
        R (bitEncode xorOne, w) = false := by
  obtain ⟨p, R, hR, h⟩ := minimumDisjunctiveNormalForm_mem_NP
  refine ⟨by decide, p, R, hR, h, fun x hx => (h x).1 ?_,
    fun w hw => Bool.eq_false_iff.2 fun hr => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain rfl | rfl := hx
    · exact accepted_of_decode (bitDecode_bitEncode _) firstVar_wellFormed firstVar_feasible
    · exact accepted_of_decode (i := firstVar) rfl firstVar_wellFormed firstVar_feasible
  · simpa [xorOne_rejected] using (h _).2 ⟨w, hw, hr⟩

end CSLibExtTest.Complexity.NPComplete.MinimumDisjunctiveNormalFormMemNP
