/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SingleLetterCFLMembershipMemNP

/-!
# Tests for NP membership of single-letter context-free language membership

The grammar `S → AA`, `A → BB`, `B → 0` generates only `0⁴`. Its productions are used once, twice
and four times, and a certificate lists them in this order. The grammar `S → ε`, `A → A0`
generates only the empty word. For `K = 1` its equations are solvable, but `A` cannot be reached
from `S`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleLetterCFLMembership

open BitstringEncoding ComplexityTheory Cslib.Language
open NonnegativeIntegerSolutionLinearEquations (NonnegativeIntegerSolutionLinearEquationsFeasible)
open QuasiRealTimeLanguageMembership (GrammarData GrammarWellFormed toSum)

/-- The productions `B → 0`, `A → BB` and `S → AA`, for `S = 0`, `A = 1` and `B = 2`. -/
private def doubling (K : ℕ) : SingleLetterCFLMembershipInstance :=
  ((3, 0, [(2, [(true, 0)]), (1, [(false, 2), (false, 2)]), (0, [(false, 1), (false, 1)])]), K)

/-- The productions `S → ε` and `A → A0`, for `S = 0` and `A = 1`, with `K = 1`. -/
private def loop : SingleLetterCFLMembershipInstance :=
  ((2, 0, [(0, []), (1, [(false, 1), (true, 0)])]), 1)

private theorem accepted_doubling : Accepted (doubling 4) [2, 1, 0] :=
  ⟨by unfold Ordered; decide, [0, 1, 3], rfl, by decide⟩

-- The order matters: `B` is not yet reached when its production is listed first.
example : ¬Accepted (doubling 4) [0, 1, 2] := fun h => by
  have h := h.1
  unfold Ordered at h
  revert h
  decide

-- The equations of `loop` hold when both productions are used once, so only the order rejects it.
example : NonnegativeIntegerSolutionLinearEquationsFeasible (equations 0 1 loop.1.2.2) :=
  ⟨[0, 0], rfl, by decide⟩

example : ¬Ordered [(false, 0)] loop.1.2.2.zipIdx := by unfold Ordered; decide

private theorem doubling_yes : singleLetterCFLMembershipDec (bitEncode (doubling 4)) = true := by
  have hw : WellFormed (doubling 4) := by unfold WellFormed GrammarWellFormed; decide
  simp [singleLetterCFLMembershipDec, hw, feasible_of_accepted accepted_doubling]

/-- A weight of symbols: `1` for a letter and the entry of `c` for a nonterminal. -/
private noncomputable def weight (c : List ℕ∞) : Symbol ℕ ℕ → ℕ∞
  | .terminal _ => 1
  | .nonterminal A => c.getD A 0

/-- A weight that every production preserves gives the lengths of the derived words. -/
private theorem sum_weight {g : GrammarData} {c : List ℕ∞}
    (hc : ∀ r ∈ g.2.2, weight c (symbol (lhs r)) = ((r.2.map symbol).map (weight c)).sum)
    {f : List (Symbol ℕ (cfg g).NT)} {w : List ℕ} (h : Yields (cfg g) f w) :
    (f.map (weight c)).sum = w.length := by
  induction h with
  | nil => rfl
  | terminal a _ ih => simp [weight, ih, add_comm]
  | nonterminal hr _ _ ih₁ ih₂ =>
    obtain ⟨p, hp, rfl⟩ := mem_rules.mp hr
    rw [List.map_cons, List.sum_cons, ih₂, List.length_append, Nat.cast_add, ← ih₁]
    exact congrArg (· + _) (hc p hp)

private theorem dec_eq_false {i : SingleLetterCFLMembershipInstance} (c : List ℕ∞)
    (hc : ∀ r ∈ i.1.2.2, weight c (symbol (lhs r)) = ((r.2.map symbol).map (weight c)).sum)
    (hK : c.getD i.1.2.1 0 ≠ i.2) : singleLetterCFLMembershipDec (bitEncode i) = false := by
  have h : ¬SingleLetterCFLMembershipFeasible i := fun h => hK <| by
    have h := sum_weight hc (mem_language_iff_yields.mp h)
    rwa [List.map_singleton, List.sum_singleton, List.length_replicate] at h
  simp [singleLetterCFLMembershipDec, h]

private theorem doubling_no : singleLetterCFLMembershipDec (bitEncode (doubling 3)) = false :=
  dec_eq_false [4, 2, 1]
    (by simp [doubling, weight, symbol, toSum, EncodedCFG.decodeSymbol]; norm_num)
    (by simp [doubling])

private theorem loop_no : singleLetterCFLMembershipDec (bitEncode loop) = false :=
  dec_eq_false [0, ⊤] (by simp [loop, weight, symbol, toSum, EncodedCFG.decodeSymbol])
    (by simp [loop])

/-- One polynomial-time verifier accepts a short certificate for the yes-instance and rejects all
short certificates for the two no-instances and for a string that encodes no instance. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode (doubling 4)).length ∧
      R (bitEncode (doubling 4), w) = true) ∧
    ∀ x ∈ [bitEncode (doubling 3), bitEncode loop, [true]],
      ∀ w, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hR, h⟩ := singleLetterCFLMembership_mem_NP
  refine ⟨p, R, hR, (h _).mp doubling_yes, fun x hx w hw => Bool.eq_false_iff.mpr fun hv => ?_⟩
  have hx' : singleLetterCFLMembershipDec x = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [doubling_no, loop_no, rfl]
  simp [(h x).mpr ⟨w, hw, hv⟩] at hx'

end MetaMathlibExt.Complexity.NPComplete.SingleLetterCFLMembership
