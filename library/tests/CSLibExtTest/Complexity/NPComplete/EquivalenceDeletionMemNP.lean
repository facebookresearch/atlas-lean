/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EquivalenceDeletionMemNP

/-!
# EQUIVALENCE DELETION NP membership tests

The tests check:
- a feasible instance over two variables with three equivalences (`x₀ ≡ x₁`, `x₁ ≡ ¬x₀`,
  `x₀ ≡ x₀`) and deletion bound `K = 1` (accepted),
- an infeasible instance over one variable with two unsatisfiable equivalences (`x₀ ≡ ¬x₀`,
  `x₀ ≡ ¬x₀`) and deletion bound `K = 1` (rejected),
- a degenerate feasible instance with `n = 0`, no equivalences and `K = 1` (accepted),
- a malformed instance with deletion bound `K = 0` (rejected),
- a malformed instance whose literal variable is out of range (rejected),
- a truncated undecodable bit string `[true]` (rejected),
- a feasible instance whose variable count `2` is written as the noncanonical binary payload
  `[false]` (accepted),
- extraction of the polynomial-time verifier from `equivalenceDeletion_mem_NP`, checking that it
  accepts a short certificate on the feasible, empty and noncanonical inputs and rejects every
  short certificate on the infeasible, malformed and undecodable inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete.EquivalenceDeletionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.EquivalenceDeletion
open Cslib.Logic.LegacyPL

-- Three equivalences over two variables: `x₀ ≡ x₁`, `x₁ ≡ ¬x₀`, `x₀ ≡ x₀`.
private def eqs : List ((ℕ × Bool) × (ℕ × Bool)) :=
  [((0, true), (1, true)), ((1, true), (0, false)), ((0, true), (0, true))]

-- Setting both variables to true satisfies the first and third equivalences, deleting only one.
private theorem feasible_accepted :
    equivalenceDeletionDec (bitEncode ((2, eqs, 1) : EquivalenceDeletionInstance)) = true := by
  classical
  simp only [equivalenceDeletionDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed eqs; decide, [true, true], rfl,
    [((0, true), (1, true)), ((0, true), (0, true))], ?_, by simp [eqs], ?_⟩
  · exact List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _ List.Sublist.slnil))
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [EquivSatisfied]

-- Two copies of `x₀ ≡ ¬x₀` leave two equivalences unsatisfied under every assignment, so `K = 1`
-- is rejected.
private def unsat : EquivalenceDeletionInstance :=
  (1, [((0, true), (0, false)), ((0, true), (0, false))], 1)

private theorem infeasible_rejected :
    equivalenceDeletionDec (bitEncode unsat) = false := by
  classical
  simp only [equivalenceDeletionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, assign, -, kept, hsub, hlen, hsat⟩
  cases kept with
  | nil => simp [unsat] at hlen
  | cons e _ =>
    have he : e = ((0, true), (0, false)) := by
      have hmem := hsub.subset (List.mem_cons_self ..)
      simpa [unsat] using hmem
    subst he
    have hs := hsat _ (List.mem_cons_self ..)
    unfold EquivSatisfied CNFLiteral.Satisfies at hs
    cases assign.getD 0 false <;> simp at hs

-- Degenerate feasible instance: `n = 0`, empty equivalence list, and `K = 1`.
private theorem empty_accepted :
    equivalenceDeletionDec (bitEncode ((0, [], 1) : EquivalenceDeletionInstance)) = true := by
  classical
  simp only [equivalenceDeletionDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, [], rfl, [], List.Sublist.slnil, by decide, by simp⟩

-- Malformed instance: deletion bound `K = 0`.
private theorem zero_bound_rejected :
    equivalenceDeletionDec (bitEncode ((0, [], 0) : EquivalenceDeletionInstance)) = false := by
  classical
  simp [equivalenceDeletionDec, WellFormed]

-- Malformed instance: variable index `1` is not below `n = 1`.
private theorem out_of_range_rejected :
    equivalenceDeletionDec
      (bitEncode ((1, [((0, true), (1, true))], 1) : EquivalenceDeletionInstance)) = false := by
  classical
  simp [equivalenceDeletionDec, WellFormed]

-- Truncated bit string fails to decode.
private theorem undecodable_rejected :
    equivalenceDeletionDec [true] = false := by
  have hd : bitDecode (α := EquivalenceDeletionInstance) [true] = none := rfl
  simp [equivalenceDeletionDec, hd]

-- Noncanonical variable count `2`, written as `[false]` instead of `[false, true]`.
private def noncanon : List Bool :=
  delimit [false] ++ (delimit (bitEncode eqs) ++ bitEncode (1 : ℕ))

private theorem noncanonical_accepted :
    equivalenceDeletionDec noncanon = true := by
  have hd : bitDecode (α := EquivalenceDeletionInstance) noncanon = some (2, eqs, 1) := rfl
  rw [← feasible_accepted]
  simp only [equivalenceDeletionDec, hd, bitDecode_bitEncode]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool,
      w.length ≤ p.eval (bitEncode ((2, eqs, 1) : EquivalenceDeletionInstance)).length ∧
      R (bitEncode ((2, eqs, 1) : EquivalenceDeletionInstance), w) = true) ∧
    (∃ w : List Bool,
      w.length ≤ p.eval (bitEncode ((0, [], 1) : EquivalenceDeletionInstance)).length ∧
      R (bitEncode ((0, [], 1) : EquivalenceDeletionInstance), w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval noncanon.length ∧ R (noncanon, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode unsat).length →
      R (bitEncode unsat, w) = false) ∧
    (∀ w : List Bool,
      w.length ≤ p.eval (bitEncode ((0, [], 0) : EquivalenceDeletionInstance)).length →
      R (bitEncode ((0, [], 0) : EquivalenceDeletionInstance), w) = false) ∧
    (∀ w : List Bool,
      w.length ≤
        p.eval (bitEncode ((1, [((0, true), (1, true))], 1) : EquivalenceDeletionInstance)).length →
      R (bitEncode ((1, [((0, true), (1, true))], 1) : EquivalenceDeletionInstance), w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval ([true] : List Bool).length →
      R ([true], w) = false) := by
  obtain ⟨p, R, hR, h⟩ := equivalenceDeletion_mem_NP
  have rej : ∀ x, equivalenceDeletionDec x = false →
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
    intro x hx w hw
    cases hr : R (x, w) with
    | false => rfl
    | true =>
      have ha := (h x).mpr ⟨w, hw, hr⟩
      rw [hx] at ha
      contradiction
  exact ⟨p, R, hR,
    (h _).mp feasible_accepted,
    (h _).mp empty_accepted,
    (h _).mp noncanonical_accepted,
    rej _ infeasible_rejected,
    rej _ zero_bound_rejected,
    rej _ out_of_range_rejected,
    rej _ undecodable_rejected⟩

end CSLibExtTest.Complexity.NPComplete.EquivalenceDeletionMemNP
