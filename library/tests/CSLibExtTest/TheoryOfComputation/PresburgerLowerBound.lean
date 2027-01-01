/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.PresburgerLowerBound

/-!
# Tests for the Fischer–Rabin lower bound for Presburger arithmetic

* The codes of `0 = 0`, of the true sentence `∀ x ∀ y, x + y = y + x` and of the false sentence
  `∀ x ∀ y, x = y`: the inner variable has de Bruijn index `0`.
* `scan` moves right to the first blank and accepts there; `guess` has two computations on the empty
  word, of which one accepts.
* `scan` does not decide Presburger arithmetic, because it accepts the empty word.
-/

@[expose] public section

namespace PresburgerLowerBoundTest

open FirstOrder FirstOrder.Language Cslib.Logic.FischerRabinWanted

/-- The term `s + t`. -/
def plus {n : ℕ} (s t : FRLang.Term (Empty ⊕ Fin n)) : FRLang.Term (Empty ⊕ Fin n) :=
  .func FRFunc.add ![s, t]

/-- The sentence `0 = 0`. -/
def zeroEqZero : FRLang.Sentence := .equal (.func FRFunc.zero ![]) (.func FRFunc.zero ![])

/-- The sentence `∀ x ∀ y, x + y = y + x`. -/
def addComm : FRLang.Sentence :=
  .all (.all (.equal (plus (.var (.inr 0)) (.var (.inr 1))) (plus (.var (.inr 1)) (.var (.inr 0)))))

/-- The sentence `∀ x ∀ y, x = y`. -/
def allEqual : FRLang.Sentence := .all (.all (.equal (.var (.inr 0)) (.var (.inr 1))))

example : encodeSentence zeroEqZero = [false, true, true, false, false, true, false, false] := by
  simp [zeroEqZero, encodeSentence, encFormula, encTerm]

example : sentenceLength allEqual = 16 := by
  simp [allEqual, sentenceLength, encodeSentence, encFormula, encTerm, encNat,
    Nat.toDigits_of_lt_base]

example : encodeSentence allEqual = [true, true, true, true, false, true,
    false, false, true, false, true, false, false, true, false, false] := by
  simp [allEqual, encodeSentence, encFormula, encTerm, encNat, Nat.toDigits_of_lt_base]

example : addComm ∈ PATheory := fun x y => Nat.add_comm x y

example : allEqual ∉ PATheory := fun h => Nat.zero_ne_one (h 0 1)

/-- The machine that moves right to the first blank and accepts there. -/
def scan : FRDetTM where
  n := 0
  tr _ a := a.map fun b => (0, some b, .right)
  accept _ := true

example : detRun scan (detInit scan [true, false]) 2 =
    some ⟨0, none, [some false, some true], []⟩ := rfl

example : (detRun scan (detInit scan [true, false]) 2).bind (detStep scan) = none := rfl

/-- The machine that enters state `1` or state `2` on a blank; only state `2` accepts. -/
def guess : FRNTM where
  n := 2
  tr q a := if (q : ℕ) = 0 ∧ a = none then [(1, none, .stay), (2, none, .left)] else []
  accept q := (q : ℕ) == 2

example : ndRun guess (ndInit guess []) 1 = [⟨1, none, [], []⟩, ⟨2, none, [], [none]⟩] := rfl

example : ∃ c ∈ ndRun guess (ndInit guess []) 1,
    ndStep guess c = [] ∧ guess.accept c.state = true :=
  ⟨⟨2, none, [], [none]⟩, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, rfl⟩

/-- `scan` accepts the empty word, which is no code of a sentence. -/
theorem not_detDecides_scan : ¬ DetDecides scan := by
  intro h
  obtain ⟨k, c, -, -, h1⟩ := h []
  obtain ⟨φ, h2, -⟩ := h1.1 rfl
  cases φ with
  | rel R => exact nomatch R
  | _ => simp [encodeSentence, encFormula] at h2

/-- Every deterministic decision procedure runs longer than any given bound on some sentence. -/
theorem exists_needs_more_than {M : FRDetTM} (hM : DetDecides M) (N : ℕ) :
    ∃ φ k, N < k ∧ DetNeedsMoreThan M φ k := by
  obtain ⟨c, hc, h, -⟩ := fischer_rabin_presburger
  obtain ⟨n₀, hn₀⟩ := h M hM
  obtain ⟨m, hm⟩ := exists_nat_gt ((N : ℝ) / c)
  obtain ⟨φ, -, k, h1, h2⟩ := hn₀ (n₀ + 1 + m) (by omega)
  refine ⟨φ, k, ?_, h1⟩
  have h3 : (N : ℝ) ≤ c * ((n₀ + 1 + m : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hc] at hm
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n₀]
  have h4 : ∀ x : ℝ, (N : ℝ) ≤ x → (N : ℝ) < 2 ^ x := fun x hx =>
    calc (N : ℝ) < 2 ^ (N : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast Nat.lt_two_pow_self
      _ ≤ 2 ^ x := Real.rpow_le_rpow_of_exponent_le one_le_two hx
  exact_mod_cast (h4 _ (h4 _ h3).le).trans h2

end PresburgerLowerBoundTest
