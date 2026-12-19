/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyAgreement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for two-party key-agreement protocol definitions

This test module checks the public definitions in `CSLibExt.Complexity.KeyAgreement`:

1. `transcript` on zero rounds, one round, and two alternating rounds, including empty inputs
   (`n = 0`) and message-length preservation (`length_transcript`).
2. `agreeProb` and `guessProb` on a zero-coin constant-bit protocol: agreement probability is `1`,
   the empty circuit has guessing probability `0`, a one-gate constant-`true` circuit has guessing
   probability `1`, the probability bounds lie in `[0, 1]`, and consequently the constant-bit
   protocol is not a key-agreement protocol.
3. `agreeProb` and `guessProb` on a zero-round independent-fair-coin protocol: agreement
   probability is `1 / 2` at every security parameter (so the protocol fails the
   negligible-disagreement condition and is not a key-agreement protocol), while every circuit has
   guessing probability `0` or `1 / 2`, so every polynomial-size circuit family satisfies the
   negligible-excess security condition (showing that the security clause is satisfiable).
4. `agreeProb` and `guessProb` on a one-round cleartext protocol in which Alice sends her random
   bit and Bob echoes it as his key: agreement probability is `1`, and a one-gate circuit reading
   the payload bit from the encoded transcript achieves guessing probability `1`, so the cleartext
   protocol is not a key-agreement protocol.
-/

namespace CSLibExtTest.Complexity.KeyAgreement

open Cslib.Complexity.Classes
open Cslib.Complexity.KeyAgreement
open MetaMathlibExt.BitstringEncoding

/-! ### 1. Transcript evolution -/

example :
    transcript (fun _ => [true]) (fun _ => [false]) 0 [] [] 0 [] = [] :=
  rfl

example :
    transcript (fun p => p.2.1) (fun p => p.2.2.headD [] ++ p.2.1) 2 [true] [false] 1 [] =
      [[true], [true, false]] :=
  rfl

example :
    transcript
      (fun p => [p.1.length == 2])
      (fun p => [p.2.2.length == 1])
      2 [] [] 2 [] =
      [[true], [true], [true], [false]] :=
  rfl

example (aMsg bMsg : List Bool × List Bool × List (List Bool) → List Bool)
    (n : ℕ) (rA rB : List Bool) (k : ℕ) :
    (transcript aMsg bMsg n rA rB k []).length = 2 * k := by
  simp

/-! ### 2. Constant-bit protocol (zero coins, zero rounds) -/

private def constMsg : List Bool × List Bool × List (List Bool) → List Bool :=
  fun _ => []

private def constTrueOut : List Bool × List Bool × List (List Bool) → Bool :=
  fun _ => true

private theorem const_agreeProb (n : ℕ) :
    agreeProb constMsg constMsg constTrueOut constTrueOut 0 0 0 n = 1 := by
  unfold agreeProb
  have hset :
      {p : (Fin ((0 : Polynomial ℕ).eval n) → Bool) × (Fin ((0 : Polynomial ℕ).eval n) → Bool) |
        let u := List.replicate n true
        let rA := List.ofFn p.1
        let rB := List.ofFn p.2
        let tr := transcript constMsg constMsg n rA rB ((0 : Polynomial ℕ).eval n) []
        constTrueOut (u, rA, tr) = constTrueOut (u, rB, tr)} = Set.univ := by
    ext p
    simp [constTrueOut]
  rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card]
  simp

private theorem const_guessProb_empty (n : ℕ) :
    guessProb constMsg constMsg constTrueOut 0 0 0 [] n = 0 := by
  unfold guessProb
  have hset :
      {p : (Fin ((0 : Polynomial ℕ).eval n) → Bool) × (Fin ((0 : Polynomial ℕ).eval n) → Bool) |
        let u := List.replicate n true
        let rA := List.ofFn p.1
        let rB := List.ofFn p.2
        let tr := transcript constMsg constMsg n rA rB ((0 : Polynomial ℕ).eval n) []
        let enc := bitEncode tr
        (circuitEval (([] : List (ℕ × List ℕ)).map (acGateOfPair (n := enc.length)))
          (fun i => enc.getD i.val false)).getLast? = some (constTrueOut (u, rA, tr))} = ∅ := by
    ext p
    simp [circuitEval]
  rw [hset]
  simp

private theorem const_guessProb_oneGate (n : ℕ) :
    guessProb constMsg constMsg constTrueOut 0 0 0 [(1, [1])] n = 1 := by
  unfold guessProb
  have hset :
      {p : (Fin ((0 : Polynomial ℕ).eval n) → Bool) × (Fin ((0 : Polynomial ℕ).eval n) → Bool) |
        let u := List.replicate n true
        let rA := List.ofFn p.1
        let rB := List.ofFn p.2
        let tr := transcript constMsg constMsg n rA rB ((0 : Polynomial ℕ).eval n) []
        let enc := bitEncode tr
        (circuitEval ([(1, [1])].map (acGateOfPair (n := enc.length)))
          (fun i => enc.getD i.val false)).getLast? = some (constTrueOut (u, rA, tr))} =
        Set.univ := by
    ext p
    simp [circuitEval, acGateOfPair, gateValue, constTrueOut]
  rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card]
  simp

example (n : ℕ) :
    0 ≤ agreeProb constMsg constMsg constTrueOut constTrueOut 0 0 0 n ∧
      agreeProb constMsg constMsg constTrueOut constTrueOut 0 0 0 n ≤ 1 ∧
      0 ≤ guessProb constMsg constMsg constTrueOut 0 0 0 [] n ∧
      guessProb constMsg constMsg constTrueOut 0 0 0 [] n ≤ 1 :=
  ⟨agreeProb_nonneg .., agreeProb_le_one .., guessProb_nonneg .., guessProb_le_one ..⟩

example (n : ℕ) :
    guessProb constMsg constMsg constTrueOut 0 0 0 [] n = 0 ∧
      guessProb constMsg constMsg constTrueOut 0 0 0 [(1, [1])] n = 1 :=
  ⟨const_guessProb_empty n, const_guessProb_oneGate n⟩

example : ¬ IsKeyAgreementProtocol constMsg constMsg constTrueOut constTrueOut 0 0 0 0 := by
  rintro ⟨-, -, -, -, -, -, hsec⟩
  obtain ⟨N, hN⟩ := hsec (fun _ => [(1, [1])]) 1 (fun _ => by simp) 1
  have h := hN (N + 3) (by omega)
  dsimp only at h
  rw [const_guessProb_oneGate, pow_one] at h
  have hpos : (0 : ℚ) < (N + 3 : ℕ) := by positivity
  rw [le_div_iff₀ hpos] at h
  push_cast at h
  linarith

/-! ### 3. Independent fair coins (fails agreement) -/

private def headOut : List Bool × List Bool × List (List Bool) → Bool :=
  fun p => p.2.1.headD false

private theorem indep_agreeProb (n : ℕ) :
    agreeProb constMsg constMsg headOut headOut 1 1 0 n = 1 / 2 := by
  unfold agreeProb
  generalize hk : (1 : Polynomial ℕ).eval n = k
  have hk1 : k = 1 := hk ▸ Polynomial.eval_one
  subst hk1
  have hset :
      {p : (Fin 1 → Bool) × (Fin 1 → Bool) |
        let u := List.replicate n true
        let rA := List.ofFn p.1
        let rB := List.ofFn p.2
        let tr := transcript constMsg constMsg n rA rB ((0 : Polynomial ℕ).eval n) []
        headOut (u, rA, tr) = headOut (u, rB, tr)} =
        {p : (Fin 1 → Bool) × (Fin 1 → Bool) | p.1 0 = p.2 0} := by
    ext ⟨f, g⟩
    simp [headOut, List.ofFn_succ]
  rw [hset]
  have hcard :
      Set.ncard {p : (Fin 1 → Bool) × (Fin 1 → Bool) | p.1 0 = p.2 0} = 2 := by
    rw [Set.ncard_eq_toFinset_card']
    decide
  rw [hcard]
  norm_num

example : ¬ IsKeyAgreementProtocol constMsg constMsg headOut headOut 1 1 0 0 := by
  rintro ⟨-, -, -, -, -, hagree, -⟩
  obtain ⟨N, hN⟩ := hagree 1
  have h := hN (N + 3) (by omega)
  dsimp only at h
  rw [indep_agreeProb, pow_one] at h
  have hpos : (0 : ℚ) < (N + 3 : ℕ) := by positivity
  rw [le_div_iff₀ hpos] at h
  push_cast at h
  linarith

private theorem indep_guessProb_eq_zero_or_half (E : List (ℕ × List ℕ)) (n : ℕ) :
    guessProb constMsg constMsg headOut 1 1 0 E n = 0 ∨
      guessProb constMsg constMsg headOut 1 1 0 E n = 1 / 2 := by
  unfold guessProb
  generalize hk : (1 : Polynomial ℕ).eval n = k
  have hk1 : k = 1 := hk ▸ Polynomial.eval_one
  subst hk1
  let enc : List Bool := bitEncode ([] : List (List Bool))
  let out : Option Bool :=
    (circuitEval (E.map (acGateOfPair (n := enc.length)))
      (fun i => enc.getD i.val false)).getLast?
  have hset :
      {p : (Fin 1 → Bool) × (Fin 1 → Bool) |
        let u := List.replicate n true
        let rA := List.ofFn p.1
        let rB := List.ofFn p.2
        let tr := transcript constMsg constMsg n rA rB ((0 : Polynomial ℕ).eval n) []
        let e := bitEncode tr
        (circuitEval (E.map (acGateOfPair (n := e.length)))
          (fun i => e.getD i.val false)).getLast? = some (headOut (u, rA, tr))} =
        {p : (Fin 1 → Bool) × (Fin 1 → Bool) | out = some (p.1 0)} := by
    ext ⟨f, g⟩
    dsimp only [Set.mem_ofPred_eq]
    rw [Polynomial.eval_zero, transcript_zero]
    simp [out, enc, headOut, List.ofFn_succ]
  rw [hset]
  cases hout : out with
  | none =>
    left
    have hempty : {p : (Fin 1 → Bool) × (Fin 1 → Bool) | none = some (p.1 0)} = ∅ := by
      ext p
      simp
    rw [hempty]
    simp
  | some b =>
    right
    have hcard :
        Set.ncard {p : (Fin 1 → Bool) × (Fin 1 → Bool) | some b = some (p.1 0)} = 2 := by
      rw [Set.ncard_eq_toFinset_card']
      cases b <;> decide
    rw [hcard]
    norm_num

example :
    ∀ (E : (n : ℕ) → List (ℕ × List ℕ)) (p : Polynomial ℕ),
      (∀ n, (E n).length ≤ p.eval n) →
        Negligible (fun n => guessProb constMsg constMsg headOut 1 1 0 (E n) n - 1 / 2) := by
  intro E _ _ c
  refine ⟨0, fun n _ => ?_⟩
  dsimp only
  have hpos : (0 : ℚ) ≤ 1 / (n : ℚ) ^ c := by positivity
  rcases indep_guessProb_eq_zero_or_half (E n) n with h | h <;> rw [h] <;> linarith

/-! ### 4. Cleartext one-round protocol (agreement 1, broken by a one-gate circuit) -/

private def clearAMsg : List Bool × List Bool × List (List Bool) → List Bool :=
  fun p => [p.2.1.headD false]

private def clearBOut : List Bool × List Bool × List (List Bool) → Bool :=
  fun p => (p.2.2.headD []).headD false

private theorem clear_bitEncode (b : Bool) :
    bitEncode ([[b], []] : List (List Bool)) =
      [true, true, true, b, true, false, false, false] := by
  cases b <;> rfl

private theorem clear_agreeProb (n : ℕ) :
    agreeProb clearAMsg constMsg headOut clearBOut 1 0 1 n = 1 := by
  unfold agreeProb
  have hset :
      {p : (Fin ((1 : Polynomial ℕ).eval n) → Bool) × (Fin ((0 : Polynomial ℕ).eval n) → Bool) |
        let u := List.replicate n true
        let rA := List.ofFn p.1
        let rB := List.ofFn p.2
        let tr := transcript clearAMsg constMsg n rA rB ((1 : Polynomial ℕ).eval n) []
        headOut (u, rA, tr) = clearBOut (u, rB, tr)} = Set.univ := by
    ext ⟨f, g⟩
    simp [transcript, clearAMsg, constMsg, headOut, clearBOut, List.ofFn_succ]
  rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card]
  simp

private theorem clear_guessProb (n : ℕ) :
    guessProb clearAMsg constMsg headOut 1 0 1 [(0, [3])] n = 1 := by
  unfold guessProb
  have hset :
      {p : (Fin ((1 : Polynomial ℕ).eval n) → Bool) × (Fin ((0 : Polynomial ℕ).eval n) → Bool) |
        let u := List.replicate n true
        let rA := List.ofFn p.1
        let rB := List.ofFn p.2
        let tr := transcript clearAMsg constMsg n rA rB ((1 : Polynomial ℕ).eval n) []
        let enc := bitEncode tr
        (circuitEval ([(0, [3])].map (acGateOfPair (n := enc.length)))
          (fun i => enc.getD i.val false)).getLast? = some (headOut (u, rA, tr))} = Set.univ := by
    ext ⟨f, g⟩
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have htr : transcript clearAMsg constMsg n (List.ofFn f) (List.ofFn g)
        ((1 : Polynomial ℕ).eval n) [] = [[(List.ofFn f).headD false], []] := by
      simp [transcript, clearAMsg, constMsg]
    have henc : bitEncode (transcript clearAMsg constMsg n (List.ofFn f) (List.ofFn g)
        ((1 : Polynomial ℕ).eval n) []) =
        [true, true, true, (List.ofFn f).headD false, true, false, false, false] := by
      rw [htr, clear_bitEncode]
    rw [henc]
    simp [circuitEval, acGateOfPair, gateValue, headOut]
  rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card]
  simp

example (n : ℕ) :
    agreeProb clearAMsg constMsg headOut clearBOut 1 0 1 n = 1 ∧
      guessProb clearAMsg constMsg headOut 1 0 1 [(0, [3])] n = 1 :=
  ⟨clear_agreeProb n, clear_guessProb n⟩

example : ¬ IsKeyAgreementProtocol clearAMsg constMsg headOut clearBOut 1 0 1 1 := by
  rintro ⟨-, -, -, -, -, -, hsec⟩
  obtain ⟨N, hN⟩ := hsec (fun _ => [(0, [3])]) 1 (fun _ => by simp) 1
  have h := hN (N + 3) (by omega)
  dsimp only at h
  rw [clear_guessProb, pow_one] at h
  have hpos : (0 : ℚ) < (N + 3 : ℕ) := by positivity
  rw [le_div_iff₀ hpos] at h
  push_cast at h
  linarith

end CSLibExtTest.Complexity.KeyAgreement
