/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.ConfigurationGraphExistsSingleAcceptConfiguration
import CSLibExt.Computability.Machines.Turing.MultiTape.Palindrome

/-! Tests for `Cslib.Complexity.ConfigurationGraph.exists_single_acceptConfiguration` on two
machines with one work tape, each with accepted and rejected inputs. The deterministic machine
`Turing.MultiTapeTM.twoTapePalindrome` decides the palindromes and leaves a copy of its input on the
work tape: its modification is deterministic, ends in the accepting configuration on
`[true, false, true]` and halts elsewhere on `[true, false]`. A nondeterministic machine that
copies bits of its input and may halt accepting on `true` decides words containing `true`: the
configuration graph of its modification has a path to the accepting configuration on
`[false, true]` and none on `[false, false]`. -/

namespace CSLibExtTest.TheoryOfComputation.ConfigurationGraphExistsSingleAcceptConfiguration

open Cslib.Complexity.ConfigurationGraph Cslib.Complexity.Classes Turing

/-- The configuration graph of `M` on `x` for the space bound `B` has a path from the start
configuration to the accepting configuration. -/
private def Reaches {k : ℕ} {State : Type} (M : MultiTapeNTM k Bool State) (B : ℕ → ℕ)
    (x : List Bool) : Prop :=
  ∃ C₀ C₁ : Vertex k Bool State x.length (B x.length), C₀.1 = startConfiguration M x ∧
    C₁.1 = acceptConfiguration k Bool State x.length ∧
      Relation.ReflTransGen (configGraph M B x).Adj C₀ C₁

private theorem clog_le (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

/-! ### A deterministic machine -/

/-- The language of the palindromes. -/
private def palindromes : Set (List Bool) := {w | w.Palindrome}

private theorem palindrome_decides :
    NTMDecides MultiTapeTM.twoTapePalindrome.toMultiTapeNTM palindromes := by
  intro x
  obtain ⟨hhalt, hout⟩ := MultiTapeTM.twoTapePalindrome_haltsAt x
  constructor
  · intro hx
    refine ⟨.ofDeterministic MultiTapeTM.twoTapePalindrome x (3 * x.length + 3), ?_, ?_⟩
    · rw [MultiTapeTM.computationPath_last_eq_runFrom]
      exact hhalt.halted
    · rw [MultiTapeTM.computationPath_last_eq_runFrom]
      exact hout.trans (by rw [decide_eq_true (show x.Palindrome from hx)])
  · rintro ⟨p, hp, ho⟩
    rw [MultiTapeTM.computationPath_last_eq_runFrom] at hp ho
    have h := Cslib.Turing.MultiTapeTM.computes_unique ⟨_, hhalt.halted, hout⟩ ⟨_, hp, ho⟩
    simpa [palindromes] using h

/-- The modification of the palindrome machine is deterministic, its graph has a path to the
accepting configuration on `[true, false, true]` and none on `[true, false]`, and on
`[true, false]` it halts in a configuration other than the accepting one, without the output
`[true]`. -/
example : ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapeNTM k Bool State)
    (B : ℕ → ℕ), M.IsDeterministic ∧ Reaches M B [true, false, true] ∧
      ¬Reaches M B [true, false] ∧
      ∃ p : M.ComputationPath [true, false], p.last.Halted ∧ p.last.output ≠ [true] ∧
        p.last.core ≠ acceptConfiguration k Bool State 2 := by
  have htime := MultiTapeTM.twoTapePalindrome_timeBoundedBy
  obtain ⟨k, State, hfin, M, t, c, hdet, ⟨ht, hdec⟩, -, haccept, hgraph⟩ :=
    exists_single_acceptConfiguration MultiTapeTM.twoTapePalindrome.toMultiTapeNTM
      (fun n => 3 * n + 3) (fun n => 1 * (3 * n + 3 + 1)) palindromes
      ⟨fun x p => htime x p, palindrome_decides⟩
      ⟨fun x p => htime.spaceBoundedBy x p, palindrome_decides⟩
      fun n => (clog_le n).trans (by omega)
  have hM := hdet MultiTapeTM.twoTapePalindrome.deterministic
  have hyes : [true, false, true] ∈ palindromes :=
    List.Palindrome.of_reverse_eq (l := [true, false, true]) rfl
  have hno : [true, false] ∉ palindromes := fun h => by simpa using List.Palindrome.reverse_eq h
  -- the computation path of the modified machine with as many steps as its time bound
  let p : M.ComputationPath [true, false] := .ofDeterministic ⟨M, hM⟩ [true, false] (t 2)
  have hp : p.last.Halted := ht _ p le_rfl
  have hout : p.last.output ≠ [true] := fun h => hno ((hdec _).mpr ⟨p, hp, h⟩)
  exact ⟨k, State, hfin, M, fun n => c * (1 * (3 * n + 3 + 1)) + c, hM, (hgraph _).mp hyes,
    fun h => hno ((hgraph _).mpr h), p, hp, hout, fun h => hout ((haccept _ p).mpr h).2⟩

/-! ### A nondeterministic machine -/

/-- Copy the scanned bit `b` to the work tape and move right. -/
private def copyBit (b : Bool) : Action 1 Bool Unit :=
  ⟨1, fun _ => (some (some b), 1), none, some ()⟩
/-- Write `true` on the work tape, move its head right and halt with output `[true]`. -/
private def claim : Action 1 Bool Unit := ⟨0, fun _ => (some (some true), 1), some true, none⟩
/-- Halt without output. -/
private def giveUp : Action 1 Bool Unit := ⟨0, fun _ => (none, 0), none, none⟩

/-- The machine that copies bits to the work tape and may halt accepting on reading `true`. -/
private def guessTrue : MultiTapeNTM 1 Bool Unit where
  q₀ := ()
  Tr _ σ _ a := match σ with
    | none => a = giveUp
    | some b => a = copyBit b ∨ b = true ∧ a = claim

/-- The machine has a choice when it reads `true`. -/
private theorem guessTrue_not_isDeterministic : ¬guessTrue.IsDeterministic := by
  intro h
  have := (h () (some true) fun _ => none).unique (.inl rfl) (.inr ⟨rfl, rfl⟩)
  simp [copyBit, claim] at this

/-- The configurations that `guessTrue` reaches from the initial configuration on `x`. -/
private theorem guessTrue_spec {x : List Bool} (p : guessTrue.RunPath x)
    (hp : p.head = guessTrue.initCfg x) :
    (∀ c ∈ p, ∀ i, c.workTapePos i ∈ Finset.Icc 0 (x.length : ℤ)) ∧
      ((p.last.state = some () ∧ p.last.inputPos.val = 1 + p.length ∧
          (∀ i, p.last.workTapePos i = p.length) ∧ p.last.output = [] ∧ p.length ≤ x.length) ∨
        p.last.Halted ∧ (p.last.output = [] ∨ p.last.output = [true] ∧ true ∈ x)) := by
  induction p using RelSeries.inductionOn' with
  | singleton c =>
    obtain rfl : c = _ := hp
    refine ⟨fun c hc i => ?_, .inl ⟨rfl, rfl, fun _ => rfl, rfl, Nat.zero_le _⟩⟩
    obtain ⟨j, rfl⟩ := hc
    change (0 : ℤ) ∈ _
    simp
  | snoc p c hc ih =>
    obtain ⟨hpos, h⟩ := ih (by simpa using hp)
    have hstep : guessTrue.Step p.last c := hc
    suffices hsuff : (∀ i, c.workTapePos i ∈ Finset.Icc 0 (x.length : ℤ)) ∧
        ((c.state = some () ∧ c.inputPos.val = 1 + (p.length + 1) ∧
            (∀ i, c.workTapePos i = (p.length + 1 : ℕ)) ∧ c.output = [] ∧
            p.length + 1 ≤ x.length) ∨
          c.Halted ∧ (c.output = [] ∨ c.output = [true] ∧ true ∈ x)) by
      refine ⟨fun c' hc' => ?_, by simpa using hsuff.2⟩
      rcases RelSeries.mem_snoc.mp hc' with hc' | rfl
      · exact hpos c' hc'
      · exact hsuff.1
    rcases h with ⟨hs, hin, hw, ho, hle⟩ | ⟨hs, ho⟩
    · rw [MultiTapeNTM.Step, hs] at hstep
      obtain ⟨a, ha, rfl⟩ := hstep
      rcases hle.lt_or_eq with hlt | heq
      · rw [inputSymbolInner p.length hin hlt] at ha
        rcases ha with rfl | ⟨hb, rfl⟩
        · refine ⟨fun i => ?_, .inl ⟨rfl, ?_, fun i => ?_, by simp [copyBit, ho], hlt⟩⟩
          · simp [copyBit, hw]
            omega
          · have := val_moveInputPos_eq p.last.inputPos 1
            simp only [copyBit, Action.apply]
            simp at this
            omega
          · simp [copyBit, hw]
        · refine ⟨fun i => ?_, .inr ⟨rfl, .inr ⟨by simp [claim, ho], hb ▸ List.getElem_mem _⟩⟩⟩
          simp [claim, hw]
          omega
      · rw [inputSymbol_eq_none_of_boundary (.inr (by omega))] at ha
        obtain rfl : a = giveUp := ha
        refine ⟨fun i => ?_, .inr ⟨rfl, .inl (by simp [giveUp, ho])⟩⟩
        simp [giveUp, hw]
        omega
    · obtain rfl := (MultiTapeNTM.step_of_halt hs).mp hstep
      exact ⟨hpos _ (RelSeries.last_mem _), .inr ⟨hs, ho⟩⟩

/-- A computation path of `guessTrue` that advances `i` steps along `x` without halting. -/
private theorem exists_copy (x : List Bool) (i : ℕ) (hi : i ≤ x.length) :
    ∃ p : guessTrue.ComputationPath x, p.last.state = some () ∧ p.last.inputPos.val = 1 + i ∧
      p.last.output = [] := by
  induction i with
  | zero => exact ⟨⟨RelSeries.singleton _ (guessTrue.initCfg x), rfl⟩, rfl, rfl, rfl⟩
  | succ i ih =>
    obtain ⟨p, hs, hin, ho⟩ := ih (by omega)
    have hstep : guessTrue.Step p.last ((copyBit x[i]).apply p.last) := by
      rw [MultiTapeNTM.Step, hs, inputSymbolInner i hin hi]
      exact ⟨_, .inl rfl, rfl⟩
    refine ⟨⟨p.toRunPath.snoc _ hstep, by rw [RelSeries.head_snoc]; exact p.head_eq⟩, ?_⟩
    rw [RelSeries.last_snoc]
    refine ⟨rfl, ?_, by simp [copyBit, ho]⟩
    have := val_moveInputPos_eq p.last.inputPos 1
    simp only [copyBit, Action.apply]
    simp at this
    omega

/-- The language of the words that contain `true`. -/
private def someTrue : Set (List Bool) := {w | true ∈ w}

private theorem guessTrue_decides : NTMDecides guessTrue someTrue := by
  intro x
  constructor
  · intro hx
    obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem (show true ∈ x from hx)
    obtain ⟨p, hs, hin, ho⟩ := exists_copy x i hi.le
    have hstep : guessTrue.Step p.last (claim.apply p.last) := by
      rw [MultiTapeNTM.Step, hs, inputSymbolInner i hin hi]
      exact ⟨_, .inr ⟨hxi, rfl⟩, rfl⟩
    refine ⟨⟨p.toRunPath.snoc _ hstep, by rw [RelSeries.head_snoc]; exact p.head_eq⟩, ?_⟩
    rw [RelSeries.last_snoc]
    exact ⟨rfl, by simp [claim, ho]⟩
  · rintro ⟨p, hp, ho⟩
    rcases (guessTrue_spec p.toRunPath p.head_eq).2 with ⟨hs, -⟩ | ⟨-, h | h⟩
    · simp [Cfg.Halted, hs] at hp
    · simp [h] at ho
    · exact h.2

private theorem guessTrue_time (x : List Bool) (p : guessTrue.ComputationPath x)
    (hp : x.length + 1 ≤ p.time) : p.last.Halted := by
  rcases (guessTrue_spec p.toRunPath p.head_eq).2 with ⟨-, -, -, -, h⟩ | ⟨h, -⟩
  · exact absurd (hp.trans h) (by omega)
  · exact h

private theorem guessTrue_space (x : List Bool) (p : guessTrue.ComputationPath x) :
    p.space ≤ x.length + 1 :=
  (MultiTapeNTM.RunPath.space_le_sum_card p.toRunPath
    (guessTrue_spec p.toRunPath p.head_eq).1).trans (by simp)

/-- For the nondeterministic machine `guessTrue`, the graph of the modification has a path to the
accepting configuration exactly on the words that contain `true`. -/
private theorem exists_reaches_iff_mem : ∃ (k : ℕ) (State : Type) (_ : Finite State)
    (M : MultiTapeNTM k Bool State) (c : ℕ),
      ∀ x, Reaches M (fun n => c * (n + 1) + c) x ↔ true ∈ x := by
  obtain ⟨k, State, hfin, M, -, c, -, -, -, -, hgraph⟩ :=
    exists_single_acceptConfiguration guessTrue (fun n => n + 1) (fun n => n + 1) someTrue
      ⟨guessTrue_time, guessTrue_decides⟩ ⟨guessTrue_space, guessTrue_decides⟩
      fun n => (clog_le n).trans n.le_succ
  exact ⟨k, State, hfin, M, c, fun x => (hgraph x).symm⟩

/-- The graph has a path to the accepting configuration on `[false, true]`, but not on
`[false, false]`. -/
example : ∃ (k : ℕ) (State : Type) (M : MultiTapeNTM k Bool State) (B : ℕ → ℕ),
    Reaches M B [false, true] ∧ ¬Reaches M B [false, false] := by
  obtain ⟨k, State, -, M, c, h⟩ := exists_reaches_iff_mem
  exact ⟨k, State, M, _, (h _).mpr (by simp), fun h' => by simpa using (h _).mp h'⟩

end CSLibExtTest.TheoryOfComputation.ConfigurationGraphExistsSingleAcceptConfiguration
