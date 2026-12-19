/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.FOTC.Internal.Encoding
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.ConfigurationGraph
public import Mathlib.Data.Fintype.EquivFin

/-! # Direction NL ⊆ FO + TC via bit-chunk configuration simulation -/

@[expose] public section

namespace Cslib.Complexity.FOTC.Internal

open _root_.Turing
open Cslib.Complexity.Classes
open Cslib.Complexity.ConfigurationGraph
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.FOTC

-- Canonical encoding equivalence for `tcEncodings`.

theorem tcEncodings_bitEncode_iff {K : Set TCOrderedGraph} {G : TCOrderedGraph}
    (hT : G.2.length = G.1 * G.1) :
    tcEncodings K (bitEncode G) = true ↔ G ∈ K := by
  simp only [tcEncodings, decide_eq_true_eq]
  constructor
  · rintro ⟨G', hK, hdec, -⟩
    rw [bitDecode_bitEncode] at hdec
    cases hdec
    exact hK
  · intro hK
    exact ⟨G, hK, bitDecode_bitEncode G, hT⟩

-- Three-state output tracker: `none` for `[]`, `some true` for `[true]`, `some false` otherwise.

def outClass : List Bool → Option Bool
  | [] => none
  | [true] => some true
  | _ => some false

def emitOut (old bit : Option Bool) : Option Bool :=
  match bit with
  | none => old
  | some b => some (old.isNone && b)

theorem emitOut_eq (l : List Bool) (b : Option Bool) :
    emitOut (outClass l) b = outClass (l ++ b.toList) := by
  cases b with
  | none => simp [emitOut]
  | some b =>
    cases l with
    | nil => cases b <;> rfl
    | cons h t => cases h <;> cases t <;> rfl

theorem outClass_eq_some_true_iff (l : List Bool) :
    outClass l = some true ↔ l = [true] := by
  cases l with
  | nil => simp [outClass]
  | cons h t =>
    cases h <;> cases t <;> simp [outClass]

-- Input-tape reading agrees with CSLib's `Cfg.inputSymbol`.

theorem inputTapeAt_eq_inputSymbol {k : ℕ} {State : Type*} {x : List Bool}
    (c : Cfg k Bool State x) :
    inputTapeAt x c.inputPos.val = c.inputSymbol := by
  unfold inputTapeAt Cfg.inputSymbol
  by_cases h0 : c.inputPos = 0
  · simp [h0]
  · have hv : c.inputPos.val ≠ 0 := fun h => h0 (Fin.ext h)
    rw [ite_eq_right hv, dite_eq_right h0]
    by_cases h1 : c.inputPos.val = x.length + 1
    · rw [dite_eq_left h1, h1]
      exact List.getElem?_eq_none (by omega)
    · rw [dite_eq_right h1]
      have hlt : c.inputPos.val - 1 < x.length := by have := c.inputPos.isLt; omega
      exact List.getElem?_eq_getElem hlt

-- Window-bounded NTM configurations (shifting work-tape indices `[-S, S]` to `Fin (2 * S + 1)`).

structure WinCfg (k : ℕ) (State : Type) (xLen S : ℕ) where
  state : Option State
  out : Option Bool
  inputPos : Fin (xLen + 2)
  workPos : Fin k → Fin (2 * S + 1)
  workTape : Fin k → Fin (2 * S + 1) → Option Bool

def winInit {k : ℕ} {State : Type} (M : MultiTapeNTM k Bool State) (xLen S : ℕ) :
    WinCfg k State xLen S where
  state := some M.q₀
  out := none
  inputPos := ⟨1, by omega⟩
  workPos := fun _ => ⟨S, by omega⟩
  workTape := fun _ _ => none

def winAccepts {k : ℕ} {State : Type} {xLen S : ℕ} (c : WinCfg k State xLen S) : Prop :=
  c.state = none ∧ c.out = some true

def WinStep {k : ℕ} {State : Type} (M : MultiTapeNTM k Bool State) (x : List Bool) (S : ℕ)
    (c₁ c₂ : WinCfg k State x.length S) : Prop :=
  ∃ q : State, c₁.state = some q ∧
    ∃ a : Action k Bool State,
      M.Tr q (inputTapeAt x c₁.inputPos.val) (fun i => c₁.workTape i (c₁.workPos i)) a ∧
      c₂.state = a.state ∧
      c₂.out = emitOut c₁.out a.output ∧
      c₂.inputPos = moveInputPos c₁.inputPos a.inputTape ∧
      (∀ i, ((c₂.workPos i).val : ℤ) = ((c₁.workPos i).val : ℤ) + (a.workTapes i).2.cast) ∧
      (∀ i j, c₂.workTape i j =
        if j = c₁.workPos i then (a.workTapes i).1.getD (c₁.workTape i j) else c₁.workTape i j)

private def MatchesWin {k : ℕ} {State : Type} {x : List Bool} {S : ℕ}
    (c : Cfg k Bool State x) (w : WinCfg k State x.length S) : Prop :=
  c.state = w.state ∧
  outClass c.output = w.out ∧
  c.inputPos = w.inputPos ∧
  (∀ i, c.workTapePos i = ((w.workPos i).val : ℤ) - S) ∧
  (∀ i z, c.workTapes i z =
    if h : -(S : ℤ) ≤ z ∧ z ≤ S then
      w.workTape i ⟨(z + S).toNat, by omega⟩
    else none)

private theorem windowBounds_of_usesAtMost {k : ℕ} {State : Type} {x : List Bool} {S : ℕ}
    {c : Cfg k Bool State x} (hu : UsesAtMost c.core S) :
    (∀ i, -(S : ℤ) ≤ c.workTapePos i ∧ c.workTapePos i ≤ S) ∧
    (∀ i z, c.workTapes i z ≠ none → -(S : ℤ) ≤ z ∧ z ≤ S) := by
  obtain ⟨a, b, hsum, hab⟩ := hu
  have hmem : ∀ i z, z ∈ Finset.Icc (a i) (b i) → -(S : ℤ) ≤ z ∧ z ≤ S := fun i z hz => by
    have hcard : (Finset.Icc (a i) (b i)).card ≤ S :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hsum
    have h0 := (hab i).1
    rw [Int.card_Icc] at hcard
    rw [Finset.mem_Icc] at hz h0
    omega
  exact ⟨fun i => hmem i _ (hab i).2.1, fun i z hz => hmem i z ((hab i).2.2 z hz)⟩

private def toWinCfg {k : ℕ} {State : Type} {x : List Bool} {S : ℕ}
    (c : Cfg k Bool State x)
    (hpos : ∀ i, -(S : ℤ) ≤ c.workTapePos i ∧ c.workTapePos i ≤ S) :
    WinCfg k State x.length S where
  state := c.state
  out := outClass c.output
  inputPos := c.inputPos
  workPos := fun i => ⟨(c.workTapePos i + S).toNat, by have := hpos i; omega⟩
  workTape := fun i j => c.workTapes i ((j.val : ℤ) - S)

theorem accepts_iff_winReach {k : ℕ} {State : Type} (M : MultiTapeNTM k Bool State)
    (x : List Bool) (S : ℕ) (hSpace : ∀ p : M.ComputationPath x, p.space ≤ S) :
    (∃ p : M.ComputationPath x, p.last.Halted ∧ p.last.output = [true]) ↔
      ∃ w : WinCfg k State x.length S,
        Relation.ReflTransGen (WinStep M x S) (winInit M x.length S) w ∧ winAccepts w := by
  constructor
  · rintro ⟨p, hhalt, hout⟩
    have hpref : ∀ m (hm : m < p.toRunPath.length + 1),
        ∃ w : WinCfg k State x.length S,
          Relation.ReflTransGen (WinStep M x S) (winInit M x.length S) w ∧
          MatchesWin (p.toRunPath ⟨m, hm⟩) w := by
      intro m hm
      induction m with
      | zero =>
        refine ⟨winInit M x.length S, Relation.ReflTransGen.refl, ?_⟩
        have hhead : p.toRunPath ⟨0, hm⟩ = M.initCfg x := p.head_eq
        rw [hhead]
        refine ⟨rfl, rfl, Fin.ext (by simp [MultiTapeNTM.initCfg, Cfg.init, winInit]),
          fun _ => by simp [MultiTapeNTM.initCfg, Cfg.init, winInit],
          fun _ _ => by simp [MultiTapeNTM.initCfg, Cfg.init, winInit]⟩
      | succ m ih =>
        obtain ⟨w₁, hreach₁, hmat₁⟩ := ih (by omega)
        have hstep : M.Step (p.toRunPath ⟨m, by omega⟩) (p.toRunPath ⟨m + 1, hm⟩) :=
          p.toRunPath.step ⟨m, by omega⟩
        let p' : M.ComputationPath x := ⟨p.toRunPath.take ⟨m + 1, hm⟩, by
          simpa using p.head_eq⟩
        have hu' : UsesAtMost p'.last.core S :=
          (usesAtMost_core_last p').mono (hSpace p')
        have hlast' : p'.last = p.toRunPath ⟨m + 1, hm⟩ := by simp [p', RelSeries.last_take]
        rw [hlast'] at hu'
        obtain ⟨hpos₂, htape₂⟩ := windowBounds_of_usesAtMost hu'
        cases hq : (p.toRunPath ⟨m, by omega⟩).state with
        | none =>
          have heq : p.toRunPath ⟨m + 1, hm⟩ = p.toRunPath ⟨m, by omega⟩ :=
            (MultiTapeNTM.step_of_halt hq).mp hstep
          exact ⟨w₁, hreach₁, heq ▸ hmat₁⟩
        | some q =>
          simp only [MultiTapeNTM.Step, hq] at hstep
          obtain ⟨a, htr, hnext⟩ := hstep
          let w₂ := toWinCfg (p.toRunPath ⟨m + 1, hm⟩) hpos₂
          have hmat₂ : MatchesWin (p.toRunPath ⟨m + 1, hm⟩) w₂ := by
            refine ⟨rfl, rfl, rfl, fun i => ?_, fun i z => ?_⟩
            · simp only [w₂, toWinCfg]; have := hpos₂ i; omega
            · by_cases hz : -(S : ℤ) ≤ z ∧ z ≤ S
              · rw [dite_eq_left hz]
                simp only [w₂, toWinCfg]
                congr 1; omega
              · rw [dite_eq_right hz]
                by_contra hne
                exact hz (htape₂ i z hne)
          have hws : WinStep M x S w₁ w₂ := by
            obtain ⟨hs₁, ho₁, hi₁, hp₁, ht₁⟩ := hmat₁
            refine ⟨q, hs₁.symm.trans hq, a, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · have hin : inputTapeAt x w₁.inputPos.val =
                  (p.toRunPath ⟨m, by omega⟩).inputSymbol := by
                rw [← hi₁, inputTapeAt_eq_inputSymbol]
              have hwk : (fun i => w₁.workTape i (w₁.workPos i)) =
                  (p.toRunPath ⟨m, by omega⟩).workTapeSymbols := by
                funext i
                simp only [Cfg.workTapeSymbols, hp₁ i, ht₁ i]
                have hbd : -(S : ℤ) ≤ ((w₁.workPos i).val : ℤ) - S ∧
                    ((w₁.workPos i).val : ℤ) - S ≤ S := by have := (w₁.workPos i).isLt; omega
                rw [dite_eq_left hbd]
                congr 1; apply Fin.ext; simp
              rwa [hin, hwk]
            · simp [w₂, toWinCfg, hnext, Action.apply]
            · simp [w₂, toWinCfg, hnext, Action.apply, ← ho₁, emitOut_eq]
            · simp [w₂, toWinCfg, hnext, Action.apply, hi₁]
            · intro i
              have hpos := hpos₂ i
              rw [hnext] at hpos
              simp only [w₂, toWinCfg, hnext, Action.apply, hp₁ i] at hpos ⊢
              omega
            · intro i j
              simp only [w₂, toWinCfg, hnext, Action.apply]
              by_cases hj : j = w₁.workPos i
              · subst hj
                rw [ite_eq_left rfl]
                have hposEq : (((w₁.workPos i).val : ℤ) - S) =
                    (p.toRunPath ⟨m, by omega⟩).workTapePos i :=
                  (hp₁ i).symm
                cases hw : (a.workTapes i).1 with
                | none =>
                  simp only [Option.getD_none, ht₁ i]
                  have hbd : -(S : ℤ) ≤ ((w₁.workPos i).val : ℤ) - S ∧
                      ((w₁.workPos i).val : ℤ) - S ≤ S := by have := (w₁.workPos i).isLt; omega
                  rw [dite_eq_left hbd]
                  congr 1; apply Fin.ext; simp
                | some sym =>
                  simp [hposEq, Function.update_self]
              · rw [ite_eq_right hj]
                have hposNe : ((j.val : ℤ) - S) ≠ (p.toRunPath ⟨m, by omega⟩).workTapePos i := by
                  rw [hp₁ i]
                  intro heq
                  exact hj (Fin.ext (by omega))
                have hbd : -(S : ℤ) ≤ (j.val : ℤ) - S ∧ (j.val : ℤ) - S ≤ S := by
                  have := j.isLt; omega
                cases hw : (a.workTapes i).1 with
                | none =>
                  simp only [ht₁ i, dite_eq_left hbd]
                  congr 1; apply Fin.ext; simp
                | some sym =>
                  simp only [Function.update_of_ne hposNe, ht₁ i, dite_eq_left hbd]
                  congr 1; apply Fin.ext; simp
          exact ⟨w₂, Relation.ReflTransGen.tail hreach₁ hws, hmat₂⟩
    obtain ⟨w, hreach, hmat⟩ := hpref p.toRunPath.length (Nat.lt_succ_self _)
    refine ⟨w, hreach, ?_, ?_⟩
    · exact hmat.1.symm.trans hhalt
    · rw [← hmat.2.1]; change outClass p.last.output = some true; rw [hout]; rfl
  · rintro ⟨w, hreach, hacc⟩
    have hback : ∀ w' : WinCfg k State x.length S,
        Relation.ReflTransGen (WinStep M x S) (winInit M x.length S) w' →
        ∃ p : M.ComputationPath x, MatchesWin p.last w' := by
      intro w' hr
      induction hr with
      | refl =>
        refine ⟨⟨RelSeries.singleton _ (M.initCfg x), rfl⟩, ?_⟩
        refine ⟨rfl, rfl, Fin.ext (by simp [MultiTapeNTM.initCfg, Cfg.init, winInit]),
          fun _ => by simp [MultiTapeNTM.initCfg, Cfg.init, winInit],
          fun _ _ => by simp [MultiTapeNTM.initCfg, Cfg.init, winInit]⟩
      | @tail w₁ w₂ _ hws ih =>
        obtain ⟨p, hs₁, ho₁, hi₁, hp₁, ht₁⟩ := ih
        obtain ⟨q, hq, a, htr, hst₂, ho₂, hi₂, hp₂, ht₂⟩ := hws
        have hstep : M.Step p.last (a.apply p.last) := by
          simp only [MultiTapeNTM.Step, hs₁, hq]
          refine ⟨a, ?_, rfl⟩
          have hin : p.last.inputSymbol = inputTapeAt x w₁.inputPos.val := by
            rw [← inputTapeAt_eq_inputSymbol, hi₁]
          have hwk : p.last.workTapeSymbols = fun i => w₁.workTape i (w₁.workPos i) := by
            funext i
            simp only [Cfg.workTapeSymbols, hp₁ i, ht₁ i]
            have hbd : -(S : ℤ) ≤ ((w₁.workPos i).val : ℤ) - S ∧
                ((w₁.workPos i).val : ℤ) - S ≤ S := by have := (w₁.workPos i).isLt; omega
            rw [dite_eq_left hbd]
            congr 1; apply Fin.ext; simp
          rwa [hin, hwk]
        refine ⟨⟨p.toRunPath.snoc (a.apply p.last) hstep, by
          rw [RelSeries.head_snoc]; exact p.head_eq⟩, ?_⟩
        simp only [RelSeries.last_snoc]
        refine ⟨by simp [Action.apply, hst₂], by simp [Action.apply, ← emitOut_eq, ho₁, ho₂],
          by simp [Action.apply, hi₁, hi₂], fun i => ?_, fun i z => ?_⟩
        · simp only [Action.apply, hp₁ i]; have := hp₂ i; omega
        · simp only [Action.apply]
          by_cases hz : -(S : ℤ) ≤ z ∧ z ≤ S
          · rw [dite_eq_left hz]
            let j : Fin (2 * S + 1) := ⟨(z + S).toNat, by omega⟩
            have hjz : (j.val : ℤ) - S = z := by simp [j]; omega
            rw [ht₂ i j]
            by_cases hjeq : j = w₁.workPos i
            · rw [ite_eq_left hjeq]
              have hzpos : z = p.last.workTapePos i := by rw [hp₁ i, ← hjeq, hjz]
              cases hw : (a.workTapes i).1 with
              | none =>
                simp only [Option.getD_none, ht₁ i, dite_eq_left hz]
                rfl
              | some sym =>
                simp [hzpos, Function.update_self]
            · rw [ite_eq_right hjeq]
              have hzpos : z ≠ p.last.workTapePos i := by
                rw [hp₁ i]
                intro heq
                exact hjeq (Fin.ext (by simp [j]; omega))
              cases hw : (a.workTapes i).1 with
              | none => simp only [ht₁ i, dite_eq_left hz]; rfl
              | some sym => simp only [Function.update_of_ne hzpos, ht₁ i, dite_eq_left hz]; rfl
          · rw [dite_eq_right hz]
            have hzpos : z ≠ p.last.workTapePos i := by
              rw [hp₁ i]; have := (w₁.workPos i).isLt; omega
            cases hw : (a.workTapes i).1 with
            | none => simp [ht₁ i, dite_eq_right hz]
            | some sym => simp [Function.update_of_ne hzpos, ht₁ i, dite_eq_right hz]
    obtain ⟨p, hs, ho, -, -, -⟩ := hback w hreach
    exact ⟨p, hs.trans hacc.1, (outClass_eq_some_true_iff _).mp (ho.trans hacc.2)⟩

-- Elementary asymptotic and bit-chunk arithmetic lemmas.

theorem sq_lt_two_pow {k : ℕ} (hk : 5 ≤ k) : k * k < 2 ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
  induction m with
  | zero => decide
  | succ m ih =>
    have hlin : 2 * (m + 5) + 1 < (m + 5) * (m + 5) := by
      have : 5 * (m + 5) ≤ (m + 5) * (m + 5) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hsq : (m + 5 + 1) * (m + 5 + 1) = (m + 5) * (m + 5) + (2 * (m + 5) + 1) := by
      rw [Nat.add_one_mul, Nat.mul_add_one]; omega
    rw [hsq, Nat.pow_succ']
    omega

theorem mul_log2_lt_self {M n : ℕ} (hn : 2 ^ max 5 (M + 1) ≤ n) : M * Nat.log 2 n < n := by
  have hk : max 5 (M + 1) ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) hn
  have h5 : 5 ≤ Nat.log 2 n := le_trans (le_max_left _ _) hk
  have hM : M < Nat.log 2 n := lt_of_lt_of_le (Nat.lt_succ_self M) (le_trans (le_max_right _ _) hk)
  calc M * Nat.log 2 n
      < Nat.log 2 n * Nat.log 2 n := Nat.mul_lt_mul_of_pos_right hM (by omega)
    _ < 2 ^ Nat.log 2 n := sq_lt_two_pow h5
    _ ≤ n := Nat.pow_log_le_self 2 (by
        have : 0 < 2 ^ max 5 (M + 1) := Nat.pow_pos (by omega)
        omega)

theorem log2_bitEncode_le {G : TCOrderedGraph} (hT : G.2.length = G.1 * G.1) (h5 : 5 ≤ G.1) :
    Nat.log 2 ((bitEncode G).length + 1) ≤ 3 * Nat.log 2 G.1 + 2 := by
  have hcube := length_bitEncode_tcOrderedGraph_lt_cube hT h5
  have hpow1 : G.1 < 2 ^ (Nat.log 2 G.1 + 1) := Nat.lt_pow_succ_log_self (by omega) G.1
  have hpow3 : G.1 ^ 3 < 2 ^ (3 * Nat.log 2 G.1 + 3) := by
    calc G.1 ^ 3
        < (2 ^ (Nat.log 2 G.1 + 1)) ^ 3 := Nat.pow_lt_pow_left hpow1 (by omega)
      _ = 2 ^ ((Nat.log 2 G.1 + 1) * 3) := (Nat.pow_mul 2 _ 3).symm
      _ = 2 ^ (3 * Nat.log 2 G.1 + 3) := by congr 1; omega
  have hlt : Nat.log 2 ((bitEncode G).length + 1) < 3 * Nat.log 2 G.1 + 3 :=
    Nat.log_lt_of_lt_pow (by omega) (lt_trans (by omega) hpow3)
  omega

-- Single-bit addition lemmas for bit-chunk updates.

theorem testBit_add_two_pow_of_false {x r : ℕ} (hx : x.testBit r = false) (j : ℕ) :
    (x + 2 ^ r).testBit j = if j = r then true else x.testBit j := by
  by_cases hj : j = r
  · subst hj
    rw [ite_eq_left rfl, Nat.add_comm, Nat.testBit_two_pow_add_eq, hx]
    rfl
  · rw [ite_eq_right hj]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hx
    have hxeven : (x / 2 ^ r) % 2 = 0 := by omega
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have hpow : 2 ^ r = 2 ^ j * 2 ^ (r - j) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      have hdiv : (x + 2 ^ r) / 2 ^ j = x / 2 ^ j + 2 ^ (r - j) := by
        rw [hpow, Nat.mul_comm (2 ^ j), Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))]
      have heven : 2 ^ (r - j) % 2 = 0 := by
        obtain ⟨d, hd⟩ : ∃ d, r - j = d + 1 := ⟨r - j - 1, by omega⟩
        rw [hd, Nat.pow_succ']; omega
      rw [hdiv]
      have hmod : (x / 2 ^ j + 2 ^ (r - j)) % 2 = (x / 2 ^ j) % 2 := by omega
      rw [hmod]
    · have hdivR : (x + 2 ^ r) / 2 ^ (r + 1) = x / 2 ^ (r + 1) := by
        have hxdecomp : x = x % 2 ^ r + 2 ^ r * (x / 2 ^ r) := by
          have := Nat.div_add_mod x (2 ^ r); omega
        have hq : x / 2 ^ r = 2 * ((x / 2 ^ r) / 2) := by omega
        have hmodlt : x % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.pow_pos (by omega))
        have h1 : x = x % 2 ^ r + 2 ^ (r + 1) * ((x / 2 ^ r) / 2) := by
          rw [Nat.pow_succ, Nat.mul_assoc, ← hq]; exact hxdecomp
        have h2 : x + 2 ^ r = (x % 2 ^ r + 2 ^ r) + 2 ^ (r + 1) * ((x / 2 ^ r) / 2) := by omega
        have h2lt : x % 2 ^ r + 2 ^ r < 2 ^ (r + 1) := by rw [Nat.pow_succ']; omega
        have h1lt : x % 2 ^ r < 2 ^ (r + 1) := lt_trans hmodlt (by rw [Nat.pow_succ']; omega)
        have hd1 : x / 2 ^ (r + 1) = (x / 2 ^ r) / 2 := by
          conv_lhs => rw [h1]
          rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)),
            Nat.div_eq_of_lt h1lt, Nat.zero_add]
        have hd2 : (x + 2 ^ r) / 2 ^ (r + 1) = (x / 2 ^ r) / 2 := by
          conv_lhs => rw [h2]
          rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)),
            Nat.div_eq_of_lt h2lt, Nat.zero_add]
        rw [hd1, hd2]
      have hpow : 2 ^ j = 2 ^ (r + 1) * 2 ^ (j - (r + 1)) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdivR]

theorem testBit_of_add_two_pow_eq {x y r : ℕ} (hy : y.testBit r = true)
    (heq : x + 2 ^ r = y) (j : ℕ) :
    x.testBit j = if j = r then false else y.testBit j := by
  have hx : x.testBit r = false := by
    have h : (x + 2 ^ r).testBit r = !(x.testBit r) := by
      rw [Nat.add_comm]; exact Nat.testBit_two_pow_add_eq x r
    rw [heq, hy] at h
    cases hx' : x.testBit r <;> simp [hx'] at h ⊢
  have hall := testBit_add_two_pow_of_false hx j
  rw [heq] at hall
  by_cases hj : j = r
  · subst hj; simpa using hx
  · simp only [ite_eq_right hj] at hall ⊢
    exact hall.symm

-- Bit-chunk tape cell decoding.

def decodeCell (pres val : Bool) : Option Bool :=
  if pres then some val else none

-- FO + TC simulation formulas for a fixed NTM `M` and constants `D, E, R`.

section SimFormulas

variable {k : ℕ} {State : Type} [Fintype State]

-- Configuration tuple arity and index layout.
def cfgArity (k R : ℕ) : ℕ := 1 + 3 + k + k * R + k * R

def idxCtrl (k R : ℕ) : Fin (cfgArity k R) := ⟨0, by unfold cfgArity; omega⟩

def idxIn (k R : ℕ) (j : Fin 3) : Fin (cfgArity k R) :=
  ⟨1 + j.val, by unfold cfgArity; omega⟩

def idxHead (k R : ℕ) (i : Fin k) : Fin (cfgArity k R) :=
  ⟨4 + i.val, by unfold cfgArity; omega⟩

def idxPres (k R : ℕ) (i : Fin k) (q : Fin R) : Fin (cfgArity k R) :=
  ⟨4 + k + i.val * R + q.val, by
    unfold cfgArity
    have h1 : i.val * R + q.val < k * R := by
      have hi : i.val + 1 ≤ k := i.isLt
      calc i.val * R + q.val
          < i.val * R + R := Nat.add_lt_add_left q.isLt _
        _ = (i.val + 1) * R := (Nat.add_one_mul _ _).symm
        _ ≤ k * R := Nat.mul_le_mul_right R hi
    omega⟩

def idxVal (k R : ℕ) (i : Fin k) (q : Fin R) : Fin (cfgArity k R) :=
  ⟨4 + k + k * R + i.val * R + q.val, by
    unfold cfgArity
    have h1 : i.val * R + q.val < k * R := by
      have hi : i.val + 1 ≤ k := i.isLt
      calc i.val * R + q.val
          < i.val * R + R := Nat.add_lt_add_left q.isLt _
        _ = (i.val + 1) * R := (Nat.add_one_mul _ _).symm
        _ ≤ k * R := Nat.mul_le_mul_right R hi
    omega⟩

-- `(ρ sVar).val = D * Nat.log 2 G.1 + E`.
def windowBoundF (D E sVar : ℕ) : TCFO :=
  existsN 4 (.and (log2F 0) (.and (isConstF D 1) (.and (isConstF E 2)
    (.and (finMulF 1 0 3) (finAddF 3 2 (sVar + 4))))))

theorem tcEval_windowBoundF (G : TCOrderedGraph) (D E : ℕ)
    (h2 : 2 ≤ G.1) (hD : D < G.1) (hE : E < G.1) (hS : D * Nat.log 2 G.1 + E < G.1)
    (ρ : ℕ → Fin G.1) (sVar : ℕ) :
    tcEval G ρ (tcBase G) (windowBoundF D E sVar) ↔
      (ρ sVar).val = D * Nat.log 2 G.1 + E := by
  simp only [windowBoundF, tcEval_existsN, tcEval_and, tcEval_log2F G h2,
    tcEval_isConstF, tcEval_finMulF, tcEval_finAddF]
  constructor
  · rintro ⟨v, h0, h1, h2', hmul, hadd⟩
    have hv0 : (v 0).val = Nat.log 2 G.1 := by simpa [extendEnv] using h0
    have hv1 : (v 1).val = D := by simpa [extendEnv] using h1
    have hv2 : (v 2).val = E := by simpa [extendEnv] using h2'
    have hmul' : (v 1).val * (v 0).val = (v 3).val := by simpa [extendEnv] using hmul
    have hadd' : (v 3).val + (v 2).val = (ρ sVar).val := by simpa [extendEnv] using hadd
    rw [← hadd', ← hmul', hv0, hv1, hv2]
  · intro hs
    have hloglt : Nat.log 2 G.1 < G.1 := Nat.log_lt_self 2 (by omega)
    let v : Fin 4 → Fin G.1 := fun i =>
      if i.val = 0 then ⟨Nat.log 2 G.1, hloglt⟩
      else if i.val = 1 then ⟨D, hD⟩
      else if i.val = 2 then ⟨E, hE⟩
      else ⟨D * Nat.log 2 G.1, by omega⟩
    refine ⟨v, by simp [extendEnv, v], by simp [extendEnv, v], by simp [extendEnv, v],
      by simp [extendEnv, v], by simp [extendEnv, v, hs]⟩

-- Input-head movement formula for `moveInputPos`.
def inputMoveF (pos pos' : Fin 3 → ℕ) : SignType → TCFO
  | 0 => tupleEqF pos pos'
  | -1 => .or (.and (tupleMinF pos) (tupleMinF pos')) (tupleSuccF pos' pos)
  | 1 =>
      existsN 3 (existsN 3 (.and
        (inputLenF (fun i => i.val + 3))
        (.and (tupleSuccF (d := 3) (fun i => i.val + 3) (fun i => i.val))
          (.or
            (.and (tupleEqF (fun i => pos i + 6) (fun i => i.val))
              (tupleEqF (fun i => pos' i + 6) (fun i => i.val)))
            (.and (tupleLtF (fun i => pos i + 6) (fun i => i.val))
              (tupleSuccF (d := 3) (fun i => pos i + 6) (fun i => pos' i + 6)))))))

theorem tcEval_inputMoveF (G : TCOrderedGraph) (hT : G.2.length = G.1 * G.1) (h5 : 5 ≤ G.1)
    (ρ : ℕ → Fin G.1) (pos pos' : Fin 3 → ℕ) (m : SignType)
    (hpos : tupleVal (ρ ∘ pos) < (bitEncode G).length + 2) :
    tcEval G ρ (tcBase G) (inputMoveF pos pos' m) ↔
      tupleVal (ρ ∘ pos') = (moveInputPos ⟨tupleVal (ρ ∘ pos), hpos⟩ m).val := by
  have hcube := length_bitEncode_tcOrderedGraph_lt_cube hT h5
  cases m with
  | zero =>
    simp only [inputMoveF, tcEval_tupleEqF, moveInputPos, SignType.zero_eq_zero,
      SignType.coe_zero, add_zero, Int.toNat_natCast, hpos, ↓reduceDIte]
    exact eq_comm
  | neg =>
    simp only [inputMoveF, tcEval_or, tcEval_and, tcEval_tupleMinF, tcEval_tupleSuccF,
      moveInputPos, SignType.neg_eq_neg_one]
    by_cases h0 : tupleVal (ρ ∘ pos) = 0
    · simp [h0]
    · have hlt : (↑(tupleVal (ρ ∘ pos)) + (-1 : ℤ)).toNat < (bitEncode G).length + 2 := by omega
      simp only [h0, false_and, false_or, SignType.coe_neg, SignType.coe_one, hlt, ↓reduceDIte]
      omega
  | pos =>
    simp only [inputMoveF, tcEval_existsN, tcEval_and, tcEval_or, tcEval_inputLenF G hT h5,
      tcEval_tupleSuccF, tcEval_tupleEqF, tcEval_tupleLtF, moveInputPos, SignType.pos_eq_one,
      SignType.coe_one]
    have e3 : ∀ v₁ v₂ : Fin 3 → Fin G.1,
        (extendEnv v₂ (extendEnv v₁ ρ) ∘ fun i : Fin 3 => i.val + 3) = v₁ :=
      fun _ _ => funext fun i => by simp [extendEnv_add, extendEnv_lt]
    have e0 : ∀ v₁ v₂ : Fin 3 → Fin G.1,
        (extendEnv v₂ (extendEnv v₁ ρ) ∘ fun i : Fin 3 => i.val) = v₂ :=
      fun _ _ => funext fun i => extendEnv_lt _ _ i
    have ep : ∀ v₁ v₂ : Fin 3 → Fin G.1,
        (extendEnv v₂ (extendEnv v₁ ρ) ∘ fun i : Fin 3 => pos i + 6) = ρ ∘ pos :=
      fun _ _ => funext fun i => by
        simp only [Function.comp_apply, show pos i + 6 = (pos i + 3) + 3 by omega, extendEnv_add]
    have ep' : ∀ v₁ v₂ : Fin 3 → Fin G.1,
        (extendEnv v₂ (extendEnv v₁ ρ) ∘ fun i : Fin 3 => pos' i + 6) = ρ ∘ pos' :=
      fun _ _ => funext fun i => by
        simp only [Function.comp_apply, show pos' i + 6 = (pos' i + 3) + 3 by omega, extendEnv_add]
    simp only [e3, e0, ep, ep']
    by_cases hR : tupleVal (ρ ∘ pos) = (bitEncode G).length + 1
    · have hge : ¬((↑((bitEncode G).length + 1) + (1 : ℤ)).toNat < (bitEncode G).length + 2) := by
        omega
      simp only [hR, hge, ↓reduceDIte]
      constructor
      · rintro ⟨v₁, v₂, hv1, hv2, ⟨h1, h2⟩ | ⟨hlt, _⟩⟩ <;> omega
      · intro heq
        refine ⟨ofNatTuple (by omega : 0 < G.1) 3 (bitEncode G).length,
          ofNatTuple (by omega : 0 < G.1) 3 ((bitEncode G).length + 1),
          tupleVal_ofNatTuple _ 3 _ (by omega), ?_, Or.inl ⟨?_, ?_⟩⟩
        · rw [tupleVal_ofNatTuple _ 3 _ (by omega), tupleVal_ofNatTuple _ 3 _ (by omega)]
        · rw [tupleVal_ofNatTuple _ 3 _ (by omega)]
        · rw [tupleVal_ofNatTuple _ 3 _ (by omega)]; exact heq
    · have hlt : (↑(tupleVal (ρ ∘ pos)) + (1 : ℤ)).toNat < (bitEncode G).length + 2 := by omega
      simp only [hlt, ↓reduceDIte]
      constructor
      · rintro ⟨v₁, v₂, hv1, hv2, ⟨h1, _⟩ | ⟨_, hs⟩⟩ <;> omega
      · intro heq
        refine ⟨ofNatTuple (by omega : 0 < G.1) 3 (bitEncode G).length,
          ofNatTuple (by omega : 0 < G.1) 3 ((bitEncode G).length + 1),
          tupleVal_ofNatTuple _ 3 _ (by omega), ?_, Or.inr ⟨?_, ?_⟩⟩
        · rw [tupleVal_ofNatTuple _ 3 _ (by omega), tupleVal_ofNatTuple _ 3 _ (by omega)]
        · rw [tupleVal_ofNatTuple _ 3 _ (by omega)]; omega
        · omega

-- Work-head movement inside `[0, 2 * S]`.
def headMoveF (D E h h' : ℕ) : SignType → TCFO
  | 0 => .eq h h'
  | -1 => isSuccF h' h
  | 1 => .and (isSuccF h h')
      (.exists (.exists (.and (windowBoundF D E 1) (.and (finAddF 1 1 0) (leF (h' + 2) 0)))))

theorem tcEval_headMoveF (G : TCOrderedGraph) (D E : ℕ)
    (h2 : 2 ≤ G.1) (hD : D < G.1) (hE : E < G.1) (h2S : 2 * (D * Nat.log 2 G.1 + E) + 1 < G.1)
    (ρ : ℕ → Fin G.1) (h h' : ℕ) (m : SignType)
    (hh : (ρ h).val < 2 * (D * Nat.log 2 G.1 + E) + 1) :
    tcEval G ρ (tcBase G) (headMoveF D E h h' m) ↔
      (ρ h').val < 2 * (D * Nat.log 2 G.1 + E) + 1 ∧
      ((ρ h').val : ℤ) = ((ρ h).val : ℤ) + m.cast := by
  cases m with
  | zero =>
    simp only [headMoveF, tcEval_eq, Fin.ext_iff, SignType.zero_eq_zero, SignType.coe_zero,
      add_zero]
    omega
  | neg =>
    simp only [headMoveF, tcEval_isSuccF, SignType.neg_eq_neg_one, SignType.coe_neg,
      SignType.coe_one]
    omega
  | pos =>
    simp only [headMoveF, tcEval_and, tcEval_isSuccF, tcEval_exists,
      tcEval_windowBoundF G D E h2 hD hE (by omega), tcEval_finAddF, tcEval_leF,
      consEnv_zero, consEnv_succ, SignType.pos_eq_one, SignType.coe_one]
    constructor
    · rintro ⟨hsucc, s, tw, hs, hadd, hle⟩
      omega
    · rintro ⟨hlt, heq⟩
      refine ⟨by omega, ⟨D * Nat.log 2 G.1 + E, by omega⟩,
        ⟨2 * (D * Nat.log 2 G.1 + E), by omega⟩, rfl, by simp; omega, by simp; omega⟩

-- Read a single work-tape cell at `head` from bit-chunks `(pres, val)`.
def readCellF {R : ℕ} (pres val : Fin R → ℕ) (head : ℕ) (sym : Option Bool) : TCFO :=
  existsN 3 (.and (log2F 0) (.and (finDivModF (head + 3) 0 1 2)
    (bigOr (List.ofFn fun q : Fin R =>
      .and (isConstF q.val 1)
        (match sym with
        | none => .not (bitF (pres q + 3) 2)
        | some false => .and (bitF (pres q + 3) 2) (.not (bitF (val q + 3) 2))
        | some true => .and (bitF (pres q + 3) 2) (bitF (val q + 3) 2))))))

theorem tcEval_readCellF {R : ℕ} (G : TCOrderedGraph) (h2 : 2 ≤ G.1)
    (ρ : ℕ → Fin G.1) (pres val : Fin R → ℕ) (head : ℕ) (sym : Option Bool)
    (hhead : (ρ head).val < R * Nat.log 2 G.1) :
    tcEval G ρ (tcBase G) (readCellF pres val head sym) ↔
      let b := Nat.log 2 G.1
      have hb : 0 < b := Nat.log_pos (by omega) h2
      have hq : (ρ head).val / b < R := by
        rw [Nat.div_lt_iff_lt_mul hb]; exact hhead
      decodeCell
        ((ρ (pres ⟨(ρ head).val / b, hq⟩)).val.testBit ((ρ head).val % b))
        ((ρ (val ⟨(ρ head).val / b, hq⟩)).val.testBit ((ρ head).val % b)) = sym := by
  have hb : 0 < Nat.log 2 G.1 := Nat.log_pos (by omega) h2
  have hq : (ρ head).val / Nat.log 2 G.1 < R := (Nat.div_lt_iff_lt_mul hb).mpr hhead
  simp only [readCellF, tcEval_existsN, tcEval_and, tcEval_log2F G h2, tcEval_finDivModF,
    tcEval_bigOr, List.mem_ofFn, exists_exists_eq_and, tcEval_isConstF]
  constructor
  · rintro ⟨v, h0, ⟨hrm, hdm⟩, q, hqeq, hcell⟩
    have hv0 : (v 0).val = Nat.log 2 G.1 := by simpa [extendEnv] using h0
    have hv1 : (v 1).val = q.val := by simpa [extendEnv] using hqeq
    have hrm' : (v 2).val < Nat.log 2 G.1 := by simpa [extendEnv, hv0] using hrm
    have hdm' : q.val * Nat.log 2 G.1 + (v 2).val = (ρ head).val := by
      simpa [extendEnv, hv0, hv1] using hdm
    have hqval : q.val = (ρ head).val / Nat.log 2 G.1 := by
      rw [← hdm', Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hrm', Nat.add_zero]
    have hrval : (v 2).val = (ρ head).val % Nat.log 2 G.1 := by
      rw [← hdm', Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrm']
    have hqfin : q = ⟨(ρ head).val / Nat.log 2 G.1, hq⟩ := Fin.ext hqval
    subst hqfin
    have hr2 : (extendEnv v ρ 2).val = (ρ head).val % Nat.log 2 G.1 := by
      simpa [extendEnv] using hrval
    cases sym with
    | none =>
      simp only [tcEval_not, tcEval_bitF G h2, extendEnv_add, hr2] at hcell
      have hf : (ρ (pres ⟨(ρ head).val / Nat.log 2 G.1, hq⟩)).val.testBit
          ((ρ head).val % Nat.log 2 G.1) = false := Bool.eq_false_iff.mpr hcell
      simp [decodeCell, hf]
    | some bv =>
      cases bv with
      | false =>
        simp only [tcEval_and, tcEval_not, tcEval_bitF G h2, extendEnv_add, hr2] at hcell
        have hf : (ρ (val ⟨(ρ head).val / Nat.log 2 G.1, hq⟩)).val.testBit
            ((ρ head).val % Nat.log 2 G.1) = false := Bool.eq_false_iff.mpr hcell.2
        simp [decodeCell, hcell.1, hf]
      | true =>
        simp only [tcEval_and, tcEval_bitF G h2, extendEnv_add, hr2] at hcell
        simp [decodeCell, hcell.1, hcell.2]
  · intro hdec
    have hblt : Nat.log 2 G.1 < G.1 := Nat.log_lt_self 2 (by omega)
    have hqlt : (ρ head).val / Nat.log 2 G.1 < G.1 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (ρ head).isLt
    have hrlt : (ρ head).val % Nat.log 2 G.1 < G.1 :=
      lt_trans (Nat.mod_lt _ hb) hblt
    let v : Fin 3 → Fin G.1 := fun i =>
      if i.val = 0 then ⟨Nat.log 2 G.1, hblt⟩
      else if i.val = 1 then ⟨(ρ head).val / Nat.log 2 G.1, hqlt⟩
      else ⟨(ρ head).val % Nat.log 2 G.1, hrlt⟩
    refine ⟨v, by simp [extendEnv, v], ⟨by simp [extendEnv, v, Nat.mod_lt _ hb], ?_⟩,
      ⟨(ρ head).val / Nat.log 2 G.1, hq⟩, by simp [extendEnv, v], ?_⟩
    · have hv0 : (extendEnv v ρ 0).val = Nat.log 2 G.1 := by simp [extendEnv, v]
      have hv1 : (extendEnv v ρ 1).val = (ρ head).val / Nat.log 2 G.1 := by simp [extendEnv, v]
      have hv2 : (extendEnv v ρ 2).val = (ρ head).val % Nat.log 2 G.1 := by simp [extendEnv, v]
      rw [hv0, hv1, hv2, extendEnv_add, Nat.mul_comm, Nat.div_add_mod]
    · cases sym with
      | none =>
        simp only [tcEval_not, tcEval_bitF G h2, extendEnv_add]
        simp only [decodeCell] at hdec
        cases hp : (ρ (pres ⟨(ρ head).val / Nat.log 2 G.1, hq⟩)).val.testBit
            ((ρ head).val % Nat.log 2 G.1) with
        | false => simp [extendEnv, v, hp]
        | true => rw [hp] at hdec; simp at hdec
      | some bv =>
        simp only [decodeCell] at hdec
        cases hp : (ρ (pres ⟨(ρ head).val / Nat.log 2 G.1, hq⟩)).val.testBit
            ((ρ head).val % Nat.log 2 G.1) with
        | false => rw [hp] at hdec; simp at hdec
        | true =>
          rw [hp] at hdec
          simp only [↓reduceIte, Option.some.injEq] at hdec
          cases bv with
          | false =>
            simp only [tcEval_and, tcEval_not, tcEval_bitF G h2, extendEnv_add]
            simp [extendEnv, v, hp, hdec]
          | true =>
            simp only [tcEval_and, tcEval_bitF G h2, extendEnv_add]
            simp [extendEnv, v, hp, hdec]

-- Single-bit update on a chunk `c -> c'` at bit index `r`.
def updateBitF (c c' r : ℕ) : Bool → TCFO
  | true =>
      .or (.and (bitF c r) (.eq c c'))
        (.and (.not (bitF c r))
          (.exists (.and (pow2F (r + 1) 0) (finAddF (c + 1) 0 (c' + 1)))))
  | false =>
      .or (.and (.not (bitF c r)) (.eq c c'))
        (.and (bitF c r)
          (.exists (.and (pow2F (r + 1) 0) (finAddF (c' + 1) 0 (c + 1)))))

theorem tcEval_updateBitF (G : TCOrderedGraph) (h2 : 2 ≤ G.1) (ρ : ℕ → Fin G.1)
    (c c' r : ℕ) (newBit : Bool) (hr : (ρ r).val < Nat.log 2 G.1) :
    tcEval G ρ (tcBase G) (updateBitF c c' r newBit) ↔
      (∀ j, (ρ c').val.testBit j = if j = (ρ r).val then newBit else (ρ c).val.testBit j) := by
  have hpowlt : 2 ^ (ρ r).val < G.1 :=
    lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) hr) (Nat.pow_log_le_self 2 (by omega))
  cases newBit with
  | true =>
    simp only [updateBitF, tcEval_or, tcEval_and, tcEval_not, tcEval_bitF G h2, tcEval_eq,
      tcEval_exists, tcEval_pow2F G h2, tcEval_finAddF, consEnv_zero, consEnv_succ]
    constructor
    · rintro (⟨hb, heq⟩ | ⟨hnb, p, hp, hadd⟩)
      · intro j; rw [← heq]; split_ifs with hj
        · subst hj; exact hb
        · rfl
      · have hbf : (ρ c).val.testBit (ρ r).val = false := Bool.eq_false_iff.mpr hnb
        intro j
        rw [← hadd, hp]
        exact testBit_add_two_pow_of_false hbf j
    · intro hall
      cases hb : (ρ c).val.testBit (ρ r).val with
      | true =>
        left
        refine ⟨rfl, Fin.ext (Nat.eq_of_testBit_eq fun j => ?_)⟩
        rw [hall j]; split_ifs with hj
        · subst hj; exact hb
        · rfl
      | false =>
        right
        refine ⟨by simp, ⟨2 ^ (ρ r).val, hpowlt⟩, rfl, ?_⟩
        apply Nat.eq_of_testBit_eq
        intro j
        rw [testBit_add_two_pow_of_false hb j, hall j]
  | false =>
    simp only [updateBitF, tcEval_or, tcEval_and, tcEval_not, tcEval_bitF G h2, tcEval_eq,
      tcEval_exists, tcEval_pow2F G h2, tcEval_finAddF, consEnv_zero, consEnv_succ]
    constructor
    · rintro (⟨hnb, heq⟩ | ⟨hb, p, hp, hadd⟩)
      · have hbf : (ρ c).val.testBit (ρ r).val = false := Bool.eq_false_iff.mpr hnb
        intro j; rw [← heq]; split_ifs with hj
        · subst hj; exact hbf
        · rfl
      · intro j
        rw [hp] at hadd
        exact testBit_of_add_two_pow_eq hb hadd j
    · intro hall
      cases hb : (ρ c).val.testBit (ρ r).val with
      | false =>
        left
        refine ⟨by simp, Fin.ext (Nat.eq_of_testBit_eq fun j => ?_)⟩
        rw [hall j]; split_ifs with hj
        · subst hj; exact hb
        · rfl
      | true =>
        right
        refine ⟨rfl, ⟨2 ^ (ρ r).val, hpowlt⟩, rfl, ?_⟩
        have hbf : (ρ c').val.testBit (ρ r).val = false := by simpa using hall (ρ r).val
        apply Nat.eq_of_testBit_eq
        intro j
        rw [testBit_add_two_pow_of_false hbf j, hall j]
        split_ifs with hj
        · subst hj; exact hb.symm
        · rfl

-- Work-tape write update formula at `head` for action `w : Option (Option Bool)`.
def writeCellF {R : ℕ} (pres val pres' val' : Fin R → ℕ) (head : ℕ) :
    Option (Option Bool) → TCFO
  | none =>
      bigAnd (List.ofFn fun q : Fin R =>
        .and (.eq (pres q) (pres' q)) (.eq (val q) (val' q)))
  | some sym =>
      existsN 3 (.and (log2F 0) (.and (finDivModF (head + 3) 0 1 2)
        (bigOr (List.ofFn fun q : Fin R =>
          .and (isConstF q.val 1)
            (.and
              (bigAnd (List.ofFn fun q₁ : Fin R =>
                if q₁ = q then tt
                else .and (.eq (pres q₁ + 3) (pres' q₁ + 3)) (.eq (val q₁ + 3) (val' q₁ + 3))))
              (.and (updateBitF (pres q + 3) (pres' q + 3) 2 sym.isSome)
                (updateBitF (val q + 3) (val' q + 3) 2 (sym == some true))))))))

theorem tcEval_writeCellF_iff {R : ℕ} (G : TCOrderedGraph) (h2 : 2 ≤ G.1)
    (ρ : ℕ → Fin G.1) (pres val pres' val' : Fin R → ℕ) (head : ℕ)
    (w : Option (Option Bool)) (hhead : (ρ head).val < R * Nat.log 2 G.1) :
    tcEval G ρ (tcBase G) (writeCellF pres val pres' val' head w) ↔
      let b := Nat.log 2 G.1
      have hb : 0 < b := Nat.log_pos (by omega) h2
      have hq : (ρ head).val / b < R := (Nat.div_lt_iff_lt_mul hb).mpr hhead
      match w with
      | none => ∀ q : Fin R, ρ (pres q) = ρ (pres' q) ∧ ρ (val q) = ρ (val' q)
      | some sym =>
          let q0 : Fin R := ⟨(ρ head).val / b, hq⟩
          let r0 : ℕ := (ρ head).val % b
          (∀ q₁ : Fin R, q₁ ≠ q0 → ρ (pres q₁) = ρ (pres' q₁) ∧ ρ (val q₁) = ρ (val' q₁)) ∧
          (∀ j, (ρ (pres' q0)).val.testBit j =
            if j = r0 then sym.isSome else (ρ (pres q0)).val.testBit j) ∧
          (∀ j, (ρ (val' q0)).val.testBit j =
            if j = r0 then (sym == some true) else (ρ (val q0)).val.testBit j) := by
  have hb : 0 < Nat.log 2 G.1 := Nat.log_pos (by omega) h2
  have hq : (ρ head).val / Nat.log 2 G.1 < R := (Nat.div_lt_iff_lt_mul hb).mpr hhead
  cases w with
  | none =>
    simp [writeCellF, tcEval_bigAnd]
  | some sym =>
    simp only [writeCellF, tcEval_existsN, tcEval_and, tcEval_log2F G h2, tcEval_finDivModF,
      tcEval_bigOr, List.mem_ofFn, exists_exists_eq_and, tcEval_isConstF, tcEval_bigAnd,
      forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · rintro ⟨v, h0, ⟨hrm, hdm⟩, q, hqeq, hother, hupdP, hupdV⟩
      have hv0 : (v 0).val = Nat.log 2 G.1 := by simpa [extendEnv] using h0
      have hv1 : (v 1).val = q.val := by simpa [extendEnv] using hqeq
      have hrm' : (v 2).val < Nat.log 2 G.1 := by simpa [extendEnv, hv0] using hrm
      have hdm' : q.val * Nat.log 2 G.1 + (v 2).val = (ρ head).val := by
        simpa [extendEnv, hv0, hv1] using hdm
      have hqval : q.val = (ρ head).val / Nat.log 2 G.1 := by
        rw [← hdm', Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hrm', Nat.add_zero]
      have hrval : (v 2).val = (ρ head).val % Nat.log 2 G.1 := by
        rw [← hdm', Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrm']
      have hqfin : q = ⟨(ρ head).val / Nat.log 2 G.1, hq⟩ := Fin.ext hqval
      subst hqfin
      have hr2 : (extendEnv v ρ 2).val < Nat.log 2 G.1 := by simpa [extendEnv] using hrm'
      rw [tcEval_updateBitF G h2 _ _ _ _ sym.isSome hr2] at hupdP
      rw [tcEval_updateBitF G h2 _ _ _ _ (sym == some true) hr2] at hupdV
      refine ⟨fun q₁ hne => ?_, ?_, ?_⟩
      · have h1 := hother q₁
        rw [ite_eq_right hne] at h1
        simpa [extendEnv] using h1
      · simpa [extendEnv, hrval] using hupdP
      · simpa [extendEnv, hrval] using hupdV
    · rintro ⟨hother, hupdP, hupdV⟩
      have hblt : Nat.log 2 G.1 < G.1 := Nat.log_lt_self 2 (by omega)
      have hqlt : (ρ head).val / Nat.log 2 G.1 < G.1 :=
        lt_of_le_of_lt (Nat.div_le_self _ _) (ρ head).isLt
      have hrlt : (ρ head).val % Nat.log 2 G.1 < G.1 := lt_trans (Nat.mod_lt _ hb) hblt
      let v : Fin 3 → Fin G.1 := fun i =>
        if i.val = 0 then ⟨Nat.log 2 G.1, hblt⟩
        else if i.val = 1 then ⟨(ρ head).val / Nat.log 2 G.1, hqlt⟩
        else ⟨(ρ head).val % Nat.log 2 G.1, hrlt⟩
      have hr2 : (extendEnv v ρ 2).val < Nat.log 2 G.1 := by
        simp [extendEnv, v, Nat.mod_lt _ hb]
      refine ⟨v, by simp [extendEnv, v], ⟨by simp [extendEnv, v, Nat.mod_lt _ hb], ?_⟩,
        ⟨(ρ head).val / Nat.log 2 G.1, hq⟩, by simp [extendEnv, v], fun q₁ => ?_, ?_, ?_⟩
      · have hv0 : (extendEnv v ρ 0).val = Nat.log 2 G.1 := by simp [extendEnv, v]
        have hv1 : (extendEnv v ρ 1).val = (ρ head).val / Nat.log 2 G.1 := by simp [extendEnv, v]
        have hv2 : (extendEnv v ρ 2).val = (ρ head).val % Nat.log 2 G.1 := by simp [extendEnv, v]
        rw [hv0, hv1, hv2, extendEnv_add, Nat.mul_comm, Nat.div_add_mod]
      · by_cases hne : q₁ = ⟨(ρ head).val / Nat.log 2 G.1, hq⟩
        · rw [ite_eq_left hne]; simp
        · rw [ite_eq_right hne]; simpa [extendEnv] using hother q₁ hne
      · rw [tcEval_updateBitF G h2 _ _ _ _ sym.isSome hr2]
        simpa [extendEnv, v] using hupdP
      · rw [tcEval_updateBitF G h2 _ _ _ _ (sym == some true) hr2]
        simpa [extendEnv, v] using hupdV

-- Full configuration formulas for a fixed NTM `M` and parameters `D, E, R`.

def actionEquiv (k : ℕ) (State : Type) :
    Action k Bool State ≃
      SignType × (Fin k → Option (Option Bool) × SignType) × Option Bool × Option State where
  toFun a := (a.inputTape, a.workTapes, a.output, a.state)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[instance_reducible]
noncomputable def actionFintype (k : ℕ) (State : Type) [Fintype State] :
    Fintype (Action k Bool State) :=
  Fintype.ofEquiv _ (actionEquiv k State).symm

noncomputable def ctrlEquiv (State : Type) [Fintype State] :
    (Option State × Option Bool) ≃ Fin (Fintype.card (Option State × Option Bool)) :=
  Fintype.equivFin (Option State × Option Bool)

noncomputable def cfgInitF (M : MultiTapeNTM k Bool State) (D E R : ℕ)
    (xs : Fin (cfgArity k R) → ℕ) : TCFO :=
  .and (isConstF (ctrlEquiv State (some M.q₀, none)).val (xs (idxCtrl k R)))
    (.and (isMinF (xs (idxIn k R 0)))
    (.and (isMinF (xs (idxIn k R 1)))
    (.and (isConstF 1 (xs (idxIn k R 2)))
    (.and (bigAnd (List.ofFn fun i : Fin k => windowBoundF D E (xs (idxHead k R i))))
      (bigAnd (List.ofFn fun i : Fin k =>
        bigAnd (List.ofFn fun q : Fin R =>
          .and (isMinF (xs (idxPres k R i q))) (isMinF (xs (idxVal k R i q))))))))))

noncomputable def cfgAcceptF (k R : ℕ) (State : Type) [Fintype State]
    (ys : Fin (cfgArity k R) → ℕ) : TCFO :=
  isConstF (ctrlEquiv State (none, some true)).val (ys (idxCtrl k R))

noncomputable def cfgStepForF (k : ℕ) (State : Type) [Fintype State] (D E R : ℕ)
    (q : State) (out σIn : Option Bool) (τ : Fin k → Option Bool)
    (a : Action k Bool State) : TCFO :=
  let A := cfgArity k R
  .and (isConstF (ctrlEquiv State (some q, out)).val (idxCtrl k R).val)
    (.and (isConstF (ctrlEquiv State (a.state, emitOut out a.output)).val (A + (idxCtrl k R).val))
    (.and (inputSymbolF (fun j => (idxIn k R j).val) σIn)
    (.and (inputMoveF (fun j => (idxIn k R j).val) (fun j => A + (idxIn k R j).val) a.inputTape)
      (bigAnd (List.ofFn fun i : Fin k =>
        .and (readCellF (fun q => (idxPres k R i q).val) (fun q => (idxVal k R i q).val)
          (idxHead k R i).val (τ i))
        (.and (headMoveF D E (idxHead k R i).val (A + (idxHead k R i).val) (a.workTapes i).2)
          (writeCellF (fun q => (idxPres k R i q).val) (fun q => (idxVal k R i q).val)
            (fun q => A + (idxPres k R i q).val) (fun q => A + (idxVal k R i q).val)
            (idxHead k R i).val (a.workTapes i).1)))))))

noncomputable def cfgStepF (M : MultiTapeNTM k Bool State) (D E R : ℕ) : TCFO := by
  classical
  letI : Fintype (Action k Bool State) := actionFintype k State
  exact bigOr
    ((Finset.univ.filter fun t :
        State × Option Bool × Option Bool × (Fin k → Option Bool) × Action k Bool State =>
      M.Tr t.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).toList.map fun t =>
      cfgStepForF k State D E R t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)

noncomputable def bigGraphSimF (M : MultiTapeNTM k Bool State) (D E R : ℕ) : TCFO :=
  let A := cfgArity k R
  existsN A (existsN A
    (.and (cfgInitF M D E R (fun i => A + i.val))
      (.and (cfgAcceptF k R State (fun i => i.val))
        (tcTuples (a := A) (cfgStepF M D E R) (fun i => A + i.val) (fun i => i.val)))))

-- Bisimulation between `Fin (cfgArity k R) → Fin G.1` and `WinCfg k State |bitEncode G| S`.

def EncodesCfg {G : TCOrderedGraph} {D E R : ℕ}
    (v : Fin (cfgArity k R) → Fin G.1)
    (w : WinCfg k State (bitEncode G).length (D * Nat.log 2 G.1 + E))
    (h2 : 2 ≤ G.1)
    (hRB : 2 * (D * Nat.log 2 G.1 + E) + 1 ≤ R * Nat.log 2 G.1) : Prop :=
  (v (idxCtrl k R)).val = (ctrlEquiv State (w.state, w.out)).val ∧
  tupleVal (fun j => v (idxIn k R j)) = w.inputPos.val ∧
  (∀ i : Fin k, (v (idxHead k R i)).val = (w.workPos i).val) ∧
  (∀ (i : Fin k) (u : Fin (2 * (D * Nat.log 2 G.1 + E) + 1)),
    have hb : 0 < Nat.log 2 G.1 := Nat.log_pos (by omega) h2
    have hq : u.val / Nat.log 2 G.1 < R :=
      (Nat.div_lt_iff_lt_mul hb).mpr (lt_of_lt_of_le u.isLt hRB)
    decodeCell
      ((v (idxPres k R i ⟨u.val / Nat.log 2 G.1, hq⟩)).val.testBit (u.val % Nat.log 2 G.1))
      ((v (idxVal k R i ⟨u.val / Nat.log 2 G.1, hq⟩)).val.testBit (u.val % Nat.log 2 G.1)) =
      w.workTape i u)

-- Construct the canonical tuple encoding a `WinCfg`.
noncomputable def encodeWinCfg {G : TCOrderedGraph} {D E R : ℕ}
    (w : WinCfg k State (bitEncode G).length (D * Nat.log 2 G.1 + E))
    (h2 : 2 ≤ G.1)
    (hCtrl : Fintype.card (Option State × Option Bool) < G.1)
    (h2S : 2 * (D * Nat.log 2 G.1 + E) + 1 < G.1) :
    Fin (cfgArity k R) → Fin G.1 :=
  let b := Nat.log 2 G.1
  let S := D * b + E
  fun idx =>
    if idx.val = 0 then
      ⟨(ctrlEquiv State (w.state, w.out)).val, lt_trans (ctrlEquiv State _).isLt hCtrl⟩
    else if h1 : idx.val < 4 then
      ofNatTuple (by omega : 0 < G.1) 3 w.inputPos.val ⟨idx.val - 1, by omega⟩
    else if h2' : idx.val < 4 + k then
      ⟨(w.workPos ⟨idx.val - 4, by omega⟩).val, lt_trans (w.workPos _).isLt h2S⟩
    else if h3 : idx.val < 4 + k + k * R then
      let off := idx.val - (4 + k)
      let i : Fin k := ⟨off / R, by
        by_cases hR0 : R = 0
        · subst hR0; simp at h3; omega
        · exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hR0)).mpr (by omega)⟩
      let q : ℕ := off % R
      ⟨Nat.ofBits (fun r : Fin b =>
          if hu : q * b + r.val < 2 * S + 1 then (w.workTape i ⟨q * b + r.val, hu⟩).isSome
          else false),
        lt_of_lt_of_le (Nat.ofBits_lt_two_pow _) (Nat.pow_log_le_self 2 (by omega))⟩
    else
      let off := idx.val - (4 + k + k * R)
      let i : Fin k := ⟨off / R, by
        by_cases hR0 : R = 0
        · subst hR0; have := idx.isLt; unfold cfgArity at this; omega
        · have := idx.isLt; unfold cfgArity at this
          exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hR0)).mpr (by omega)⟩
      let q : ℕ := off % R
      ⟨Nat.ofBits (fun r : Fin b =>
          if hu : q * b + r.val < 2 * S + 1 then (w.workTape i ⟨q * b + r.val, hu⟩ == some true)
          else false),
        lt_of_lt_of_le (Nat.ofBits_lt_two_pow _) (Nat.pow_log_le_self 2 (by omega))⟩

private theorem encodeWinCfg_idxCtrl {G : TCOrderedGraph} {D E R : ℕ}
    (w : WinCfg k State (bitEncode G).length (D * Nat.log 2 G.1 + E))
    (h2 : 2 ≤ G.1) (hCtrl : Fintype.card (Option State × Option Bool) < G.1)
    (h2S : 2 * (D * Nat.log 2 G.1 + E) + 1 < G.1) :
    (encodeWinCfg w h2 hCtrl h2S (idxCtrl k R)).val =
      (ctrlEquiv State (w.state, w.out)).val := by
  simp [encodeWinCfg, idxCtrl]

private theorem encodeWinCfg_idxIn {G : TCOrderedGraph} {D E R : ℕ}
    (w : WinCfg k State (bitEncode G).length (D * Nat.log 2 G.1 + E))
    (h2 : 2 ≤ G.1) (hCtrl : Fintype.card (Option State × Option Bool) < G.1)
    (h2S : 2 * (D * Nat.log 2 G.1 + E) + 1 < G.1) (j : Fin 3) :
    encodeWinCfg w h2 hCtrl h2S (idxIn k R j) =
      ofNatTuple (by omega : 0 < G.1) 3 w.inputPos.val j := by
  simp only [encodeWinCfg, idxIn]
  rw [ite_eq_right (by omega), dite_eq_left (by omega)]
  congr 1; apply Fin.ext; simp

private theorem encodeWinCfg_idxHead {G : TCOrderedGraph} {D E R : ℕ}
    (w : WinCfg k State (bitEncode G).length (D * Nat.log 2 G.1 + E))
    (h2 : 2 ≤ G.1) (hCtrl : Fintype.card (Option State × Option Bool) < G.1)
    (h2S : 2 * (D * Nat.log 2 G.1 + E) + 1 < G.1) (i : Fin k) :
    (encodeWinCfg w h2 hCtrl h2S (idxHead k R i)).val = (w.workPos i).val := by
  simp only [encodeWinCfg, idxHead]
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
  simp

private theorem encodeWinCfg_idxPres {G : TCOrderedGraph} {D E R : ℕ}
    (w : WinCfg k State (bitEncode G).length (D * Nat.log 2 G.1 + E))
    (h2 : 2 ≤ G.1) (hCtrl : Fintype.card (Option State × Option Bool) < G.1)
    (h2S : 2 * (D * Nat.log 2 G.1 + E) + 1 < G.1) (i : Fin k) (q : Fin R) :
    (encodeWinCfg w h2 hCtrl h2S (idxPres k R i q)).val =
      Nat.ofBits (fun r : Fin (Nat.log 2 G.1) =>
        if hu : q.val * Nat.log 2 G.1 + r.val < 2 * (D * Nat.log 2 G.1 + E) + 1 then
          (w.workTape i ⟨q.val * Nat.log 2 G.1 + r.val, hu⟩).isSome
        else false) := by
  have hR : 0 < R := Nat.lt_of_le_of_lt (Nat.zero_le _) q.isLt
  have hlt : i.val * R + q.val < k * R := by
    calc i.val * R + q.val < i.val * R + R := Nat.add_lt_add_left q.isLt _
      _ = (i.val + 1) * R := (Nat.add_one_mul _ _).symm
      _ ≤ k * R := Nat.mul_le_mul_right R i.isLt
  simp only [encodeWinCfg, idxPres]
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_left (by omega)]
  have hoff : 4 + k + i.val * R + q.val - (4 + k) = i.val * R + q.val := by omega
  have hdiv : (i.val * R + q.val) / R = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt q.isLt, Nat.add_zero]
  have hmod : (i.val * R + q.val) % R = q.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
  dsimp only
  simp only [hoff, hmod]
  congr 1; funext r
  have : (⟨(i.val * R + q.val) / R, by omega⟩ : Fin k) = i := Fin.ext hdiv
  rw [this]

private theorem encodeWinCfg_idxVal {G : TCOrderedGraph} {D E R : ℕ}
    (w : WinCfg k State (bitEncode G).length (D * Nat.log 2 G.1 + E))
    (h2 : 2 ≤ G.1) (hCtrl : Fintype.card (Option State × Option Bool) < G.1)
    (h2S : 2 * (D * Nat.log 2 G.1 + E) + 1 < G.1) (i : Fin k) (q : Fin R) :
    (encodeWinCfg w h2 hCtrl h2S (idxVal k R i q)).val =
      Nat.ofBits (fun r : Fin (Nat.log 2 G.1) =>
        if hu : q.val * Nat.log 2 G.1 + r.val < 2 * (D * Nat.log 2 G.1 + E) + 1 then
          (w.workTape i ⟨q.val * Nat.log 2 G.1 + r.val, hu⟩ == some true)
        else false) := by
  have hR : 0 < R := Nat.lt_of_le_of_lt (Nat.zero_le _) q.isLt
  have hlt : i.val * R + q.val < k * R := by
    calc i.val * R + q.val < i.val * R + R := Nat.add_lt_add_left q.isLt _
      _ = (i.val + 1) * R := (Nat.add_one_mul _ _).symm
      _ ≤ k * R := Nat.mul_le_mul_right R i.isLt
  simp only [encodeWinCfg, idxVal]
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega)]
  have hoff : 4 + k + k * R + i.val * R + q.val - (4 + k + k * R) = i.val * R + q.val := by omega
  have hdiv : (i.val * R + q.val) / R = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt q.isLt, Nat.add_zero]
  have hmod : (i.val * R + q.val) % R = q.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
  dsimp only
  simp only [hoff, hmod]
  congr 1; funext r
  have : (⟨(i.val * R + q.val) / R, by omega⟩ : Fin k) = i := Fin.ext hdiv
  rw [this]

private theorem encodesCfg_encodeWinCfg {G : TCOrderedGraph} {D E R : ℕ}
    (w : WinCfg k State (bitEncode G).length (D * Nat.log 2 G.1 + E))
    (hT : G.2.length = G.1 * G.1) (h5 : 5 ≤ G.1)
    (hCtrl : Fintype.card (Option State × Option Bool) < G.1)
    (h2S : 2 * (D * Nat.log 2 G.1 + E) + 1 < G.1)
    (hRB : 2 * (D * Nat.log 2 G.1 + E) + 1 ≤ R * Nat.log 2 G.1) :
    EncodesCfg (encodeWinCfg w (by omega) hCtrl h2S) w (by omega) hRB := by
  have hcube := length_bitEncode_tcOrderedGraph_lt_cube hT h5
  refine ⟨encodeWinCfg_idxCtrl w (by omega) hCtrl h2S, ?_,
    encodeWinCfg_idxHead w (by omega) hCtrl h2S, fun i u => ?_⟩
  · have hin : (fun j => encodeWinCfg w (by omega) hCtrl h2S (idxIn k R j)) =
        ofNatTuple (by omega : 0 < G.1) 3 w.inputPos.val :=
      funext (encodeWinCfg_idxIn w (by omega) hCtrl h2S)
    rw [hin, tupleVal_ofNatTuple _ 3 _ (lt_trans w.inputPos.isLt hcube)]
  · dsimp only
    have hb : 0 < Nat.log 2 G.1 := Nat.log_pos (by omega) (by omega)
    have hq : u.val / Nat.log 2 G.1 < R :=
      (Nat.div_lt_iff_lt_mul hb).mpr (lt_of_lt_of_le u.isLt hRB)
    rw [encodeWinCfg_idxPres, encodeWinCfg_idxVal, Nat.testBit_ofBits, Nat.testBit_ofBits]
    have hrm : u.val % Nat.log 2 G.1 < Nat.log 2 G.1 := Nat.mod_lt _ hb
    have hdm : u.val / Nat.log 2 G.1 * Nat.log 2 G.1 + u.val % Nat.log 2 G.1 = u.val := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    simp only [hrm, ↓reduceDIte, hdm, u.isLt]
    have hu : (⟨u.val, u.isLt⟩ : Fin (2 * (D * Nat.log 2 G.1 + E) + 1)) = u := Fin.ext rfl
    rw [hu]
    cases w.workTape i u with
    | none => rfl
    | some bv => cases bv <;> rfl

-- Main simulation equivalence on large canonical graphs (`N₀ ≤ G.1`).

theorem tcEval_bigGraphSimF (M : MultiTapeNTM k Bool State) (D E R : ℕ)
    (G : TCOrderedGraph) (hT : G.2.length = G.1 * G.1) (h5 : 5 ≤ G.1)
    (hD : D < G.1) (hE : E < G.1)
    (hCtrl : Fintype.card (Option State × Option Bool) < G.1)
    (h2S : 2 * (D * Nat.log 2 G.1 + E) + 1 < G.1)
    (hRB : 2 * (D * Nat.log 2 G.1 + E) + 1 ≤ R * Nat.log 2 G.1)
    (ρ : ℕ → Fin G.1) :
    tcEval G ρ (tcBase G) (bigGraphSimF M D E R) ↔
      ∃ w : WinCfg k State (bitEncode G).length (D * Nat.log 2 G.1 + E),
        Relation.ReflTransGen (WinStep M (bitEncode G) (D * Nat.log 2 G.1 + E))
          (winInit M (bitEncode G).length (D * Nat.log 2 G.1 + E)) w ∧
        winAccepts w := by
  classical
  let _ : Fintype (Action k Bool State) := actionFintype k State
  set A := cfgArity k R
  set S := D * Nat.log 2 G.1 + E
  have h2 : 2 ≤ G.1 := by omega
  have hcube := length_bitEncode_tcOrderedGraph_lt_cube hT h5
  -- Forward step lemma on canonical encodings.
  have hStepFwd : ∀ (ρ' : ℕ → Fin G.1) (w₁ w₂ : WinCfg k State (bitEncode G).length S),
      WinStep M (bitEncode G) S w₁ w₂ →
      tcEval G (tcBodyEnv (encodeWinCfg (R := R) w₁ h2 hCtrl h2S)
          (encodeWinCfg (R := R) w₂ h2 hCtrl h2S) ρ')
        (tcBase G) (cfgStepF M D E R) := by
    intro ρ' w₁ w₂ ⟨q, hq, a, htr, hst₂, ho₂, hi₂, hp₂, ht₂⟩
    simp only [cfgStepF, tcEval_bigOr, List.mem_map, Finset.mem_toList,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨cfgStepForF k State D E R q w₁.out (inputTapeAt (bitEncode G) w₁.inputPos.val)
      (fun i => w₁.workTape i (w₁.workPos i)) a,
      ⟨(q, w₁.out, inputTapeAt (bitEncode G) w₁.inputPos.val,
        fun i => w₁.workTape i (w₁.workPos i), a), htr, rfl⟩, ?_⟩
    set v₁ := encodeWinCfg (R := R) w₁ h2 hCtrl h2S
    set v₂ := encodeWinCfg (R := R) w₂ h2 hCtrl h2S
    have he1 := encodesCfg_encodeWinCfg w₁ hT h5 hCtrl h2S hRB
    have he2 := encodesCfg_encodeWinCfg w₂ hT h5 hCtrl h2S hRB
    have hIn1 : (tcBodyEnv v₁ v₂ ρ' ∘ fun j : Fin 3 => (idxIn k R j).val) =
        fun j => v₁ (idxIn k R j) := funext fun j => tcBodyEnv_left v₁ v₂ ρ' (idxIn k R j)
    have hIn2 : (tcBodyEnv v₁ v₂ ρ' ∘ fun j : Fin 3 => cfgArity k R + (idxIn k R j).val) =
        fun j => v₂ (idxIn k R j) := funext fun j => tcBodyEnv_right v₁ v₂ ρ' (idxIn k R j)
    simp only [cfgStepForF, tcEval_and, tcEval_isConstF, tcEval_inputSymbolF G hT h5,
      tcEval_bigAnd, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
      tcBodyEnv_left, tcBodyEnv_right]
    refine ⟨by rw [he1.1, hq], by rw [he2.1, hst₂, ho₂], by rw [hIn1, he1.2.1], ?_, fun i => ?_⟩
    · rw [tcEval_inputMoveF G hT h5 _ _ _ _ (by rw [hIn1, he1.2.1]; exact w₁.inputPos.isLt)]
      simp only [hIn1, hIn2, v₁, v₂, he1.2.1, he2.2.1, hi₂]
    · have hheadLt : (tcBodyEnv v₁ v₂ ρ' (idxHead k R i).val).val < R * Nat.log 2 G.1 := by
        rw [tcBodyEnv_left, he1.2.2.1]; exact lt_of_lt_of_le (w₁.workPos i).isLt hRB
      have hhead2S : (tcBodyEnv v₁ v₂ ρ' (idxHead k R i).val).val < 2 * S + 1 := by
        rw [tcBodyEnv_left, he1.2.2.1]; exact (w₁.workPos i).isLt
      refine ⟨?_, ?_, ?_⟩
      · rw [tcEval_readCellF G h2 _ _ _ _ _ hheadLt]
        have hhd : (v₁ (idxHead k R i)).val = (w₁.workPos i).val := he1.2.2.1 i
        simp only [tcBodyEnv_left, hhd]
        exact he1.2.2.2 i (w₁.workPos i)
      · rw [tcEval_headMoveF G D E h2 hD hE h2S _ _ _ _ hhead2S,
          tcBodyEnv_left, tcBodyEnv_right, he1.2.2.1, he2.2.2.1]
        exact ⟨(w₂.workPos i).isLt, hp₂ i⟩
      · rw [tcEval_writeCellF_iff G h2 _ _ _ _ _ _ _ hheadLt]
        have hhd : (v₁ (idxHead k R i)).val = (w₁.workPos i).val := he1.2.2.1 i
        simp only [tcBodyEnv_left, tcBodyEnv_right, hhd]
        have hb : 0 < Nat.log 2 G.1 := Nat.log_pos (by omega) h2
        have hq : (w₁.workPos i).val / Nat.log 2 G.1 < R :=
          (Nat.div_lt_iff_lt_mul hb).mpr (lt_of_lt_of_le (w₁.workPos i).isLt hRB)
        cases hw : (a.workTapes i).1 with
        | none =>
          intro q'
          have htap : ∀ u, w₂.workTape i u = w₁.workTape i u := fun u => by
            rw [ht₂ i u, hw]; split_ifs <;> rfl
          refine ⟨Fin.ext ?_, Fin.ext ?_⟩
          · simp only [v₁, v₂, encodeWinCfg_idxPres]
            congr 1; funext r; split_ifs with hu <;> simp [htap]
          · simp only [v₁, v₂, encodeWinCfg_idxVal]
            congr 1; funext r; split_ifs with hu <;> simp [htap]
        | some sym =>
          refine ⟨fun q₁ hne => ⟨Fin.ext ?_, Fin.ext ?_⟩, fun j => ?_, fun j => ?_⟩
          · simp only [v₁, v₂, encodeWinCfg_idxPres]
            congr 1; funext r
            split_ifs with hu
            · have huNe : (⟨q₁.val * Nat.log 2 G.1 + r.val, hu⟩ : Fin (2 * S + 1)) ≠
                  w₁.workPos i := by
                intro heq
                have hval : q₁.val * Nat.log 2 G.1 + r.val = (w₁.workPos i).val :=
                  congrArg Fin.val heq
                have : q₁.val = (w₁.workPos i).val / Nat.log 2 G.1 := by
                  rw [← hval, Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt r.isLt,
                    Nat.add_zero]
                exact hne (Fin.ext this)
              rw [ht₂ i _, ite_eq_right huNe]
            · rfl
          · simp only [v₁, v₂, encodeWinCfg_idxVal]
            congr 1; funext r
            split_ifs with hu
            · have huNe : (⟨q₁.val * Nat.log 2 G.1 + r.val, hu⟩ : Fin (2 * S + 1)) ≠
                  w₁.workPos i := by
                intro heq
                have hval : q₁.val * Nat.log 2 G.1 + r.val = (w₁.workPos i).val :=
                  congrArg Fin.val heq
                have : q₁.val = (w₁.workPos i).val / Nat.log 2 G.1 := by
                  rw [← hval, Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt r.isLt,
                    Nat.add_zero]
                exact hne (Fin.ext this)
              rw [ht₂ i _, ite_eq_right huNe]
            · rfl
          · simp only [v₁, v₂, encodeWinCfg_idxPres, Nat.testBit_ofBits]
            by_cases hjb : j < Nat.log 2 G.1
            · simp only [hjb, ↓reduceDIte]
              by_cases hjr : j = (w₁.workPos i).val % Nat.log 2 G.1
              · subst hjr
                have hdm : (w₁.workPos i).val / Nat.log 2 G.1 * Nat.log 2 G.1 +
                    (w₁.workPos i).val % Nat.log 2 G.1 = (w₁.workPos i).val := by
                  rw [Nat.mul_comm, Nat.div_add_mod]
                have hlt : (w₁.workPos i).val < 2 * (D * Nat.log 2 G.1 + E) + 1 :=
                  (w₁.workPos i).isLt
                simp only [hdm, ↓reduceIte]
                rw [dite_eq_left hlt]
                have hfin : (⟨(w₁.workPos i).val, hlt⟩ : Fin (2 * S + 1)) = w₁.workPos i :=
                  Fin.ext rfl
                rw [hfin, ht₂ i (w₁.workPos i), ite_eq_left rfl, hw]; rfl
              · rw [ite_eq_right hjr]
                split_ifs with hu
                · have huNe : (⟨(w₁.workPos i).val / Nat.log 2 G.1 * Nat.log 2 G.1 + j, hu⟩ :
                      Fin (2 * S + 1)) ≠ w₁.workPos i := by
                    intro heq
                    have hval : (w₁.workPos i).val / Nat.log 2 G.1 * Nat.log 2 G.1 + j =
                        (w₁.workPos i).val := congrArg Fin.val heq
                    have : j = (w₁.workPos i).val % Nat.log 2 G.1 := by
                      rw [← hval, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjb]
                    exact hjr this
                  rw [ht₂ i _, ite_eq_right huNe]
                · rfl
            · simp [hjb, ite_eq_right (show j ≠ (w₁.workPos i).val % Nat.log 2 G.1 by
                have := Nat.mod_lt (w₁.workPos i).val hb; omega)]
          · simp only [v₁, v₂, encodeWinCfg_idxVal, Nat.testBit_ofBits]
            by_cases hjb : j < Nat.log 2 G.1
            · simp only [hjb, ↓reduceDIte]
              by_cases hjr : j = (w₁.workPos i).val % Nat.log 2 G.1
              · subst hjr
                have hdm : (w₁.workPos i).val / Nat.log 2 G.1 * Nat.log 2 G.1 +
                    (w₁.workPos i).val % Nat.log 2 G.1 = (w₁.workPos i).val := by
                  rw [Nat.mul_comm, Nat.div_add_mod]
                have hlt : (w₁.workPos i).val < 2 * (D * Nat.log 2 G.1 + E) + 1 :=
                  (w₁.workPos i).isLt
                simp only [hdm, ↓reduceIte]
                rw [dite_eq_left hlt]
                have hfin : (⟨(w₁.workPos i).val, hlt⟩ : Fin (2 * S + 1)) = w₁.workPos i :=
                  Fin.ext rfl
                rw [hfin, ht₂ i (w₁.workPos i), ite_eq_left rfl, hw]; rfl
              · rw [ite_eq_right hjr]
                split_ifs with hu
                · have huNe : (⟨(w₁.workPos i).val / Nat.log 2 G.1 * Nat.log 2 G.1 + j, hu⟩ :
                      Fin (2 * S + 1)) ≠ w₁.workPos i := by
                    intro heq
                    have hval : (w₁.workPos i).val / Nat.log 2 G.1 * Nat.log 2 G.1 + j =
                        (w₁.workPos i).val := congrArg Fin.val heq
                    have : j = (w₁.workPos i).val % Nat.log 2 G.1 := by
                      rw [← hval, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjb]
                    exact hjr this
                  rw [ht₂ i _, ite_eq_right huNe]
                · rfl
            · simp [hjb, ite_eq_right (show j ≠ (w₁.workPos i).val % Nat.log 2 G.1 by
                have := Nat.mod_lt (w₁.workPos i).val hb; omega)]
  -- Backward step lemma on any `EncodesCfg`-related tuples.
  have hStepBwd : ∀ (ρ' : ℕ → Fin G.1) (v₁ v₂ : Fin (cfgArity k R) → Fin G.1)
      (w₁ : WinCfg k State (bitEncode G).length S),
      EncodesCfg v₁ w₁ h2 hRB →
      tcEval G (tcBodyEnv v₁ v₂ ρ') (tcBase G) (cfgStepF M D E R) →
      ∃ w₂ : WinCfg k State (bitEncode G).length S,
        WinStep M (bitEncode G) S w₁ w₂ ∧ EncodesCfg v₂ w₂ h2 hRB := by
    intro ρ' v₁ v₂ w₁ he1 hstep
    simp only [cfgStepF, tcEval_bigOr, List.mem_map, Finset.mem_toList,
      Finset.mem_filter, Finset.mem_univ, true_and] at hstep
    obtain ⟨_, ⟨⟨q, out, σIn, τ, a⟩, htr, rfl⟩, hfor⟩ := hstep
    have hIn1 : (tcBodyEnv v₁ v₂ ρ' ∘ fun j : Fin 3 => (idxIn k R j).val) =
        fun j => v₁ (idxIn k R j) := funext fun j => tcBodyEnv_left v₁ v₂ ρ' (idxIn k R j)
    have hIn2 : (tcBodyEnv v₁ v₂ ρ' ∘ fun j : Fin 3 => cfgArity k R + (idxIn k R j).val) =
        fun j => v₂ (idxIn k R j) := funext fun j => tcBodyEnv_right v₁ v₂ ρ' (idxIn k R j)
    simp only [cfgStepForF, tcEval_and, tcEval_isConstF, tcEval_inputSymbolF G hT h5,
      tcEval_bigAnd, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
      tcBodyEnv_left, tcBodyEnv_right] at hfor
    obtain ⟨hctrl1, hctrl2, hsym, hmv, hwk⟩ := hfor
    have hctrlEq : (w₁.state, w₁.out) = (some q, out) := by
      apply (ctrlEquiv State).injective
      apply Fin.ext
      rw [← he1.1, hctrl1]
    obtain ⟨hq1, hout1⟩ := Prod.mk.inj hctrlEq
    have hσ : inputTapeAt (bitEncode G) w₁.inputPos.val = σIn := by
      rwa [hIn1, he1.2.1] at hsym
    have hmv' : tupleVal (fun j => v₂ (idxIn k R j)) =
        (moveInputPos w₁.inputPos a.inputTape).val := by
      rw [tcEval_inputMoveF G hT h5 _ _ _ _ (by rw [hIn1, he1.2.1]; exact w₁.inputPos.isLt)] at hmv
      simp only [hIn1, hIn2, he1.2.1] at hmv
      simpa using hmv
    have hwkProps : ∀ i : Fin k,
        w₁.workTape i (w₁.workPos i) = τ i ∧
        (v₂ (idxHead k R i)).val < 2 * S + 1 ∧
        ((v₂ (idxHead k R i)).val : ℤ) = ((w₁.workPos i).val : ℤ) + (a.workTapes i).2.cast ∧
        ∀ u : Fin (2 * S + 1),
          have hb : 0 < Nat.log 2 G.1 := Nat.log_pos (by omega) h2
          have hq : u.val / Nat.log 2 G.1 < R :=
            (Nat.div_lt_iff_lt_mul hb).mpr (lt_of_lt_of_le u.isLt hRB)
          decodeCell
            ((v₂ (idxPres k R i ⟨u.val / Nat.log 2 G.1, hq⟩)).val.testBit (u.val % Nat.log 2 G.1))
            ((v₂ (idxVal k R i ⟨u.val / Nat.log 2 G.1, hq⟩)).val.testBit (u.val % Nat.log 2 G.1)) =
            if u = w₁.workPos i then (a.workTapes i).1.getD (w₁.workTape i u)
            else w₁.workTape i u := by
      intro i
      obtain ⟨hread, hheadmv, hwrite⟩ := hwk i
      have hheadLt : (tcBodyEnv v₁ v₂ ρ' (idxHead k R i).val).val < R * Nat.log 2 G.1 := by
        rw [tcBodyEnv_left, he1.2.2.1]; exact lt_of_lt_of_le (w₁.workPos i).isLt hRB
      have hhead2S : (tcBodyEnv v₁ v₂ ρ' (idxHead k R i).val).val < 2 * S + 1 := by
        rw [tcBodyEnv_left, he1.2.2.1]; exact (w₁.workPos i).isLt
      rw [tcEval_readCellF G h2 _ _ _ _ _ hheadLt] at hread
      simp only [tcBodyEnv_left, he1.2.2.1] at hread
      have hτ : w₁.workTape i (w₁.workPos i) = τ i := by
        rw [← he1.2.2.2 i (w₁.workPos i)]; exact hread
      rw [tcEval_headMoveF G D E h2 hD hE h2S _ _ _ _ hhead2S,
        tcBodyEnv_left, tcBodyEnv_right, he1.2.2.1] at hheadmv
      rw [tcEval_writeCellF_iff G h2 _ _ _ _ _ _ _ hheadLt] at hwrite
      simp only [tcBodyEnv_left, tcBodyEnv_right, he1.2.2.1] at hwrite
      refine ⟨hτ, hheadmv.1, hheadmv.2, fun u => ?_⟩
      dsimp only
      have hb : 0 < Nat.log 2 G.1 := Nat.log_pos (by omega) h2
      have hqu : u.val / Nat.log 2 G.1 < R :=
        (Nat.div_lt_iff_lt_mul hb).mpr (lt_of_lt_of_le u.isLt hRB)
      have hqh : (w₁.workPos i).val / Nat.log 2 G.1 < R :=
        (Nat.div_lt_iff_lt_mul hb).mpr (lt_of_lt_of_le (w₁.workPos i).isLt hRB)
      cases hw : (a.workTapes i).1 with
      | none =>
        rw [hw] at hwrite
        have ⟨hp, hv⟩ := hwrite ⟨u.val / Nat.log 2 G.1, hqu⟩
        rw [← hp, ← hv, he1.2.2.2 i u]
        split_ifs <;> rfl
      | some sym =>
        rw [hw] at hwrite
        obtain ⟨hother, hupdP, hupdV⟩ := hwrite
        by_cases hqeq : (⟨u.val / Nat.log 2 G.1, hqu⟩ : Fin R) =
            ⟨(w₁.workPos i).val / Nat.log 2 G.1, hqh⟩
        · have hqval : u.val / Nat.log 2 G.1 = (w₁.workPos i).val / Nat.log 2 G.1 :=
            congrArg Fin.val hqeq
          by_cases hreq : u.val % Nat.log 2 G.1 = (w₁.workPos i).val % Nat.log 2 G.1
          · have hueq : u = w₁.workPos i := Fin.ext (by
              have h1 := Nat.div_add_mod u.val (Nat.log 2 G.1)
              have h2' := Nat.div_add_mod (w₁.workPos i).val (Nat.log 2 G.1)
              rw [hqval, hreq] at h1; omega)
            rw [ite_eq_left hueq, Option.getD_some, hqeq]
            simp only [hupdP (u.val % Nat.log 2 G.1), hupdV (u.val % Nat.log 2 G.1),
              ite_eq_left hreq]
            cases sym with
            | none => rfl
            | some bv => cases bv <;> rfl
          · have hune : u ≠ w₁.workPos i := fun h => hreq (by rw [h])
            rw [ite_eq_right hune, ← he1.2.2.2 i u, hqeq]
            simp only [hupdP (u.val % Nat.log 2 G.1), hupdV (u.val % Nat.log 2 G.1),
              ite_eq_right hreq]
        · have hune : u ≠ w₁.workPos i := fun h => hqeq (Fin.ext (by simp [h]))
          rw [ite_eq_right hune]
          have ⟨hp, hv⟩ := hother ⟨u.val / Nat.log 2 G.1, hqu⟩ hqeq
          rw [← hp, ← hv, he1.2.2.2 i u]
    let w₂ : WinCfg k State (bitEncode G).length S :=
      { state := a.state
        out := emitOut w₁.out a.output
        inputPos := moveInputPos w₁.inputPos a.inputTape
        workPos := fun i => ⟨(v₂ (idxHead k R i)).val, (hwkProps i).2.1⟩
        workTape := fun i u =>
          if u = w₁.workPos i then (a.workTapes i).1.getD (w₁.workTape i u) else w₁.workTape i u }
    refine ⟨w₂, ⟨q, hq1, a, ?_, rfl, rfl, rfl, fun i => (hwkProps i).2.2.1, fun _ _ => rfl⟩,
      ⟨by rw [hctrl2, show w₂.state = a.state from rfl,
          show w₂.out = emitOut w₁.out a.output from rfl, hout1],
        hmv', fun _ => rfl, fun i u => (hwkProps i).2.2.2 u⟩⟩
    have hτeq : (fun i => w₁.workTape i (w₁.workPos i)) = τ := funext fun i => (hwkProps i).1
    rwa [hσ, hτeq]
  -- Assemble forward and backward directions of `bigGraphSimF`.
  simp only [bigGraphSimF, tcEval_existsN, tcEval_and, tcEval_tcTuples]
  constructor
  · rintro ⟨vInit, vEnd, hinit, hacc, hreach⟩
    have hstart : (fun i : Fin (cfgArity k R) =>
        extendEnv vEnd (extendEnv vInit ρ) (cfgArity k R + i.val)) = vInit :=
      funext fun i => by rw [extendEnv_add_left, extendEnv_lt]
    have hend : (fun i : Fin (cfgArity k R) =>
        extendEnv vEnd (extendEnv vInit ρ) i.val) = vEnd :=
      funext fun i => extendEnv_lt _ _ i
    have hinitEnc : EncodesCfg vInit (winInit M (bitEncode G).length S) h2 hRB := by
      simp only [cfgInitF, tcEval_and, tcEval_isConstF, tcEval_isMinF, tcEval_bigAnd,
        List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
        tcEval_windowBoundF G D E h2 hD hE (by omega), extendEnv_add_left, extendEnv_lt] at hinit
      obtain ⟨hc, hi0, hi1, hi2, hheads, htapes⟩ := hinit
      refine ⟨hc, by rw [tupleVal_three]; simp [winInit, hi0, hi1, hi2],
        fun i => hheads i, fun i u => ?_⟩
      have hb : 0 < Nat.log 2 G.1 := Nat.log_pos (by omega) h2
      have hq : u.val / Nat.log 2 G.1 < R :=
        (Nat.div_lt_iff_lt_mul hb).mpr (lt_of_lt_of_le u.isLt hRB)
      have ⟨hp0, _⟩ := htapes i ⟨u.val / Nat.log 2 G.1, hq⟩
      simp [decodeCell, hp0, winInit]
    rw [hstart, hend] at hreach
    have hwalk : ∀ v : Fin (cfgArity k R) → Fin G.1,
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t (extendEnv vEnd (extendEnv vInit ρ)))
            (tcBase G) (cfgStepF M D E R))
          vInit v →
        ∃ w : WinCfg k State (bitEncode G).length S,
          Relation.ReflTransGen (WinStep M (bitEncode G) S)
            (winInit M (bitEncode G).length S) w ∧ EncodesCfg v w h2 hRB := by
      intro v hr
      induction hr with
      | refl => exact ⟨winInit M (bitEncode G).length S, Relation.ReflTransGen.refl, hinitEnc⟩
      | tail _ hst ih =>
        obtain ⟨w₁, hr₁, he₁⟩ := ih
        obtain ⟨w₂, hws, he₂⟩ := hStepBwd _ _ _ w₁ he₁ hst
        exact ⟨w₂, Relation.ReflTransGen.tail hr₁ hws, he₂⟩
    obtain ⟨w, hwr, hew⟩ := hwalk vEnd hreach
    simp only [cfgAcceptF, tcEval_isConstF, extendEnv_lt] at hacc
    have hpair : (w.state, w.out) = (none, some true) :=
      (ctrlEquiv State).injective (Fin.ext (by rw [← hew.1, hacc]))
    exact ⟨w, hwr, (Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2⟩
  · rintro ⟨w, hreach, hacc⟩
    let vInit := encodeWinCfg (R := R) (winInit M (bitEncode G).length S) h2 hCtrl h2S
    let vEnd := encodeWinCfg (R := R) w h2 hCtrl h2S
    refine ⟨vInit, vEnd, ?_, ?_, ?_⟩
    · simp only [cfgInitF, tcEval_and, tcEval_isConstF, tcEval_isMinF, tcEval_bigAnd,
        List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
        tcEval_windowBoundF G D E h2 hD hE (by omega), extendEnv_add_left, extendEnv_lt]
      have h0 : encodeWinCfg (R := R) (winInit M (bitEncode G).length S) h2 hCtrl h2S
          (idxIn k R 0) = ⟨0, by omega⟩ := by
        rw [encodeWinCfg_idxIn]
        apply Fin.ext
        have h1 : 1 < G.1 ^ 2 := by
          have : 5 * 5 ≤ G.1 * G.1 := Nat.mul_le_mul h5 h5
          rw [Nat.pow_two]; omega
        simp [winInit, ofNatTuple, Nat.div_eq_of_lt h1]
      have h1 : encodeWinCfg (R := R) (winInit M (bitEncode G).length S) h2 hCtrl h2S
          (idxIn k R 1) = ⟨0, by omega⟩ := by
        rw [encodeWinCfg_idxIn]
        apply Fin.ext
        have h1' : 1 < G.1 ^ 2 := by
          have : 5 * 5 ≤ G.1 * G.1 := Nat.mul_le_mul h5 h5
          rw [Nat.pow_two]; omega
        simp [winInit, ofNatTuple, Nat.mod_eq_of_lt h1', Nat.div_eq_of_lt (by omega : 1 < G.1)]
      have h2' : (encodeWinCfg (R := R) (winInit M (bitEncode G).length S) h2 hCtrl h2S
          (idxIn k R 2)).val = 1 := by
        rw [encodeWinCfg_idxIn]
        have h1' : 1 < G.1 ^ 2 := by
          have : 5 * 5 ≤ G.1 * G.1 := Nat.mul_le_mul h5 h5
          rw [Nat.pow_two]; omega
        change (ofNatTuple (by omega : 0 < G.1) 3 1 (Fin.succ (Fin.succ 0))).val = 1
        simp only [ofNatTuple, Fin.cons_succ, Fin.cons_zero, Nat.pow_one, Nat.pow_zero,
          Nat.div_one, Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt (by omega : 1 < G.1)]
      refine ⟨encodeWinCfg_idxCtrl _ h2 hCtrl h2S, by simp [vInit, h0], by simp [vInit, h1],
        h2', fun i => encodeWinCfg_idxHead _ h2 hCtrl h2S i, fun i q => ⟨?_, ?_⟩⟩
      · rw [encodeWinCfg_idxPres]
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_ofBits, Nat.zero_testBit]
        split_ifs <;> rfl
      · rw [encodeWinCfg_idxVal]
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_ofBits, Nat.zero_testBit]
        split_ifs <;> rfl
    · simp only [cfgAcceptF, tcEval_isConstF, extendEnv_lt]
      rw [encodeWinCfg_idxCtrl, hacc.1, hacc.2]
    · have hstart : (fun i : Fin (cfgArity k R) =>
          extendEnv vEnd (extendEnv vInit ρ) (cfgArity k R + i.val)) = vInit :=
        funext fun i => by rw [extendEnv_add_left, extendEnv_lt]
      have hend : (fun i : Fin (cfgArity k R) =>
          extendEnv vEnd (extendEnv vInit ρ) i.val) = vEnd :=
        funext fun i => extendEnv_lt _ _ i
      rw [hstart, hend]
      have hwalkFwd : ∀ w' : WinCfg k State (bitEncode G).length S,
          Relation.ReflTransGen (WinStep M (bitEncode G) S)
            (winInit M (bitEncode G).length S) w' →
          Relation.ReflTransGen
            (fun s t => tcEval G (tcBodyEnv s t (extendEnv vEnd (extendEnv vInit ρ)))
              (tcBase G) (cfgStepF M D E R))
            vInit (encodeWinCfg (R := R) w' h2 hCtrl h2S) := by
        intro w' hr
        induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hws ih => exact Relation.ReflTransGen.tail ih (hStepFwd _ _ _ hws)
      exact hwalkFwd w hreach

end SimFormulas

-- Main direction: every NL class of canonical ordered graphs is FO + TC-definable.

theorem tcDefinable_of_mem_NL {K : Set TCOrderedGraph} (h : tcEncodings K ∈ NL) :
    tcDefinable K := by
  classical
  obtain ⟨c, c₁, c₂, k, State, hFin, M, hSpace, hAcc⟩ := h
  let _ : Fintype State := Fintype.ofFinite State
  let D : ℕ := 3 * c₁ * c + 1
  let E : ℕ := 4 * c₁ * c + c₂
  let R : ℕ := 2 * D + 2 * E + 1
  let N₀ : ℕ := max (Fintype.card (Option State × Option Bool) + 1) (2 ^ max 5 (R + 1))
  obtain ⟨smallF, -, hSmall⟩ := exists_fo_of_lt_bound N₀ K
  let bigF : TCFO := bigGraphSimF M D E R
  let φ : TCFO := .or (.and (hasSizeGeF N₀) bigF) (.and (.not (hasSizeGeF N₀)) smallF)
  refine ⟨φ, decide ((0, []) ∈ K), fun G hT => ?_⟩
  by_cases hpos : 0 < G.1
  · rw [dite_eq_left hpos]
    simp only [tcSat, φ, tcEval_or, tcEval_and, tcEval_not, tcEval_hasSizeGeF]
    by_cases hbig : N₀ ≤ G.1
    · simp only [hbig, true_and, not_true_eq_false, false_and, or_false]
      have hpow : 2 ^ max 5 (R + 1) ≤ G.1 := le_trans (le_max_right _ _) hbig
      have h5 : 5 ≤ G.1 := le_trans (by decide : 5 ≤ 2 ^ 5)
        (le_trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _)) hpow)
      have hCtrl : Fintype.card (Option State × Option Bool) < G.1 :=
        lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_left _ _) hbig)
      have hRlog : R * Nat.log 2 G.1 < G.1 := mul_log2_lt_self hpow
      have hb : 1 ≤ Nat.log 2 G.1 := Nat.log_pos (by omega) (by omega)
      have hRB : 2 * (D * Nat.log 2 G.1 + E) + 1 ≤ R * Nat.log 2 G.1 := by
        have h1 : 2 * E + 1 ≤ (2 * E + 1) * Nat.log 2 G.1 := Nat.le_mul_of_pos_right _ hb
        have hRdef : R * Nat.log 2 G.1 =
            2 * (D * Nat.log 2 G.1) + (2 * E + 1) * Nat.log 2 G.1 := by
          simp only [R]; ring
        omega
      have h2S : 2 * (D * Nat.log 2 G.1 + E) + 1 < G.1 := lt_of_le_of_lt hRB hRlog
      have hD : D < G.1 := by
        have : D ≤ D * Nat.log 2 G.1 := Nat.le_mul_of_pos_right _ hb
        omega
      have hE : E < G.1 := by omega
      have hSpaceG : ∀ p : M.ComputationPath (bitEncode G), p.space ≤ D * Nat.log 2 G.1 + E := by
        intro p
        have hp := hSpace (bitEncode G) p
        have hlog := log2_bitEncode_le hT h5
        have h1 : c * Nat.log 2 ((bitEncode G).length + 1) + c ≤
            c * (3 * Nat.log 2 G.1 + 2) + c :=
          Nat.add_le_add_right (Nat.mul_le_mul_left c hlog) c
        have h2' : c₁ * (c * Nat.log 2 ((bitEncode G).length + 1) + c) + c₂ ≤
            c₁ * (c * (3 * Nat.log 2 G.1 + 2) + c) + c₂ :=
          Nat.add_le_add_right (Nat.mul_le_mul_left c₁ h1) c₂
        have h3 : c₁ * (c * (3 * Nat.log 2 G.1 + 2) + c) + c₂ ≤ D * Nat.log 2 G.1 + E := by
          have hlhs : c₁ * (c * (3 * Nat.log 2 G.1 + 2) + c) + c₂ =
              (3 * c₁ * c) * Nat.log 2 G.1 + (3 * c₁ * c + c₂) := by ring
          have hrhs : D * Nat.log 2 G.1 + E =
              (3 * c₁ * c) * Nat.log 2 G.1 + Nat.log 2 G.1 + (4 * c₁ * c + c₂) := by
            simp only [D, E]; ring
          have hle : 3 * c₁ * c ≤ 4 * c₁ * c := by
            have : 3 * (c₁ * c) ≤ 4 * (c₁ * c) := Nat.mul_le_mul_right _ (by omega)
            linarith
          omega
        exact le_trans hp (le_trans h2' h3)
      rw [tcEval_bigGraphSimF M D E R G hT h5 hD hE hCtrl h2S hRB,
        ← accepts_iff_winReach M (bitEncode G) (D * Nat.log 2 G.1 + E) hSpaceG]
      have hmem := hAcc (bitEncode G)
      change tcEncodings K (bitEncode G) = true ↔ _ at hmem
      rw [tcEncodings_bitEncode_iff hT] at hmem
      exact hmem
    · simp only [hbig, false_and, not_false_eq_true, true_and, false_or]
      exact (hSmall G hT hpos (Nat.lt_of_not_le hbig)).symm
  · rw [dite_eq_right hpos]
    have h0 : G.1 = 0 := by omega
    have hnil : G.2 = [] := List.eq_nil_of_length_eq_zero (by rw [hT, h0])
    have hG : G = (0, []) := Prod.ext h0 hnil
    rw [hG, decide_eq_true_eq]

end Cslib.Complexity.FOTC.Internal
