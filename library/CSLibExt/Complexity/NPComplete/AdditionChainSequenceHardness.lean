/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.AdditionChainSequenceDefs

import CSLibExt.Complexity.NPComplete.AdditionChainSequence.Internal.Reduction
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.FramedCNF.Block
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to ADDITION CHAIN FOR A SEQUENCE

This module proves `satDec_polyManyOneRed_additionChainSequence`, reducing SAT
(`Cslib.CookLevin.satDec`) to ADDITION CHAIN FOR A SEQUENCE (`additionChainSequenceDec`)
in polynomial time.

The underlying NP-hardness result is due to P. Downey, B. Leong and R. Sethi, Computing sequences
with addition chains, SIAM Journal on Computing 10 (1981), 638-646, doi:10.1137/0210047
(not read; unverified). The reduction here is derived here and is not taken from that article: it
composes the repository's SAT-to-3-COLOR reduction (`Cslib.Complexity.Karp.reduceCol`) with a
polynomial-time reduction from 3-COLOR to EXACT COVER BY 3-SETS (X3C) and an encoding of X3C into
ADDITION CHAIN FOR A SEQUENCE using powers of `B = 2 ^ (q + 2)` spaced at even exponents `2 * i`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.AdditionChainSequence

open Cslib.Complexity.Karp
open Cslib.Complexity.Karp.Emit3 (delimit_eq encodeNat_bit0 encodeNat_bit1 encodeNat_two_pow)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.Complexity.NPComplete.AdditionChainSequence.Internal

/-! ### Polynomial-time computability and assembly -/

section PolyTime

open MetaMathlibExt ComplexityTheory BitstringEncoding Turing Function TM2Program
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! #### Block expansion TM2 component -/

private def splitFirstFrame : List Bool → Option (List Bool × List Bool)
  | false :: r => some ([], r)
  | true :: b :: r => (splitFirstFrame r).map fun p => (b :: p.1, p.2)
  | _ => none

private theorem splitFirstFrame_delimit (p r : List Bool) :
    splitFirstFrame (delimit p ++ r) = some (p, r) := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [delimit, splitFirstFrame, ih]

private def expandBlock (x : List Bool) : List Bool :=
  match splitFirstFrame x with
  | some (p, r) => r.flatMap fun b => if b then p else [false]
  | none => []

private theorem expandBlock_delimit (p r : List Bool) :
    expandBlock (delimit p ++ r) = r.flatMap fun b => if b then p else [false] := by
  simp [expandBlock, splitFirstFrame_delimit]

private def expandProg : Fin 6 → TM2.Stmt (fun _ : Fin 5 => Bool) (Fin 6) Bool
  | 0 => Cslib.Complexity.FramedCNF.Block.read 0 1 some id 0 1 5
  | 1 =>
    .peek 0 (fun _ o => o.isNone) <| .branch id
      (.goto fun _ => 4)
      (.pop 0 (fun _ o => o.getD false) <| .branch id
        (.goto fun _ => 2)
        (.push 3 (fun _ => false) <| .goto fun _ => 1))
  | 2 => moveB 1 2 some id 2 3
  | 3 => splitB 2 1 3 some id id 3 1
  | 4 => moveB 3 4 some id 4 5
  | _ => .halt

private theorem expandProg_readP_none :
    ∀ (x : List Bool) (v : Bool) (S : Fin 5 → List Bool),
      splitFirstFrame x = none → S 0 = x → S 4 = [] →
      ∃ n v' S', n ≤ x.length + 1 ∧
        Run expandProg n ⟨some 0, v, S⟩ ⟨some 5, v', S'⟩ ∧ S' 4 = [] := by
  intro x
  induction hlen : x.length using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    intro v S hnone hS0 hS4
    match x with
    | [] =>
      refine ⟨1, false, S, by omega, Run.single ?_, hS4⟩
      simp [expandProg, Cslib.Complexity.FramedCNF.Block.read, TM2.stepAux, isBit, hS0]
    | false :: r => simp [splitFirstFrame] at hnone
    | [true] =>
      refine ⟨1, false, update S 0 [], by omega, Run.single ?_, by rw [update_of_ne (by decide),
        hS4]⟩
      simp [expandProg, Cslib.Complexity.FramedCNF.Block.read, TM2.stepAux, isBit, bitOf, hS0,
        update_self]
    | true :: b :: r =>
      have hnone' : splitFirstFrame r = none := by
        simp only [splitFirstFrame, Option.map_eq_none_iff] at hnone; exact hnone
      have hstep : Run expandProg 1 ⟨some 0, v, S⟩
          ⟨some 0, b, update (update S 0 r) 1 (b :: S 1)⟩ := by
        apply Run.single
        simp [expandProg, Cslib.Complexity.FramedCNF.Block.read, TM2.stepAux, isBit, bitOf, hS0]
      have hlen' : r.length + 2 = m := by simpa using hlen
      obtain ⟨n, v', S', hn, hrun, h4⟩ :=
        ih r.length (by omega) r rfl b (update (update S 0 r) 1 (b :: S 1)) hnone'
          (by rw [update_of_ne (by decide), update_self])
          (by rw [update_of_ne (by decide), update_of_ne (by decide), hS4])
      exact ⟨n + 1, v', S', by omega, (hstep.trans hrun).of_eq (by omega), h4⟩

private theorem expandProg_loop_run (p r : List Bool) :
    ∀ (outRev : List Bool) (v : Bool) (S : Fin 5 → List Bool),
      S 0 = r → S 1 = p.reverse → S 2 = [] → S 3 = outRev → S 4 = [] →
      ∃ n v' S', n ≤ r.length * (2 * p.length + 3) + 1 ∧
        Run expandProg n ⟨some 1, v, S⟩ ⟨some 4, v', S'⟩ ∧
        S' 3 = (r.flatMap fun b => if b then p else [false]).reverse ++ outRev ∧ S' 4 = [] := by
  induction r with
  | nil =>
    intro outRev v S h0 h1 h2 h3 h4
    refine ⟨1, true, S, by omega, Run.single ?_, by simpa using h3, h4⟩
    simp [expandProg, TM2.stepAux, h0]
  | cons b r ih =>
    intro outRev v S h0 h1 h2 h3 h4
    cases b with
    | false =>
      have hstep : Run expandProg 1 ⟨some 1, v, S⟩
          ⟨some 1, false, update (update S 0 r) 3 (false :: outRev)⟩ := by
        apply Run.single
        simp [expandProg, TM2.stepAux, h0, h3]
      obtain ⟨n, v', S', hn, hrun, h3', h4'⟩ :=
        ih (false :: outRev) false (update (update S 0 r) 3 (false :: outRev))
          (by rw [update_of_ne (by decide), update_self])
          (by rw [update_of_ne (by decide), update_of_ne (by decide), h1])
          (by rw [update_of_ne (by decide), update_of_ne (by decide), h2])
          (by rw [update_self])
          (by rw [update_of_ne (by decide), update_of_ne (by decide), h4])
      refine ⟨n + 1, v', S', by simp only [List.length_cons]; nlinarith,
        (hstep.trans hrun).of_eq (by omega), ?_, h4'⟩
      simpa [List.flatMap_cons, List.reverse_append, List.append_assoc] using h3'
    | true =>
      have hstep : Run expandProg 1 ⟨some 1, v, S⟩
          ⟨some 2, true, update S 0 r⟩ := by
        apply Run.single
        simp [expandProg, TM2.stepAux, h0]
      obtain ⟨S₁, hcp, h1', h2', h3', hk⟩ := copyB_run (M := expandProg)
        (a := (1 : Fin 5)) (b := 3) (t := 2) (da := some) (dt := some)
        (ga := id) (gb := id) (gt := id) (first := (2 : Fin 6)) (second := 3) (next := 1)
        rfl rfl (by decide) (by decide) (by decide) (fun _ => rfl) (fun _ => rfl)
        p.reverse [] true (update S 0 r) (by simp [Function.update, h1]) rfl
        (by simp [Function.update, h2, EndsBitBlock])
      have h0' : S₁ 0 = r := by
        rw [hk 0 (by decide) (by decide) (by decide)]; simp [Function.update]
      have h4' : S₁ 4 = [] := by
        rw [hk 4 (by decide) (by decide) (by decide)]; simp [Function.update, h4]
      obtain ⟨n, v', S₂, hn, hrun, h3'', h4''⟩ := ih (p.reverse ++ outRev) false S₁
        h0' (by simpa [Function.update, h1] using h1') (by simpa [Function.update, h2] using h2')
        (by simpa [Function.update, h3] using h3') h4'
      have hcp' : Run expandProg (2 * p.length + 2) ⟨some 2, true, update S 0 r⟩
          ⟨some 1, false, S₁⟩ := hcp.of_eq (by simp)
      refine ⟨1 + (2 * p.length + 2) + n, v', S₂, ?_, ?_, ?_, h4''⟩
      · simp only [List.length_cons]; nlinarith
      · exact ((hstep.trans hcp').trans hrun).of_eq (by omega)
      · simpa [List.flatMap_cons, List.reverse_append, List.append_assoc] using h3''

private theorem isPolyTime_expandBlock : IsPolyTime expandBlock := by
  let comp : Host.Comp := {
    K := Fin 5, Γ := fun _ => Bool, L := Fin 6, prog := expandProg,
    ks := [0, 1, 2, 3, 4], ks_nodup := by decide, mem_ks := by decide }
  apply Host.isPolyTime_reduction (c := comp) (cX := 0) (cO := 4)
    (gX := id) (start := 0) (done := 5) (Equiv.refl Bool) _
    (Polynomial.C 4 * (Polynomial.X + 1) ^ 2 + Polynomial.C 4) rfl
  intro x
  let S0 : Fin 5 → List Bool := update (fun _ => []) 0 (x.map id)
  have hS0_0 : S0 0 = x := by simp [S0]
  have hS0_rest : ∀ k : Fin 5, k ≠ 0 → S0 k = [] := fun k hk => by simp [S0, hk]
  cases hsp : splitFirstFrame x with
  | none =>
    obtain ⟨n, v', S', hn, hrun, h4⟩ :=
      expandProg_readP_none x false S0 hsp hS0_0 (hS0_rest 4 (by decide))
    refine ⟨v', S', hrun.le ?_, by simpa [expandBlock, hsp, comp] using h4⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    nlinarith
  | some pr =>
    obtain ⟨p, r⟩ := pr
    have hx_eq : x = delimit p ++ r := by
      clear hS0_0 hS0_rest S0
      induction p generalizing x with
      | nil =>
        cases x with
        | nil => simp [splitFirstFrame] at hsp
        | cons b xs =>
          cases b
          · simp [splitFirstFrame] at hsp; simp [delimit, hsp]
          · cases xs <;> simp [splitFirstFrame] at hsp
      | cons b p ih =>
        cases x with
        | nil => simp [splitFirstFrame] at hsp
        | cons c xs =>
          cases c
          · simp [splitFirstFrame] at hsp
          · cases xs with
            | nil => simp [splitFirstFrame] at hsp
            | cons d ys =>
              simp only [splitFirstFrame, Option.map_eq_some_iff, Prod.mk.injEq] at hsp
              obtain ⟨⟨p', r'⟩, hsp', ⟨rfl, rfl⟩, rfl⟩ := hsp
              simp [delimit, ih ys hsp']
    have hpr_len : 2 * p.length + 1 + r.length = x.length := by
      rw [hx_eq, List.length_append, length_delimit]
    obtain ⟨S₁, hread, h1_0, h1_1, hk1⟩ := Cslib.Complexity.FramedCNF.Block.run_delimit
      (M := expandProg) (a := (0 : Fin 5)) (b := 1) (d := some) (g := id)
      (self := (0 : Fin 6)) (good := 1) (bad := 5) rfl (by decide) id (fun _ => rfl)
      p r false S0 (by simpa [hx_eq] using hS0_0)
    have h1_2 : S₁ 2 = [] := by rw [hk1 2 (by decide) (by decide)]; exact hS0_rest 2 (by decide)
    have h1_3 : S₁ 3 = [] := by rw [hk1 3 (by decide) (by decide)]; exact hS0_rest 3 (by decide)
    have h1_4 : S₁ 4 = [] := by rw [hk1 4 (by decide) (by decide)]; exact hS0_rest 4 (by decide)
    obtain ⟨nL, vL, S₂, hnL, hloop, h2_3, h2_4⟩ := expandProg_loop_run p r [] false S₁
      h1_0 (by simpa [hS0_rest 1 (by decide)] using h1_1) h1_2 h1_3 h1_4
    let res := r.flatMap fun b => if b then p else [false]
    have hres_len : res.length ≤ r.length * (p.length + 1) := by
      have hlen_fm : ∀ l : List Bool,
          (l.flatMap fun b => if b then p else [false]).length ≤ l.length * (p.length + 1) := by
        intro l; induction l with
        | nil => simp
        | cons b l' ih =>
          cases b <;> simp only [List.flatMap_cons, List.length_append, List.length_cons,
            List.length_nil, Bool.false_eq_true, ite_true, ite_false, Nat.succ_mul] <;> omega
      exact hlen_fm r
    obtain ⟨vF, S₃, hrev, _, h3_4, _⟩ := moveB_run (M := expandProg)
      (self := (4 : Fin 6)) (next := 5) (a := (3 : Fin 5)) (b := 4) (d := some) (g := id)
      rfl (by decide) res.reverse res.reverse [] vL S₂
      (by simpa [res] using h2_3) (by simp [IsBitBlock]) rfl
    refine ⟨vF, S₃, ((hread.trans hloop).trans hrev).le ?_, ?_⟩
    · simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      nlinarith
    · simpa [expandBlock, hsp, res, h2_4, comp] using h3_4

/-! #### Unary, frame-bank, and binary-encoding polynomial-time combinators -/

private theorem polyId : IsPolyTime (id : List Bool → List Bool) := by
  have h : scan (fun (_ : Unit) (b : Bool) => ((), [b])) (fun _ => []) () = id := by
    funext x; induction x with
    | nil => rfl
    | cons b x ih => simp [scan, ih]
  exact h ▸ polyScan _ _ ()

private theorem polyFlipFalse : IsPolyTime (List.map fun _ : Bool => false) := by
  have h : scan (fun (_ : Unit) (_ : Bool) => ((), [false])) (fun _ => []) () =
      List.map fun _ : Bool => false := by
    funext x; induction x with
    | nil => rfl
    | cons _ _ ih => simp [scan, ih]
  exact h ▸ polyScan _ _ ()

private theorem polyIterLe {f : List Bool → List Bool} (hf : IsPolyTime f)
    (hlen : ∀ s, (f s).length ≤ s.length) :
    IsPolyTime (fun s => f^[3 * s.length + 1] s) := by
  have h := IsPolyTime.iterate hf 0 (fun b => by
    rw [length_bitEncode_bits, length_bitEncode_bits]; have := hlen b; omega)
  simpa only [length_bitEncode_bits] using h

private theorem iterate_of_ge {α : Type} {f : α → α} {x : α} {m k : ℕ}
    (hfix : f (f^[m] x) = f^[m] x) (hmk : m ≤ k) : f^[k] x = f^[m] x := by
  rw [show k = (k - m) + m by omega, Function.iterate_add_apply, Function.iterate_fixed hfix]

private def unaryEqStep (s : List Bool) : List Bool :=
  let a := firstFrame s
  let b := afterFrame s
  if a.isEmpty || b.isEmpty then s else delimit a.tail ++ b.tail

private theorem isPolyTime_unaryEqStep : IsPolyTime unaryEqStep := by
  have htest : IsPolyTime (fun s => (firstFrame s).isEmpty || (afterFrame s).isEmpty) :=
    IsPolyTime.combine (· || ·) (polyFirstFrame.comp polyIsEmpty) (polyAfterFrame.comp polyIsEmpty)
  exact polyIte htest polyId
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))

private theorem firstFrame_delimit_nil (p : List Bool) : firstFrame (delimit p) = p := by
  simpa using firstFrame_delimit p []

private theorem afterFrame_delimit_nil (p : List Bool) : afterFrame (delimit p) = [] := by
  simpa using afterFrame_delimit p []

private theorem unaryEqStep_len (s : List Bool) : (unaryEqStep s).length ≤ s.length := by
  unfold unaryEqStep; dsimp only
  split_ifs with h
  · exact le_rfl
  · simp only [Bool.or_eq_true, List.isEmpty_iff] at h
    push Not at h
    have hf := length_frames s
    have h1 : (firstFrame s).tail.length + 1 = (firstFrame s).length := by
      cases hfa : firstFrame s with
      | nil => exact absurd hfa h.1
      | cons _ _ => simp
    have h2 : (afterFrame s).tail.length + 1 = (afterFrame s).length := by
      cases hfb : afterFrame s with
      | nil => exact absurd hfb h.2
      | cons _ _ => simp
    rw [List.length_append, length_delimit]; omega

private def unaryStrip (s : List Bool) : List Bool := unaryEqStep^[3 * s.length + 1] s

private theorem isPolyTime_unaryStrip : IsPolyTime unaryStrip :=
  polyIterLe isPolyTime_unaryEqStep unaryEqStep_len

private theorem unaryStrip_delimit (a b : ℕ) :
    unaryStrip (delimit (List.replicate a true) ++ List.replicate b true) =
      delimit (List.replicate (a - b) true) ++ List.replicate (b - a) true := by
  have hfixL : ∀ y, unaryEqStep (delimit [] ++ y) = delimit [] ++ y := fun y => by
    simp [unaryEqStep]
  have hfixR : ∀ x, unaryEqStep (delimit x ++ []) = delimit x ++ [] := fun x => by
    simp [unaryEqStep, afterFrame_delimit_nil]
  have hrun : ∀ k a b,
      unaryEqStep^[k] (delimit (List.replicate a true) ++ List.replicate b true) =
        delimit (List.replicate (a - min k (min a b)) true) ++
        List.replicate (b - min k (min a b)) true := by
    intro k
    induction k with
    | zero => intro a b; simp
    | succ k ih =>
      intro a b
      rw [Function.iterate_succ_apply]
      cases a with
      | zero =>
        simp only [List.replicate_zero, hfixL, Nat.zero_min, Nat.min_zero, Nat.sub_zero]
        exact Function.iterate_fixed (hfixL _) k
      | succ a' =>
        cases b with
        | zero =>
          simp only [List.replicate_zero, hfixR, Nat.min_zero, Nat.sub_zero]
          exact Function.iterate_fixed (hfixR _) k
        | succ b' =>
          have h1 : unaryEqStep (delimit (List.replicate (a' + 1) true) ++
              List.replicate (b' + 1) true) =
              delimit (List.replicate a' true) ++ List.replicate b' true := by
            simp [unaryEqStep, List.replicate_succ]
          rw [h1, ih]
          have hA : a' - min k (min a' b') = a' + 1 - min (k + 1) (min (a' + 1) (b' + 1)) := by
            omega
          have hB : b' - min k (min a' b') = b' + 1 - min (k + 1) (min (a' + 1) (b' + 1)) := by
            omega
          rw [hA, hB]
  rw [unaryStrip, hrun]
  have hle : min a b ≤ 3 * (delimit (List.replicate a true) ++ List.replicate b true).length + 1 :=
    by
    rw [List.length_append, length_delimit, List.length_replicate, List.length_replicate]; omega
  rw [min_eq_right hle]
  have hA : a - min a b = a - b := by omega
  have hB : b - min a b = b - a := by omega
  rw [hA, hB]

private def unarySub (s : List Bool) : List Bool := firstFrame (unaryStrip s)
private def unaryEq (s : List Bool) : Bool :=
  (firstFrame (unaryStrip s)).isEmpty && (afterFrame (unaryStrip s)).isEmpty
private def unaryLt (s : List Bool) : Bool :=
  (firstFrame (unaryStrip s)).isEmpty && !(afterFrame (unaryStrip s)).isEmpty

private theorem isPolyTime_unarySub : IsPolyTime unarySub :=
  isPolyTime_unaryStrip.comp polyFirstFrame
private theorem isPolyTime_unaryEq : IsPolyTime unaryEq :=
  IsPolyTime.combine (· && ·) (isPolyTime_unaryStrip.comp (polyFirstFrame.comp polyIsEmpty))
    (isPolyTime_unaryStrip.comp (polyAfterFrame.comp polyIsEmpty))
private theorem isPolyTime_unaryLt : IsPolyTime unaryLt :=
  IsPolyTime.combine (· && ·) (isPolyTime_unaryStrip.comp (polyFirstFrame.comp polyIsEmpty))
    (polyNotB (isPolyTime_unaryStrip.comp (polyAfterFrame.comp polyIsEmpty)))

private theorem unarySub_delimit (a b : ℕ) :
    unarySub (delimit (List.replicate a true) ++ List.replicate b true) =
      List.replicate (a - b) true := by
  simp [unarySub, unaryStrip_delimit]

private theorem unaryEq_delimit (a b : ℕ) :
    unaryEq (delimit (List.replicate a true) ++ List.replicate b true) = decide (a = b) := by
  simp only [unaryEq, unaryStrip_delimit, firstFrame_delimit, afterFrame_delimit]
  by_cases h : a = b
  · subst h; simp
  · by_cases hlt : a < b
    · have : b - a ≠ 0 := by omega
      cases hb : b - a with
      | zero => omega
      | succ k => simp [h, List.replicate_succ]
    · have : a - b ≠ 0 := by omega
      cases ha : a - b with
      | zero => omega
      | succ k => simp [h, List.replicate_succ]

private theorem unaryLt_delimit (a b : ℕ) :
    unaryLt (delimit (List.replicate a true) ++ List.replicate b true) = decide (a < b) := by
  simp only [unaryLt, unaryStrip_delimit, firstFrame_delimit, afterFrame_delimit]
  by_cases hlt : a < b
  · have h1 : a - b = 0 := by omega
    cases hb : b - a with
    | zero => omega
    | succ k => simp [hlt, h1, List.replicate_succ]
  · by_cases heq : a = b
    · subst heq; simp
    · cases ha : a - b with
      | zero => omega
      | succ k => simp [hlt, List.replicate_succ]

/-! #### Binary natural number encodings -/

private theorem encodeNat_two_pow_add {a b : ℕ} (hab : a < b) :
    Computability.encodeNat (2 ^ a + 2 ^ b) =
      List.replicate a false ++ [true] ++ List.replicate (b - a - 1) false ++ [true] := by
  induction a generalizing b with
  | zero =>
    obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
    rw [pow_zero, pow_succ', add_comm, encodeNat_bit1, encodeNat_two_pow]
    simp
  | succ a ih =>
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have h1 : 2 ^ (a + 1) + 2 ^ (b' + 1) = 2 * (2 ^ a + 2 ^ b') := by
      rw [pow_succ', pow_succ']; ring
    rw [h1, encodeNat_bit0 _ (Nat.add_pos_left (Nat.two_pow_pos a) _), ih (by omega),
      List.replicate_succ]
    simp [Nat.add_sub_add_right]

private theorem encodeNat_two_pow_add3 {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    Computability.encodeNat (2 ^ a + 2 ^ b + 2 ^ c) =
      List.replicate a false ++ [true] ++ List.replicate (b - a - 1) false ++ [true] ++
      List.replicate (c - b - 1) false ++ [true] := by
  induction a generalizing b c with
  | zero =>
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have h1 : 2 ^ 0 + 2 ^ (b' + 1) + 2 ^ (c' + 1) = 2 * (2 ^ b' + 2 ^ c') + 1 := by
      rw [pow_zero, pow_succ', pow_succ']; ring
    rw [h1, encodeNat_bit1, encodeNat_two_pow_add (by omega)]
    simp [Nat.add_sub_add_right]
  | succ a ih =>
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have h1 : 2 ^ (a + 1) + 2 ^ (b' + 1) + 2 ^ (c' + 1) = 2 * (2 ^ a + 2 ^ b' + 2 ^ c') := by
      rw [pow_succ', pow_succ', pow_succ']; ring
    rw [h1, encodeNat_bit0 _ (Nat.add_pos_left (Nat.add_pos_left (Nat.two_pow_pos a) _) _),
      ih (by omega) (by omega), List.replicate_succ]
    simp [Nat.add_sub_add_right]

private theorem encodeNat_x3cOnes_aux {s : ℕ} (hs : 1 ≤ s) :
    ∀ {m : ℕ}, 1 ≤ m →
      Computability.encodeNat (∑ i ∈ Finset.range m, 2 ^ (s * i)) =
        ((List.replicate (m - 1) true).flatMap fun _ => true :: List.replicate (s - 1) false) ++
        [true] := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp; rfl
    | succ m' =>
      have hsum : ∑ i ∈ Finset.range (m' + 2), 2 ^ (s * i) =
          1 + 2 ^ s * ∑ i ∈ Finset.range (m' + 1), 2 ^ (s * i) := by
        rw [Finset.sum_range_succ', mul_zero, pow_zero, add_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← pow_add, show s + s * i = s * (i + 1) by ring]
      have hpow_mul : ∀ (e x : ℕ), 0 < x →
          Computability.encodeNat (2 ^ e * x) =
            List.replicate e false ++ Computability.encodeNat x := by
        intro e x hx
        induction e with
        | zero => simp
        | succ e ihe =>
          rw [pow_succ', mul_assoc, encodeNat_bit0 _ (Nat.mul_pos (Nat.two_pow_pos e) hx), ihe,
            List.replicate_succ, List.cons_append]
      have hSpos : 0 < ∑ i ∈ Finset.range (m' + 1), 2 ^ (s * i) :=
        Finset.sum_pos (fun i _ => Nat.two_pow_pos _) (Finset.nonempty_range_iff.2 (by omega))
      have hstep : 1 + 2 ^ s * ∑ i ∈ Finset.range (m' + 1), 2 ^ (s * i) =
          2 * (2 ^ (s - 1) * ∑ i ∈ Finset.range (m' + 1), 2 ^ (s * i)) + 1 := by
        have : 2 * 2 ^ (s - 1) = 2 ^ s := by rw [← pow_succ', Nat.sub_add_cancel hs]
        rw [← mul_assoc, this]; omega
      rw [hsum, hstep, encodeNat_bit1, hpow_mul (s - 1) _ hSpos, ih (by omega)]
      simp [List.replicate_succ, List.flatMap_cons, List.append_assoc]

/-! #### Unary-to-binary, powers list, ones target, and triple-stream encoders -/

private theorem polyLengthBin :
    IsPolyTime (fun x : List Bool => Computability.encodeNat x.length) := by
  let c := PolynomialEncoding.UnaryNat.component false
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, _⟩ := PolynomialEncoding.UnaryNat.run_raw x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨w, U, by simpa [c, S, PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

/-- Build `k` credit frames each of payload `List.replicate m true` (total `k * (2*m + 1)`). -/
private def frameBank (mU kU : List Bool) : List Bool :=
  expandBlock (delimit (delimit mU) ++ kU)

private theorem isPolyTime_frameBank {f g : List Bool → List Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => frameBank (f x) (g x)) :=
  (polyPack (hf.comp polyDelimit) hg).comp isPolyTime_expandBlock

private theorem frameBank_replicate (m k : ℕ) :
    frameBank (List.replicate m true) (List.replicate k true) =
      (List.replicate k true).flatMap fun _ => delimit (List.replicate m true) := by
  rw [frameBank, expandBlock_delimit]
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

private theorem afterFrame_frameBank (m k : ℕ) :
    afterFrame (frameBank (List.replicate m true) (List.replicate (k + 1) true)) =
      frameBank (List.replicate m true) (List.replicate k true) := by
  rw [frameBank_replicate, frameBank_replicate,
    show List.replicate (k + 1) true = true :: List.replicate k true from List.replicate_succ,
    List.flatMap_cons, afterFrame_delimit]

/-- Compute `bitEncode (x3cPowList q)` from `uP0 = List.replicate (x3cP0 q) true`. -/
private def powListStep' (s : List Bool) : List Bool :=
  let bank := firstFrame s
  let rest := afterFrame s
  let cur := firstFrame rest
  let acc := afterFrame rest
  if bank.isEmpty then s
  else if unaryLt (delimit (firstFrame bank) ++ (cur ++ [true, true])) then s
  else delimit (afterFrame bank) ++ (delimit (false :: cur) ++ (acc ++ delimit (cur ++ [true])))

private theorem isPolyTime_powListStep' : IsPolyTime powListStep' := by
  have hbank : IsPolyTime firstFrame := polyFirstFrame
  have hrest : IsPolyTime afterFrame := polyAfterFrame
  have hcur : IsPolyTime (fun s => firstFrame (afterFrame s)) := hrest.comp polyFirstFrame
  have hacc : IsPolyTime (fun s => afterFrame (afterFrame s)) := hrest.comp polyAfterFrame
  have hlt : IsPolyTime (fun s => unaryLt (delimit (firstFrame (firstFrame s)) ++
      (firstFrame (afterFrame s) ++ [true, true]))) :=
    (polyPack (hbank.comp polyFirstFrame) (polyAppend hcur (polyConst [true, true]))).comp
      isPolyTime_unaryLt
  have hbody : IsPolyTime (fun s =>
      delimit (afterFrame (firstFrame s)) ++
        (delimit (false :: firstFrame (afterFrame s)) ++
          (afterFrame (afterFrame s) ++ delimit (firstFrame (afterFrame s) ++ [true])))) :=
    polyPack (hbank.comp polyAfterFrame)
      (polyPack (polyAppend (polyConst [false]) hcur)
        (polyAppend hacc ((polyAppend hcur (polyConst [true])).comp polyDelimit)))
  exact polyIte (hbank.comp polyIsEmpty) polyId (polyIte hlt polyId hbody)

private theorem unaryLt_false_le (a b : List Bool) :
    unaryLt (delimit a ++ b) = false → b.length ≤ a.length := by
  intro h
  have hfixL : ∀ y, unaryEqStep (delimit [] ++ y) = delimit [] ++ y := fun y => by
    simp [unaryEqStep]
  have hfixR : ∀ x, unaryEqStep (delimit x ++ []) = delimit x ++ [] := fun x => by
    simp [unaryEqStep, afterFrame_delimit_nil]
  have hrun : ∀ n (x y : List Bool),
      (firstFrame (unaryEqStep^[n] (delimit x ++ y))).length =
        x.length - min n (min x.length y.length) ∧
      (afterFrame (unaryEqStep^[n] (delimit x ++ y))).length =
        y.length - min n (min x.length y.length) := by
    intro n
    induction n with
    | zero => intro x y; simp
    | succ n ih =>
      intro x y
      rw [Function.iterate_succ_apply]
      cases x with
      | nil =>
        rw [hfixL, Function.iterate_fixed (hfixL _) n]; simp
      | cons c x' =>
        cases y with
        | nil =>
          rw [hfixR, Function.iterate_fixed (hfixR _) n]
          simp [firstFrame_delimit_nil, afterFrame_delimit_nil]
        | cons d y' =>
          have hst : unaryEqStep (delimit (c :: x') ++ (d :: y')) = delimit x' ++ y' := by
            simp [unaryEqStep]
          rw [hst]
          have ⟨h1', h2'⟩ := ih x' y'
          simp only [List.length_cons] at h1' h2' ⊢
          omega
  have ⟨ha, hb⟩ := hrun (3 * (delimit a ++ b).length + 1) a b
  have hle : min a.length b.length ≤ 3 * (delimit a ++ b).length + 1 := by
    rw [List.length_append, length_delimit]; omega
  rw [min_eq_right hle] at ha hb
  by_contra hgt
  push Not at hgt
  have hne0 : (afterFrame (unaryStrip (delimit a ++ b))).length ≠ 0 := by
    simp only [unaryStrip]; omega
  have h0 : (firstFrame (unaryStrip (delimit a ++ b))).length = 0 := by
    simp only [unaryStrip]; omega
  have h1' : (firstFrame (unaryStrip (delimit a ++ b))).isEmpty = true :=
    List.isEmpty_iff_length_eq_zero.2 h0
  have h2' : (afterFrame (unaryStrip (delimit a ++ b))).isEmpty = false := by
    cases hq : afterFrame (unaryStrip (delimit a ++ b)) <;> simp_all
  simp [unaryLt, h1', h2'] at h

private theorem unaryLt_le_false (a b : List Bool) (hle : b.length ≤ a.length) :
    unaryLt (delimit a ++ b) = false := by
  have hfixL : ∀ y, unaryEqStep (delimit [] ++ y) = delimit [] ++ y := fun y => by
    simp [unaryEqStep]
  have hfixR : ∀ x, unaryEqStep (delimit x ++ []) = delimit x ++ [] := fun x => by
    simp [unaryEqStep, afterFrame_delimit_nil]
  have hrun : ∀ n (x y : List Bool),
      (afterFrame (unaryEqStep^[n] (delimit x ++ y))).length =
        y.length - min n (min x.length y.length) := by
    intro n; induction n with
    | zero => intro x y; simp
    | succ n ih =>
      intro x y; rw [Function.iterate_succ_apply]
      cases x with
      | nil => rw [hfixL, Function.iterate_fixed (hfixL _) n]; simp
      | cons c x' =>
        cases y with
        | nil =>
          rw [hfixR, Function.iterate_fixed (hfixR _) n]; simp [afterFrame_delimit_nil]
        | cons d y' =>
          have hst : unaryEqStep (delimit (c :: x') ++ (d :: y')) = delimit x' ++ y' := by
            simp [unaryEqStep]
          rw [hst]; have h1' := ih x' y'; simp only [List.length_cons] at h1' ⊢; omega
  have hb := hrun (3 * (delimit a ++ b).length + 1) a b
  have hle' : min a.length b.length ≤ 3 * (delimit a ++ b).length + 1 := by
    rw [List.length_append, length_delimit]; omega
  rw [min_eq_right hle'] at hb
  have h0 : (afterFrame (unaryStrip (delimit a ++ b))).length = 0 := by
    simp only [unaryStrip]; omega
  have hem : (afterFrame (unaryStrip (delimit a ++ b))).isEmpty = true :=
    List.isEmpty_iff_length_eq_zero.2 h0
  simp [unaryLt, hem]

private theorem powListStep'_len (s : List Bool) : (powListStep' s).length ≤ s.length := by
  unfold powListStep'; dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · exact le_rfl
  · have hcur_le : (firstFrame (afterFrame s) ++ [true, true]).length ≤
        (firstFrame (firstFrame s)).length :=
      unaryLt_false_le _ _ (Bool.eq_false_iff.2 h2)
    have hf1 := length_frames s
    have hf2 := length_frames (afterFrame s)
    have hf3 := length_frames (firstFrame s)
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil] at hcur_le ⊢
    omega

private def powListEnc (uP0 : List Bool) : List Bool :=
  let mU := uP0 ++ uP0 ++ [true, true, true, true]
  let init := delimit (frameBank mU (true :: uP0)) ++ (delimit [] ++ [])
  afterFrame (afterFrame (powListStep'^[3 * init.length + 1] init))

private theorem isPolyTime_powListEnc : IsPolyTime powListEnc := by
  have hmU : IsPolyTime (fun u => u ++ u ++ [true, true, true, true]) :=
    polyAppend (polyAppend polyId polyId) (polyConst [true, true, true, true])
  have hinit : IsPolyTime (fun u =>
      delimit (frameBank (u ++ u ++ [true, true, true, true]) (true :: u)) ++ (delimit [] ++ [])) :=
    polyPack (isPolyTime_frameBank hmU (polyAppend (polyConst [true]) polyId))
      (polyConst (delimit [] ++ []))
  exact hinit.comp ((polyIterLe isPolyTime_powListStep' powListStep'_len).comp
    (polyAfterFrame.comp polyAfterFrame))

private theorem bitEncode_list_append {α : Type} [BitstringEncoding α] (l₁ l₂ : List α) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  change (((l₁ ++ l₂).map bitEncode).map delimit).flatten =
    ((l₁.map bitEncode).map delimit).flatten ++ ((l₂.map bitEncode).map delimit).flatten
  simp [List.map_append, List.flatten_append]

private theorem powListEnc_spec (p0 : ℕ) :
    powListEnc (List.replicate p0 true) =
      bitEncode ((List.range (p0 + 1)).map (2 ^ ·)) := by
  let m := 2 * p0 + 4
  have hmU : List.replicate p0 true ++ List.replicate p0 true ++ [true, true, true, true] =
      List.replicate m true := by
    simp only [m, ← List.replicate_add]
    have : [true, true, true, true] = List.replicate 4 true := rfl
    rw [this, ← List.replicate_add]; congr 1; omega
  have hrun : ∀ k e, k + e ≤ p0 + 1 →
      powListStep'^[k] (delimit (frameBank (List.replicate m true) (List.replicate k true)) ++
        (delimit (List.replicate e false) ++ bitEncode ((List.range e).map (2 ^ ·)))) =
      delimit [] ++ (delimit (List.replicate (e + k) false) ++
        bitEncode ((List.range (e + k)).map (2 ^ ·))) := by
    intro k
    induction k with
    | zero => intro e _; rw [frameBank_replicate]; simp
    | succ k ih =>
      intro e hke
      rw [Function.iterate_succ_apply]
      have hne : (frameBank (List.replicate m true) (List.replicate (k + 1) true)).isEmpty =
        false := by
        rw [frameBank_replicate,
          show List.replicate (k + 1) true = true :: List.replicate k true from List.replicate_succ,
          List.flatMap_cons]
        cases hr : List.replicate m true <;> simp [delimit]
      have hff : firstFrame (frameBank (List.replicate m true) (List.replicate (k + 1) true)) =
          List.replicate m true := by
        rw [frameBank_replicate,
          show List.replicate (k + 1) true = true :: List.replicate k true from List.replicate_succ,
          List.flatMap_cons, firstFrame_delimit]
      have hlt : unaryLt (delimit (List.replicate m true) ++
          (List.replicate e false ++ [true, true])) = false :=
        unaryLt_le_false _ _ (by simp [m]; omega)
      have hstep : powListStep' (delimit (frameBank (List.replicate m true)
            (List.replicate (k + 1) true)) ++
          (delimit (List.replicate e false) ++ bitEncode ((List.range e).map (2 ^ ·)))) =
          delimit (frameBank (List.replicate m true) (List.replicate k true)) ++
            (delimit (List.replicate (e + 1) false) ++
              bitEncode ((List.range (e + 1)).map (2 ^ ·))) := by
        simp only [powListStep', firstFrame_delimit, afterFrame_delimit, hne, hff, hlt,
          Bool.false_eq_true, ite_false, afterFrame_frameBank]
        rw [← List.replicate_succ, List.range_succ, List.map_append, List.map_singleton,
          bitEncode_list_append]
        congr 1; congr 1; congr 1
        change delimit _ = (([Computability.encodeNat (2 ^ e)]).map delimit).flatten
        simp [encodeNat_two_pow]
      rw [hstep, ih (e + 1) (by omega), show e + 1 + k = e + (k + 1) by omega]
  have hfix : ∀ x, powListStep' (delimit [] ++ x) = delimit [] ++ x := fun x => by
    simp [powListStep']
  simp only [powListEnc, hmU]
  have htr : true :: List.replicate p0 true = List.replicate (p0 + 1) true :=
    (List.replicate_succ (n := p0) (a := true)).symm
  rw [htr]
  have hle : p0 + 1 ≤ 3 * (delimit (frameBank (List.replicate m true)
      (List.replicate (p0 + 1) true)) ++ (delimit [] ++ [])).length + 1 := by
    have hfb : (frameBank (List.replicate m true) (List.replicate (p0 + 1) true)).length =
        (p0 + 1) * (2 * m + 1) := by
      rw [frameBank_replicate, List.length_flatMap, List.map_replicate, List.sum_replicate,
        smul_eq_mul, length_delimit, List.length_replicate]
    rw [List.length_append, length_delimit, hfb]; nlinarith
  have heq := iterate_of_ge (f := powListStep')
    (x := delimit (frameBank (List.replicate m true) (List.replicate (p0 + 1) true)) ++
      (delimit [] ++ []))
    (m := p0 + 1) (by
      have h0 := hrun (p0 + 1) 0 (by omega)
      simp only [List.replicate_zero, List.range_zero, List.map_nil, zero_add] at h0
      have hb0 : bitEncode ([] : List ℕ) = [] := rfl
      rw [hb0] at h0
      rw [h0]; exact hfix _) hle
  rw [heq]
  have h0 := hrun (p0 + 1) 0 (by omega)
  simp only [List.replicate_zero, List.range_zero, List.map_nil, zero_add] at h0
  have hb0 : bitEncode ([] : List ℕ) = [] := rfl
  rw [hb0] at h0
  rw [h0, afterFrame_delimit, afterFrame_delimit]

/-- Scan `1^(s*i) F 1^(s*(j-i)) F 1^(s*(k-j)) F` (concatenated) to `bitEncode (x3cRList q S)`. -/
private def scanRStep : Bool × Bool → Bool → (Bool × Bool) × List Bool
  | (false, false), true => ((false, false), [true, false])
  | (false, false), false => ((false, true), [true, true])
  | (false, true), true => ((true, false), [])
  | (false, true), false => ((true, true), [true, true, false])
  | (true, false), true => ((true, false), [true, false])
  | (true, false), false => ((true, true), [true, true, false])
  | (true, true), true => ((true, true), [])
  | (true, true), false => ((false, false), [])

private def scanRBits : List Bool → List Bool := scan scanRStep (fun _ => []) (false, false)

private theorem isPolyTime_scanRBits : IsPolyTime scanRBits := polyScan _ _ _

/-- Scan `1^(s*i) F 1^(s*(j-i)) F 1^(s*(k-j)) F` (concatenated) to `bitEncode (x3cSList q S)`. -/
private def scanSStep : Option (Bool × Bool) → Bool → Option (Bool × Bool) × List Bool
  | some (false, false), true => (some (false, false), [true, false])
  | some (false, false), false => (some (false, true), [true, true])
  | some (false, true), true => (some (true, false), [])
  | some (false, true), false => (some (true, true), [true, true])
  | some (true, false), true => (some (true, false), [true, false])
  | some (true, false), false => (some (true, true), [true, true])
  | some (true, true), true => (none, [])
  | some (true, true), false => (some (false, false), [true, true, false])
  | none, true => (none, [true, false])
  | none, false => (some (false, false), [true, true, false])

private def scanSBits : List Bool → List Bool := scan scanSStep (fun _ => []) (some (false, false))

private theorem isPolyTime_scanSBits : IsPolyTime scanSBits := polyScan _ _ _

private theorem scan_delimit_zeros {Q : Type} (step : Q → Bool → Q × List Bool)
    (fin : Q → List Bool) (q : Q) (h : step q true = (q, [true, false])) (k : ℕ) (r : List Bool) :
    scan step fin q (List.replicate k true ++ r) =
      (List.replicate k false).flatMap (fun b => [true, b]) ++ scan step fin q r := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, scan, h, List.flatMap_cons, List.append_assoc,
      ih]

private theorem scan_skip_ones {Q : Type} (step : Q → Bool → Q × List Bool)
    (fin : Q → List Bool) (q : Q) (h : step q true = (q, [])) (k : ℕ) (r : List Bool) :
    scan step fin q (List.replicate k true ++ r) = scan step fin q r := by
  induction k with
  | zero => simp
  | succ k ih => simp only [List.replicate_succ, List.cons_append, scan, h, List.nil_append, ih]

private def gapTriple (t : ℕ × ℕ × ℕ) : List Bool :=
  List.replicate t.1 true ++ [false] ++ List.replicate (t.2.1 - t.1) true ++ [false] ++
    List.replicate (t.2.2 - t.2.1) true ++ [false]

private theorem expand_gapTriple (s : ℕ) (t : ℕ × ℕ × ℕ) :
    expandBlock (delimit (List.replicate s true) ++ gapTriple t) =
      List.replicate (s * t.1) true ++ [false] ++
      List.replicate (s * (t.2.1 - t.1)) true ++ [false] ++
      List.replicate (s * (t.2.2 - t.2.1)) true ++ [false] := by
  have hrep : ∀ k, (List.replicate k true).flatMap
      (fun b => if b then List.replicate s true else [false]) = List.replicate (s * k) true := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.replicate_succ, List.flatMap_cons, ite_true, ih, ← List.replicate_add]
      congr 1; ring
  simp only [expandBlock_delimit, gapTriple, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, Bool.false_eq_true, ite_false, List.append_nil, hrep]

private theorem scanRBits_spec {q : ℕ} {S : List (ℕ × ℕ × ℕ)}
    (hS : ∀ t ∈ S, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 3 * q) :
    scanRBits (expandBlock (delimit (List.replicate (x3cStride q) true) ++ S.flatMap gapTriple)) =
      bitEncode (x3cRList q S) := by
  have hs_pos : 0 < x3cStride q := by simp [x3cStride, x3cD]
  induction S with
  | nil =>
    have h0 : delimit (List.replicate (x3cStride q) true) ++ ([] : List (
      ℕ × ℕ × ℕ)).flatMap gapTriple =
        delimit (List.replicate (x3cStride q) true) ++ [] := by simp
    rw [h0, expandBlock_delimit]; rfl
  | cons t S ih =>
    have ht := hS t (by simp)
    have hdiff : 1 ≤ x3cStride q * (t.2.1 - t.1) := Nat.mul_pos hs_pos (by omega)
    have hsub_eq : x3cStride q * t.2.1 - x3cStride q * t.1 - 1 =
        x3cStride q * (t.2.1 - t.1) - 1 := by rw [Nat.mul_sub]
    have hexp : expandBlock (delimit (List.replicate (x3cStride q) true) ++
        (t :: S).flatMap gapTriple) =
        expandBlock (delimit (List.replicate (x3cStride q) true) ++ gapTriple t) ++
        expandBlock (delimit (List.replicate (x3cStride q) true) ++ S.flatMap gapTriple) := by
      simp [expandBlock_delimit, List.flatMap_cons, List.flatMap_append]
    rw [hexp, expand_gapTriple]
    simp only [scanRBits, List.append_assoc, List.cons_append, List.nil_append]
    rw [scan_delimit_zeros scanRStep _ (false, false) rfl]
    simp only [scan, scanRStep]
    rw [show x3cStride q * (t.2.1 - t.1) = (x3cStride q * (t.2.1 - t.1) - 1) + 1 by omega,
      List.replicate_succ]
    simp only [List.cons_append, scan, scanRStep, List.nil_append]
    rw [scan_delimit_zeros scanRStep _ (true, false) rfl]
    simp only [scan, scanRStep]
    rw [scan_skip_ones scanRStep _ (true, true) rfl]
    simp only [scan, scanRStep, List.nil_append]
    have ih' := ih (fun t' ht' => hS t' (by simp [ht']))
    rw [show scan scanRStep (fun _ => []) (false, false)
        (expandBlock (delimit (List.replicate (x3cStride q) true) ++ S.flatMap gapTriple)) =
        scanRBits (expandBlock (delimit (List.replicate (x3cStride q) true) ++ S.flatMap gapTriple))
        from rfl, ih']
    change _ = delimit (Computability.encodeNat (2 ^ (x3cStride q * t.1) +
        2 ^ (x3cStride q * t.2.1))) ++ bitEncode (x3cRList q S)
    rw [encodeNat_two_pow_add (Nat.mul_lt_mul_of_pos_left ht.1 hs_pos), hsub_eq,
      delimit_eq]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc, List.cons_append, List.nil_append]

private theorem scanSBits_spec {q : ℕ} {S : List (ℕ × ℕ × ℕ)}
    (hS : ∀ t ∈ S, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 3 * q) :
    scanSBits (expandBlock (delimit (List.replicate (x3cStride q) true) ++ S.flatMap gapTriple)) =
      bitEncode (x3cSList q S) := by
  have hs_pos : 0 < x3cStride q := by simp [x3cStride, x3cD]
  induction S with
  | nil =>
    have h0 : delimit (List.replicate (x3cStride q) true) ++ ([] : List (
      ℕ × ℕ × ℕ)).flatMap gapTriple =
        delimit (List.replicate (x3cStride q) true) ++ [] := by simp
    rw [h0, expandBlock_delimit]; rfl
  | cons t S ih =>
    have ht := hS t (by simp)
    have hdiff1 : 1 ≤ x3cStride q * (t.2.1 - t.1) := Nat.mul_pos hs_pos (by omega)
    have hdiff2 : 1 ≤ x3cStride q * (t.2.2 - t.2.1) := Nat.mul_pos hs_pos (by omega)
    have hsub1 : x3cStride q * t.2.1 - x3cStride q * t.1 - 1 = x3cStride q * (t.2.1 - t.1) - 1 := by
      rw [Nat.mul_sub]
    have hsub2 : x3cStride q * t.2.2 - x3cStride q * t.2.1 - 1 = x3cStride q * (
      t.2.2 - t.2.1) - 1 := by
      rw [Nat.mul_sub]
    have hexp : expandBlock (delimit (List.replicate (x3cStride q) true) ++
        (t :: S).flatMap gapTriple) =
        expandBlock (delimit (List.replicate (x3cStride q) true) ++ gapTriple t) ++
        expandBlock (delimit (List.replicate (x3cStride q) true) ++ S.flatMap gapTriple) := by
      simp [expandBlock_delimit, List.flatMap_cons, List.flatMap_append]
    rw [hexp, expand_gapTriple]
    simp only [scanSBits, List.append_assoc, List.cons_append, List.nil_append]
    rw [scan_delimit_zeros scanSStep _ (some (false, false)) rfl]
    simp only [scan, scanSStep]
    rw [show x3cStride q * (t.2.1 - t.1) = (x3cStride q * (t.2.1 - t.1) - 1) + 1 by omega,
      List.replicate_succ]
    simp only [List.cons_append, scan, scanSStep, List.nil_append]
    rw [scan_delimit_zeros scanSStep _ (some (true, false)) rfl]
    simp only [scan, scanSStep]
    rw [show x3cStride q * (t.2.2 - t.2.1) = (x3cStride q * (t.2.2 - t.2.1) - 1) + 1 by omega,
      List.replicate_succ]
    simp only [List.cons_append, scan, scanSStep, List.nil_append]
    rw [scan_delimit_zeros scanSStep _ none rfl]
    simp only [scan, scanSStep]
    have ih' := ih (fun t' ht' => hS t' (by simp [ht']))
    rw [show scan scanSStep (fun _ => []) (some (false, false))
        (expandBlock (delimit (List.replicate (x3cStride q) true) ++ S.flatMap gapTriple)) =
        scanSBits (expandBlock (delimit (List.replicate (x3cStride q) true) ++ S.flatMap gapTriple))
        from rfl, ih']
    change _ = delimit (Computability.encodeNat (2 ^ (x3cStride q * t.1) +
        2 ^ (x3cStride q * t.2.1) + 2 ^ (x3cStride q * t.2.2))) ++ bitEncode (x3cSList q S)
    rw [encodeNat_two_pow_add3 (Nat.mul_lt_mul_of_pos_left ht.1 hs_pos)
      (Nat.mul_lt_mul_of_pos_left ht.2.1 hs_pos), hsub1, hsub2, delimit_eq]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc, List.cons_append, List.nil_append]

/-! #### Parsing `encodeE n es` and emitting `gapStream (colTriples n es)` -/

private def parseN : List Bool → List Bool :=
  scan (fun st b => if st then (b, if b then [true] else []) else (false, [])) (fun _ => []) true

private def parseM : List Bool → List Bool :=
  scan (fun st b => match st with
    | none => (if b then none else some false, [])
    | some false => (if b then some false else some true, [])
    | some true => (if b then some true else some false, if b then [] else [true]))
    (fun _ => []) none

private def parseEdges : List Bool → List Bool :=
  scan (fun st b => match st with
    | none => (if b then none else some false, [])
    | some false => (if b then some false else some true,
        if b then [true, true, true, true] else [true, false])
    | some true => (if b then some true else some false,
        if b then [true, true] else [false]))
    (fun _ => []) none

private theorem isPolyTime_parseN : IsPolyTime parseN := polyScan _ _ _
private theorem isPolyTime_parseM : IsPolyTime parseM := polyScan _ _ _
private theorem isPolyTime_parseEdges : IsPolyTime parseEdges := polyScan _ _ _

private theorem scan_rep_true {Q : Type} (step : Q → Bool → Q × List Bool) (fin : Q → List Bool)
    (q : Q) (w : List Bool) (h : step q true = (q, w)) (k : ℕ) (r : List Bool) :
    scan step fin q (List.replicate k true ++ r) =
      (List.replicate k true).flatMap (fun _ => w) ++ scan step fin q r := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, scan, h, List.flatMap_cons, List.append_assoc,
      ih]

private theorem parseN_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    parseN (Cslib.Complexity.Karp.encodeE n es) = List.replicate n true := by
  have hfalse : ∀ r : List Bool,
      scan (fun st b => if st then (b, if b then [true] else []) else (false, []))
        (fun _ => []) false r = [] := by
    intro r; induction r with
    | nil => rfl
    | cons _ _ ih => simp [scan, ih]
  simp only [parseN, Cslib.Complexity.Karp.encodeE]
  rw [scan_rep_true _ _ true [true] rfl]
  simp only [scan, ite_true, Bool.false_eq_true, ite_false, hfalse, List.append_nil]
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private theorem parseM_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    parseM (Cslib.Complexity.Karp.encodeE n es) = List.replicate es.length true := by
  let step : Option Bool → Bool → Option Bool × List Bool := fun st b => match st with
    | none => (if b then none else some false, [])
    | some false => (if b then some false else some true, [])
    | some true => (if b then some true else some false, if b then [] else [true])
  have hloop : ∀ l : List (ℕ × ℕ),
      scan step (fun _ => []) (some false)
        (l.flatMap fun e =>
          List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) =
      List.replicate l.length true := by
    intro l; induction l with
    | nil => rfl
    | cons e l ih =>
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
      rw [scan_skip_ones step _ (some false) rfl]
      simp only [scan, step, Bool.false_eq_true, ite_false, List.nil_append]
      rw [scan_skip_ones step _ (some true) rfl]
      simp only [scan, step, Bool.false_eq_true, ite_false, List.singleton_append, ih,
        List.length_cons, List.replicate_succ]
  simp only [parseM, Cslib.Complexity.Karp.encodeE]
  rw [scan_skip_ones step _ none rfl]
  simpa [step, scan] using hloop es

private def encEdges (es : List (ℕ × ℕ)) : List Bool :=
  es.flatMap fun e => delimit (delimit (List.replicate e.1 true) ++ List.replicate e.2 true)

private theorem parseEdges_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    parseEdges (Cslib.Complexity.Karp.encodeE n es) = encEdges es := by
  let step : Option Bool → Bool → Option Bool × List Bool := fun st b => match st with
    | none => (if b then none else some false, [])
    | some false => (if b then some false else some true,
        if b then [true, true, true, true] else [true, false])
    | some true => (if b then some true else some false,
        if b then [true, true] else [false])
  have hu : ∀ k, (List.replicate k true).flatMap (fun _ => [true, true, true, true]) ++
      [true, false] = (delimit (List.replicate k true)).flatMap (fun b => [true, b]) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, List.flatMap_cons, delimit, List.append_assoc, ih]
      rfl
  have hv : ∀ k, (List.replicate k true).flatMap (fun _ => [true, true]) =
      (List.replicate k true).flatMap (fun b => [true, b]) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  have hloop : ∀ l : List (ℕ × ℕ),
      scan step (fun _ => []) (some false)
        (l.flatMap fun e =>
          List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) =
      encEdges l := by
    intro l; induction l with
    | nil => rfl
    | cons e l ih =>
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
      rw [scan_rep_true step _ (some false) [true, true, true, true] rfl]
      simp only [scan, step, Bool.false_eq_true, ite_false]
      rw [scan_rep_true step _ (some true) [true, true] rfl]
      simp only [scan, step, Bool.false_eq_true, ite_false, ih]
      conv_rhs => rw [encEdges, List.flatMap_cons, delimit_eq, List.flatMap_append,
        ← hu e.1, ← hv e.2]
      simp only [List.append_assoc, encEdges]
  simp only [parseEdges, Cslib.Complexity.Karp.encodeE]
  rw [scan_skip_ones step _ none rfl]
  simpa [step, scan] using hloop es

private theorem expand_mul (a b : ℕ) :
    expandBlock (delimit (List.replicate a true) ++ List.replicate b true) =
      List.replicate (a * b) true := by
  rw [expandBlock_delimit]
  induction b with
  | zero => simp
  | succ b ih =>
    simp only [List.replicate_succ, List.flatMap_cons, ite_true, ih, ← List.replicate_add]
    congr 1; ring

private theorem range_flatMap_mul {β : Type} (a b : ℕ) (f : ℕ → List β) :
    (List.range a).flatMap (fun w => (List.range b).flatMap (fun r => f (w * b + r))) =
      (List.range (a * b)).flatMap f := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih, Nat.succ_mul,
      List.range_add, List.flatMap_append, List.flatMap_map]

-- Helper: emit a single gap triple from unary strings
private def mkGap (a b c : List Bool) : List Bool := a ++ [false] ++ b ++ [false] ++ c ++ [false]

private theorem polyMkGap {fa fb fc : List Bool → List Bool}
    (ha : IsPolyTime fa) (hb : IsPolyTime fb) (hc : IsPolyTime fc) :
    IsPolyTime (fun x => mkGap (fa x) (fb x) (fc x)) :=
  polyAppend (polyAppend (polyAppend (polyAppend (polyAppend ha (polyConst [false])) hb)
    (polyConst [false])) hc) (polyConst [false])

-- Piece 1: gapStream for triplesU n R
private def gapUStep (s : List Bool) : List Bool :=
  let bank := firstFrame s
  let r1 := afterFrame s
  let u3NR := firstFrame r1
  let r2 := afterFrame r1
  let cur := firstFrame r2
  let acc := afterFrame r2
  let chunk := mkGap cur u3NR u3NR
  if bank.isEmpty then s
  else if unaryLt (delimit (firstFrame bank) ++ (chunk ++ [true, true, true, true])) then s
  else delimit (afterFrame bank) ++ (delimit u3NR ++ (delimit (true :: cur) ++ (acc ++ chunk)))

private theorem isPolyTime_gapUStep : IsPolyTime gapUStep := by
  have hbank : IsPolyTime firstFrame := polyFirstFrame
  have hr1 : IsPolyTime afterFrame := polyAfterFrame
  have hu3NR : IsPolyTime (fun s => firstFrame (afterFrame s)) := hr1.comp polyFirstFrame
  have hr2 : IsPolyTime (fun s => afterFrame (afterFrame s)) := hr1.comp polyAfterFrame
  have hcur : IsPolyTime (fun s => firstFrame (afterFrame (afterFrame s))) :=
    hr2.comp polyFirstFrame
  have hacc : IsPolyTime (fun s => afterFrame (afterFrame (afterFrame s))) :=
    hr2.comp polyAfterFrame
  have hchunk := polyMkGap hcur hu3NR hu3NR
  have hlt := (polyPack (hbank.comp polyFirstFrame)
    (polyAppend hchunk (polyConst [true, true, true, true]))).comp isPolyTime_unaryLt
  have hbody := polyPack (hbank.comp polyAfterFrame)
    (polyPack hu3NR (polyPack (polyAppend (polyConst [true]) hcur) (polyAppend hacc hchunk)))
  exact polyIte (hbank.comp polyIsEmpty) polyId (polyIte hlt polyId hbody)

private theorem gapUStep_len (s : List Bool) : (gapUStep s).length ≤ s.length := by
  unfold gapUStep; dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · exact le_rfl
  · have hle := unaryLt_false_le _ _ (Bool.eq_false_iff.2 h2)
    have hf1 := length_frames s
    have hf2 := length_frames (afterFrame s)
    have hf3 := length_frames (afterFrame (afterFrame s))
    have hfb := length_frames (firstFrame s)
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil] at hle ⊢
    omega

private theorem polyBankRun {init step : List Bool → List Bool} (hinit : IsPolyTime init)
    (hstep : IsPolyTime step) (hlen : ∀ s, (step s).length ≤ s.length) :
    IsPolyTime (fun s => step^[3 * (init s).length + 1] (init s)) :=
  hinit.comp (polyIterLe hstep hlen)

private theorem rep3_add (k : ℕ) :
    [true, true, true] ++ List.replicate (3 * k) true = List.replicate (3 * (k + 1)) true := by
  rw [show [true, true, true] = List.replicate 3 true from rfl, ← List.replicate_add]
  congr 1; ring

private def gapUInit (u3NR : List Bool) : List Bool :=
  let mU := u3NR ++ u3NR ++ u3NR ++ List.replicate 8 true
  delimit (frameBank mU u3NR) ++ (delimit u3NR ++ (delimit [] ++ []))

private def gapUEnc (u3NR : List Bool) : List Bool :=
  afterFrame (afterFrame (afterFrame (gapUStep^[3 * (gapUInit u3NR).length + 1] (gapUInit u3NR))))

private theorem isPolyTime_gapUEnc : IsPolyTime gapUEnc := by
  have hmU : IsPolyTime (fun u => u ++ u ++ u ++ List.replicate 8 true) :=
    polyAppend (polyAppend (polyAppend polyId polyId) polyId) (polyConst (
      List.replicate 8 true))
  have hinit : IsPolyTime gapUInit := by
    unfold gapUInit
    exact polyPack (isPolyTime_frameBank hmU polyId) (polyPack polyId (polyConst (delimit [] ++
      [])))
  have h1 := polyBankRun hinit isPolyTime_gapUStep gapUStep_len
  exact ((h1.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame

private theorem gapUEnc_spec (n R : ℕ) :
    gapUEnc (List.replicate (3 * n * R) true) = (triplesU n R).flatMap gapTriple := by
  let N := 3 * n * R
  let m := 3 * N + 8
  have hmU : List.replicate N true ++ List.replicate N true ++ List.replicate N true ++
      List.replicate 8 true = List.replicate m true := by
    rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add]; congr 1; omega
  let fU (i : ℕ) : List Bool :=
    mkGap (List.replicate i true) (List.replicate N true) (List.replicate N true)
  have hrun : ∀ k e, k + e ≤ N →
      gapUStep^[k] (delimit (frameBank (List.replicate m true) (List.replicate k true)) ++
        (delimit (List.replicate N true) ++ (delimit (List.replicate e true) ++
          (List.range e).flatMap fU))) =
      delimit [] ++ (delimit (List.replicate N true) ++
        (delimit (List.replicate (e + k) true) ++ (List.range (e + k)).flatMap fU)) := by
    intro k; induction k with
    | zero => intro e _; rw [frameBank_replicate]; simp
    | succ k ih =>
      intro e hke
      rw [Function.iterate_succ_apply]
      have hne : (frameBank (List.replicate m true) (List.replicate (k + 1) true)).isEmpty =
        false := by
        rw [frameBank_replicate,
          show List.replicate (k + 1) true = true :: List.replicate k true from List.replicate_succ,
          List.flatMap_cons]
        cases List.replicate m true <;> simp [delimit]
      have hff : firstFrame (frameBank (List.replicate m true) (List.replicate (k + 1) true)) =
          List.replicate m true := by
        rw [frameBank_replicate,
          show List.replicate (k + 1) true = true :: List.replicate k true from List.replicate_succ,
          List.flatMap_cons, firstFrame_delimit]
      have hlt : unaryLt (delimit (List.replicate m true) ++
          (fU e ++ [true, true, true, true])) = false :=
        unaryLt_le_false _ _ (by simp [fU, mkGap, m]; omega)
      have hstep : gapUStep (delimit (frameBank (List.replicate m true)
            (List.replicate (k + 1) true)) ++
          (delimit (List.replicate N true) ++ (delimit (List.replicate e true) ++
            (List.range e).flatMap fU))) =
          delimit (frameBank (List.replicate m true) (List.replicate k true)) ++
            (delimit (List.replicate N true) ++ (delimit (List.replicate (e + 1) true) ++
              (List.range (e + 1)).flatMap fU)) := by
        simp only [gapUStep, firstFrame_delimit, afterFrame_delimit, hne, hff,
          Bool.false_eq_true, ite_false, afterFrame_frameBank]
        change (if unaryLt (delimit (List.replicate m true) ++
            (fU e ++ [true, true, true, true])) = true then _ else _) = _
        simp only [hlt, Bool.false_eq_true, ite_false, ← List.replicate_succ, List.range_succ,
          List.flatMap_append, List.flatMap_singleton, fU]
      rw [hstep, ih (e + 1) (by omega), show e + 1 + k = e + (k + 1) by omega]
  have hfix : ∀ x, gapUStep (delimit [] ++ x) = delimit [] ++ x := fun x => by simp [gapUStep]
  have hle : N ≤ 3 * (delimit (frameBank (List.replicate m true) (List.replicate N true)) ++
      (delimit (List.replicate N true) ++ (delimit [] ++ []))).length + 1 := by
    have hfb : (frameBank (List.replicate m true) (List.replicate N true)).length = N * (
      2 * m + 1) := by
      rw [frameBank_replicate, List.length_flatMap, List.map_replicate, List.sum_replicate,
        smul_eq_mul, length_delimit, List.length_replicate]
    rw [List.length_append, length_delimit, hfb]; nlinarith
  have h0 := hrun N 0 (by omega)
  simp only [List.replicate_zero, List.range_zero, List.flatMap_nil, zero_add] at h0
  have hinit_eq : gapUInit (List.replicate N true) =
      delimit (frameBank (List.replicate m true) (List.replicate N true)) ++
        (delimit (List.replicate N true) ++ (delimit [] ++ [])) := by
    simp only [gapUInit, hmU]
  simp only [gapUEnc, show List.replicate (3 * n * R) true = List.replicate N true from rfl,
    hinit_eq]
  rw [iterate_of_ge (m := N) (by rw [h0]; exact hfix _) hle, h0, afterFrame_delimit,
    afterFrame_delimit, afterFrame_delimit]
  simp only [triplesU, List.flatMap_assoc, List.flatMap_map]
  rw [show N = n * R * 3 by simp [N]; ring, ← range_flatMap_mul (n * R) 3,
    ← range_flatMap_mul n R]
  refine List.flatMap_congr fun w _ => List.flatMap_congr fun r _ => List.flatMap_congr fun c _ =>
    ?_
  simp only [fU, mkGap, gapTriple, tripleU, idxA, idxB, idxP, N]
  have h6 : 6 * n * R = 3 * n * R + 3 * n * R := by ring
  have h1 : (w * R + r) * 3 + c = 3 * (w * R + r) + c := by ring
  have h2 : 3 * n * R + 3 * (w * R + r) + c - (3 * (w * R + r) + c) = 3 * n * R := by omega
  have h3 : 6 * n * R + 3 * (w * R + r) + c - (3 * n * R + 3 * (w * R + r) + c) = 3 * n * R := by
    omega
  rw [h1, h2, h3]

-- Piece 2: gapStream for triplesV n R
private def emitV3 (i0 d1 d2 : List Bool) : List Bool :=
  mkGap i0 d1 d2 ++ mkGap (true :: i0) d1 d2 ++ mkGap (true :: true :: i0) d1 d2

private theorem polyEmitV3 {fi fd1 fd2 : List Bool → List Bool}
    (hi : IsPolyTime fi) (hd1 : IsPolyTime fd1) (hd2 : IsPolyTime fd2) :
    IsPolyTime (fun x => emitV3 (fi x) (fd1 x) (fd2 x)) :=
  polyAppend (polyAppend (polyMkGap hi hd1 hd2)
    (polyMkGap (polyAppend (polyConst [true]) hi) hd1 hd2))
    (polyMkGap (polyAppend (polyConst [true, true]) hi) hd1 hd2)

private def gapVStep (s : List Bool) : List Bool :=
  let bank := firstFrame s
  let r1 := afterFrame s
  let cfg := firstFrame r1
  let r2 := afterFrame r1
  let w3R := firstFrame r2
  let r3 := afterFrame r2
  let rRem := firstFrame r3
  let r4 := afterFrame r3
  let r3U := firstFrame r4
  let acc := afterFrame r4
  let u3NR := firstFrame cfg
  let c1 := afterFrame cfg
  let u3R := firstFrame c1
  let uRm1 := afterFrame c1
  let u6NR := u3NR ++ u3NR
  let chunk :=
    if rRem.isEmpty then emitV3 w3R (u3NR ++ r3U) u6NR
    else emitV3 (w3R ++ r3U ++ [true, true, true]) u3NR.tail.tail.tail u6NR
  let nextW3R := if rRem.isEmpty then w3R ++ u3R else w3R
  let nextRRem := if rRem.isEmpty then uRm1 else rRem.tail
  let nextR3U := if rRem.isEmpty then [] else [true, true, true] ++ r3U
  if bank.isEmpty then s
  else if unaryLt (delimit (firstFrame bank) ++ (chunk ++ u3R ++ uRm1 ++ [true, true, true, true]))
    then s
  else delimit (afterFrame bank) ++ (delimit cfg ++ (delimit nextW3R ++
    (delimit nextRRem ++ (delimit nextR3U ++ (acc ++ chunk)))))

private theorem isPolyTime_gapVStep : IsPolyTime gapVStep := by
  have hbank := polyFirstFrame
  have hr1 := polyAfterFrame
  have hcfg := hr1.comp polyFirstFrame
  have hr2 := hr1.comp polyAfterFrame
  have hw3R := hr2.comp polyFirstFrame
  have hr3 := hr2.comp polyAfterFrame
  have hrRem := hr3.comp polyFirstFrame
  have hr4 := hr3.comp polyAfterFrame
  have hr3U := hr4.comp polyFirstFrame
  have hacc := hr4.comp polyAfterFrame
  have hu3NR := hcfg.comp polyFirstFrame
  have hc1 := hcfg.comp polyAfterFrame
  have hu3R := hc1.comp polyFirstFrame
  have huRm1 := hc1.comp polyAfterFrame
  have hu6NR := polyAppend hu3NR hu3NR
  have hremE := hrRem.comp polyIsEmpty
  have hchunk := polyIte hremE
    (polyEmitV3 hw3R (polyAppend hu3NR hr3U) hu6NR)
    (polyEmitV3 (polyAppend (polyAppend hw3R hr3U) (polyConst [true, true, true]))
      ((hu3NR.comp polyTail).comp (polyTail.comp polyTail)) hu6NR)
  have hnw := polyIte hremE (polyAppend hw3R hu3R) hw3R
  have hnr := polyIte hremE huRm1 (hrRem.comp polyTail)
  have hn3 := polyIte hremE (polyConst []) (polyAppend (polyConst [true, true, true]) hr3U)
  have hlt := (polyPack (hbank.comp polyFirstFrame)
    (polyAppend (polyAppend (polyAppend hchunk hu3R) huRm1)
      (polyConst [true, true, true, true]))).comp isPolyTime_unaryLt
  have hbody := polyPack (hbank.comp polyAfterFrame) (polyPack hcfg (polyPack hnw
    (polyPack hnr (polyPack hn3 (polyAppend hacc hchunk)))))
  exact polyIte (hbank.comp polyIsEmpty) polyId (polyIte hlt polyId hbody)

private theorem len_guard_ite {s cand bank guard : List Bool}
    (h : guard.length ≤ (firstFrame bank).length → cand.length ≤ s.length) :
    (if bank.isEmpty = true then s
     else if unaryLt (delimit (firstFrame bank) ++ guard) = true then s else cand).length ≤
      s.length := by
  split_ifs with h1 h2
  · exact le_rfl
  · exact le_rfl
  · exact h (unaryLt_false_le _ _ (Bool.eq_false_iff.2 h2))

private theorem gapVStep_len (s : List Bool) : (gapVStep s).length ≤ s.length := by
  unfold gapVStep
  apply len_guard_ite
  intro hle
  have hf1 := length_frames s
  have hf2 := length_frames (afterFrame s)
  have hf3 := length_frames (afterFrame (afterFrame s))
  have hf4 := length_frames (afterFrame (afterFrame (afterFrame s)))
  have hf5 := length_frames (afterFrame (afterFrame (afterFrame (afterFrame s))))
  have hfb := length_frames (firstFrame s)
  have htail : (firstFrame (afterFrame (afterFrame (afterFrame s)))).tail.length ≤
      (firstFrame (afterFrame (afterFrame (afterFrame s)))).length := by
    cases firstFrame (afterFrame (afterFrame (afterFrame s))) <;> simp
  have hrem_pos : (firstFrame (afterFrame (afterFrame (afterFrame s)))).length ≥ 0 := Nat.zero_le _
  by_cases he : (firstFrame (afterFrame (afterFrame (afterFrame s)))).isEmpty = true <;>
    simp only [he, Bool.false_eq_true, ite_true, ite_false, List.length_append, length_delimit,
      List.length_cons, List.length_nil] at hle ⊢ <;> omega

private def gapVInit (s : List Bool) : List Bool :=
  let uN := firstFrame s
  let r1 := afterFrame s
  let uR := firstFrame r1
  let u3NR := afterFrame r1
  let uNR := expandBlock (delimit uN ++ uR)
  let u3R := uR ++ uR ++ uR
  let uRm1 := uR.tail
  let cfg := delimit u3NR ++ (delimit u3R ++ uRm1)
  let mU := expandBlock (delimit (List.replicate 12 true) ++ u3NR) ++ u3R ++ uRm1 ++
    List.replicate 16 true
  delimit (frameBank mU uNR) ++ (delimit cfg ++ (delimit [] ++
    (delimit uRm1 ++ (delimit [] ++ []))))

private def gapVEnc (s : List Bool) : List Bool :=
  afterFrame (afterFrame (afterFrame (afterFrame (afterFrame
    (gapVStep^[3 * (gapVInit s).length + 1] (gapVInit s))))))

private theorem isPolyTime_gapVEnc : IsPolyTime gapVEnc := by
  have huN := polyFirstFrame
  have hr1 := polyAfterFrame
  have huR := hr1.comp polyFirstFrame
  have hu3NR := hr1.comp polyAfterFrame
  have huNR := (polyPack huN huR).comp isPolyTime_expandBlock
  have hu3R := polyAppend (polyAppend huR huR) huR
  have huRm1 := huR.comp polyTail
  have hcfg := polyPack hu3NR (polyPack hu3R huRm1)
  have hmU := polyAppend (polyAppend (polyAppend
    ((polyPack (polyConst (List.replicate 12 true)) hu3NR).comp isPolyTime_expandBlock) hu3R)
    huRm1) (polyConst (List.replicate 16 true))
  have hinit : IsPolyTime gapVInit := by
    unfold gapVInit
    exact polyPack (isPolyTime_frameBank hmU huNR)
      (polyPack hcfg (polyPack (polyConst []) (polyPack huRm1
        (polyConst (delimit [] ++ [])))))
  have h1 := polyBankRun hinit isPolyTime_gapVStep gapVStep_len
  have hres := ((((h1.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp
    polyAfterFrame).comp polyAfterFrame
  dsimp only [Function.comp_def] at hres
  exact hres

private theorem gapVEnc_spec {n R : ℕ} (hn : 3 ≤ n) (hR : 2 ≤ R) :
    gapVEnc (delimit (List.replicate n true) ++ (delimit (List.replicate R true) ++
      List.replicate (3 * n * R) true)) = (triplesV n R).flatMap gapTriple := by
  let N := 3 * n * R
  let cfg := delimit (List.replicate N true) ++
    (delimit (List.replicate (3 * R) true) ++ List.replicate (R - 1) true)
  let m := 12 * N + 3 * R + (R - 1) + 16
  have hu3R : List.replicate R true ++ List.replicate R true ++ List.replicate R true =
      List.replicate (3 * R) true := by
    rw [← List.replicate_add, ← List.replicate_add]; congr 1; omega
  have huRm1 : (List.replicate R true).tail = List.replicate (R - 1) true := by
    rw [show R = (R - 1) + 1 by omega, List.replicate_succ]; rfl
  have hmU : List.replicate (12 * N) true ++ List.replicate (3 * R) true ++
      List.replicate (R - 1) true ++ List.replicate 16 true = List.replicate m true := by
    rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add]
  let rowV (w r : ℕ) : List Bool :=
    ((List.range 3).map (tripleV n R w r)).flatMap gapTriple
  have hrowV_lt : ∀ {w r}, r + 1 < R →
      rowV w r = emitV3 (List.replicate (3 * w * R) true ++ List.replicate (3 * r) true ++
        [true, true, true]) (List.replicate N true).tail.tail.tail
        (List.replicate N true ++ List.replicate N true) := by
    intro w r hr
    have htail3 : (List.replicate N true).tail.tail.tail = List.replicate (N - 3) true := by
      have hN : 3 ≤ N := by dsimp only [N]; nlinarith
      rw [show N = (N - 3) + 1 + 1 + 1 by omega, List.replicate_succ, List.replicate_succ,
        List.replicate_succ]; rfl
    have hmod : (r + 1) % R = r + 1 := Nat.mod_eq_of_lt hr
    have hrange3 : List.range 3 = [0, 1, 2] := by decide
    simp only [rowV, hrange3, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, emitV3, mkGap, gapTriple, tripleV, idxA, idxB, idxD, hmod, htail3,
      ← List.replicate_add, show [true, true, true] = List.replicate 3 true from rfl,
      ← List.replicate_succ, List.append_assoc]
    have hN : 3 ≤ N := by dsimp only [N]; nlinarith
    have h9 : 9 * n * R = 3 * n * R + 3 * n * R + 3 * n * R := by ring
    have hmul : 3 * (w * R + r) = 3 * w * R + 3 * r := by ring
    have h1 : 3 * (w * R + (r + 1)) + 0 = 3 * w * R + 3 * r + 3 := by ring
    have h2 : 3 * (w * R + (r + 1)) + 1 = 3 * w * R + 3 * r + 3 + 1 := by ring
    have h3 : 3 * (w * R + (r + 1)) + 2 = 3 * w * R + 3 * r + 3 + 1 + 1 := by ring
    rw [h1, h2, h3]
    have h4 : 3 * n * R + 3 * (w * R + r) + 0 - (3 * w * R + 3 * r + 3) = N - 3 := by
      dsimp only [N]; omega
    have h5 : 3 * n * R + 3 * (w * R + r) + 1 - (3 * w * R + 3 * r + 3 + 1) = N - 3 := by
      dsimp only [N]; omega
    have h6 : 3 * n * R + 3 * (w * R + r) + 2 - (3 * w * R + 3 * r + 3 + 1 + 1) = N - 3 := by
      dsimp only [N]; omega
    have h7 : 9 * n * R + 3 * (w * R + r) + 0 - (3 * n * R + 3 * (w * R + r) + 0) = N + N := by
      dsimp only [N]; omega
    have h8 : 9 * n * R + 3 * (w * R + r) + 1 - (3 * n * R + 3 * (w * R + r) + 1) = N + N := by
      dsimp only [N]; omega
    have h9' : 9 * n * R + 3 * (w * R + r) + 2 - (3 * n * R + 3 * (w * R + r) + 2) = N + N := by
      dsimp only [N]; omega
    rw [h4, h5, h6, h7, h8, h9']
  have hrowV_end : ∀ w,
      rowV w (R - 1) = emitV3 (List.replicate (3 * w * R) true)
        (List.replicate N true ++ List.replicate (3 * (R - 1)) true)
        (List.replicate N true ++ List.replicate N true) := by
    intro w
    have hmod : (R - 1 + 1) % R = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have hrange3 : List.range 3 = [0, 1, 2] := by decide
    simp only [rowV, hrange3, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, emitV3, mkGap, gapTriple, tripleV, idxA, idxB, idxD, hmod,
      ← List.replicate_add, ← List.replicate_succ, List.append_assoc]
    have h9 : 9 * n * R = 3 * n * R + 3 * n * R + 3 * n * R := by ring
    have hmul : 3 * (w * R + (R - 1)) = 3 * w * R + 3 * (R - 1) := by ring
    have h1 : 3 * (w * R + 0) + 0 = 3 * w * R := by ring
    have h2 : 3 * (w * R + 0) + 1 = 3 * w * R + 1 := by ring
    have h3 : 3 * (w * R + 0) + 2 = 3 * w * R + 1 + 1 := by ring
    rw [h1, h2, h3]
    have h4 : 3 * n * R + 3 * (w * R + (R - 1)) + 0 - 3 * w * R = N + 3 * (R - 1) := by
      dsimp only [N]; omega
    have h5 : 3 * n * R + 3 * (w * R + (R - 1)) + 1 - (3 * w * R + 1) = N + 3 * (R - 1) := by
      dsimp only [N]; omega
    have h6 : 3 * n * R + 3 * (w * R + (R - 1)) + 2 - (3 * w * R + 1 + 1) = N + 3 * (R - 1) := by
      dsimp only [N]; omega
    have h7 : 9 * n * R + 3 * (w * R + (R - 1)) + 0 -
        (3 * n * R + 3 * (w * R + (R - 1)) + 0) = N + N := by dsimp only [N]; omega
    have h8 : 9 * n * R + 3 * (w * R + (R - 1)) + 1 -
        (3 * n * R + 3 * (w * R + (R - 1)) + 1) = N + N := by dsimp only [N]; omega
    have h9' : 9 * n * R + 3 * (w * R + (R - 1)) + 2 -
        (3 * n * R + 3 * (w * R + (R - 1)) + 2) = N + N := by dsimp only [N]; omega
    rw [h4, h5, h6, h7, h8, h9']
  let fV (idx : ℕ) : List Bool := rowV (idx / R) (idx % R)
  have hrun : ∀ k idx, k + idx ≤ n * R →
      gapVStep^[k] (delimit (frameBank (List.replicate m true) (List.replicate k true)) ++
        (delimit cfg ++ (delimit (List.replicate (3 * (idx / R) * R) true) ++
          (delimit (List.replicate (R - 1 - idx % R) true) ++
            (delimit (List.replicate (3 * (idx % R)) true) ++ (List.range idx).flatMap fV))))) =
      delimit [] ++ (delimit cfg ++ (delimit (List.replicate (3 * ((idx + k) / R) * R) true) ++
        (delimit (List.replicate (R - 1 - (idx + k) % R) true) ++
          (delimit (List.replicate (3 * ((idx + k) % R)) true) ++
            (List.range (idx + k)).flatMap fV)))) := by
    intro k; induction k with
    | zero => intro idx _; rw [frameBank_replicate]; simp
    | succ k ih =>
      intro idx hki
      rw [Function.iterate_succ_apply]
      have hne : (frameBank (List.replicate m true) (List.replicate (k + 1) true)).isEmpty =
        false := by
        rw [frameBank_replicate,
          show List.replicate (k + 1) true = true :: List.replicate k true from List.replicate_succ,
          List.flatMap_cons]
        cases List.replicate m true <;> simp [delimit]
      have hff : firstFrame (frameBank (List.replicate m true) (List.replicate (k + 1) true)) =
          List.replicate m true := by
        rw [frameBank_replicate,
          show List.replicate (k + 1) true = true :: List.replicate k true from List.replicate_succ,
          List.flatMap_cons, firstFrame_delimit]
      have hrm : idx % R < R := Nat.mod_lt _ (by omega)
      have hwlt : idx / R < n := (Nat.div_lt_iff_lt_mul (by omega : 0 < R)).2 (by omega)
      have hstep : gapVStep (delimit (frameBank (List.replicate m true)
            (List.replicate (k + 1) true)) ++
          (delimit cfg ++ (delimit (List.replicate (3 * (idx / R) * R) true) ++
            (delimit (List.replicate (R - 1 - idx % R) true) ++
              (delimit (List.replicate (3 * (idx % R)) true) ++ (List.range idx).flatMap fV))))) =
          delimit (frameBank (List.replicate m true) (List.replicate k true)) ++
            (delimit cfg ++ (delimit (List.replicate (3 * ((idx + 1) / R) * R) true) ++
              (delimit (List.replicate (R - 1 - (idx + 1) % R) true) ++
                (delimit (List.replicate (3 * ((idx + 1) % R)) true) ++
                  (List.range (idx + 1)).flatMap fV)))) := by
        unfold gapVStep; dsimp only
        simp only [cfg, firstFrame_delimit, afterFrame_delimit, hne, hff,
          Bool.false_eq_true, ite_false, afterFrame_frameBank]
        by_cases hend : idx % R = R - 1
        · have hem : (List.replicate (R - 1 - idx % R) true).isEmpty = true := by simp [hend]
          have hdm := Nat.div_add_mod idx R
          have hms : R * (idx / R + 1) = R * (idx / R) + R := by ring
          have hdiv' : (idx + 1) / R = idx / R + 1 := by
            rw [show idx + 1 = R * (idx / R + 1) by omega,
              Nat.mul_div_cancel_left _ (by omega : 0 < R)]
          have hmod' : (idx + 1) % R = 0 := by
            rw [show idx + 1 = R * (idx / R + 1) by omega, Nat.mul_mod_right]
          have hchunk_eq : emitV3 (List.replicate (3 * (idx / R) * R) true)
              (List.replicate N true ++ List.replicate (3 * (idx % R)) true)
              (List.replicate N true ++ List.replicate N true) = fV idx := by
            simp only [fV, hend, hrowV_end]
          have hlt : unaryLt (delimit (List.replicate m true) ++
              (emitV3 (List.replicate (3 * (idx / R) * R) true)
                (List.replicate N true ++ List.replicate (3 * (idx % R)) true)
                (List.replicate N true ++ List.replicate N true) ++
                List.replicate (3 * R) true ++ List.replicate (R - 1) true ++
                [true, true, true, true])) = false :=
            unaryLt_le_false _ _ (by
              simp only [emitV3, mkGap, List.length_append, List.length_replicate, List.length_cons,
                List.length_nil, m, N]
              have : 3 * (idx / R) * R ≤ 3 * n * R := by nlinarith
              nlinarith)
          simp only [hem, ite_true]
          rw [ite_eq_right_iff.2 (fun h => by rw [hlt] at h; exact absurd h (by decide))]
          rw [hchunk_eq, hdiv', hmod', Nat.sub_zero, mul_zero, List.replicate_zero,
            List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.replicate_add]
          congr 3; congr 1; congr 1; ring
        · have hltR : idx % R + 1 < R := by omega
          have hne' : (List.replicate (R - 1 - idx % R) true).isEmpty = false := by
            rw [show R - 1 - idx % R = (R - 2 - idx % R) + 1 by omega, List.replicate_succ]; rfl
          have hdm := Nat.div_add_mod idx R
          have hdiv' : (idx + 1) / R = idx / R := by
            rw [show idx + 1 = R * (idx / R) + (idx % R + 1) by omega,
              Nat.mul_add_div (by omega : 0 < R), Nat.div_eq_of_lt hltR, add_zero]
          have hmod' : (idx + 1) % R = idx % R + 1 := by
            rw [show idx + 1 = R * (idx / R) + (idx % R + 1) by omega,
              Nat.mul_add_mod, Nat.mod_eq_of_lt hltR]
          have hchunk_eq : emitV3 (List.replicate (3 * (idx / R) * R) true ++
              List.replicate (3 * (idx % R)) true ++ [true, true, true])
              (List.replicate N true).tail.tail.tail
              (List.replicate N true ++ List.replicate N true) = fV idx := by
            simp only [fV, hrowV_lt hltR]
          have hlt : unaryLt (delimit (List.replicate m true) ++
              (emitV3 (List.replicate (3 * (idx / R) * R) true ++
                List.replicate (3 * (idx % R)) true ++ [true, true, true])
                (List.replicate N true).tail.tail.tail
                (List.replicate N true ++ List.replicate N true) ++
                List.replicate (3 * R) true ++ List.replicate (R - 1) true ++
                [true, true, true, true])) = false :=
            unaryLt_le_false _ _ (by
              have htl : (List.replicate N true).tail.tail.tail.length ≤ N := by
                have h1 : ∀ l : List Bool, l.tail.length ≤ l.length := fun l => by cases l <;> simp
                exact (h1 _).trans ((h1 _).trans ((h1 _).trans (by simp)))
              simp only [emitV3, mkGap, List.length_append, List.length_replicate, List.length_cons,
                List.length_nil, m, N] at htl ⊢
              have : 3 * (idx / R) * R + 3 * (idx % R) ≤ 3 * n * R := by nlinarith
              nlinarith)
          have hrtail : (List.replicate (R - 1 - idx % R) true).tail =
              List.replicate (R - 1 - (idx + 1) % R) true := by
            rw [hmod', show R - 1 - idx % R = (R - 1 - (idx % R + 1)) + 1 by omega,
              List.replicate_succ]; rfl
          have hr3 : [true, true, true] ++ List.replicate (3 * (idx % R)) true =
              List.replicate (3 * ((idx + 1) % R)) true := by
            rw [hmod', show [true, true, true] = List.replicate 3 true from rfl,
              ← List.replicate_add]; congr 1; ring
          simp only [hne', Bool.false_eq_true, ite_false]
          rw [ite_eq_right_iff.2 (fun h => by rw [hlt] at h; exact absurd h (by decide))]
          rw [hchunk_eq, hdiv', hrtail, hr3,
            List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [hstep, ih (idx + 1) (by omega), show idx + 1 + k = idx + (k + 1) by omega]
  have hfix : ∀ x, gapVStep (delimit [] ++ x) = delimit [] ++ x := fun x => by simp [gapVStep]
  have h0 := hrun (n * R) 0 (by omega)
  simp only [Nat.zero_div, Nat.zero_mod, mul_zero, zero_mul, Nat.sub_zero, List.replicate_zero,
    List.range_zero, List.flatMap_nil, zero_add] at h0
  have hle : n * R ≤ 3 * (delimit (frameBank (List.replicate m true) (List.replicate (
    n * R) true)) ++
      (delimit cfg ++ (delimit [] ++ (delimit (List.replicate (R - 1) true) ++
        (delimit [] ++ []))))).length + 1 := by
    have hfb : (frameBank (List.replicate m true) (List.replicate (n * R) true)).length =
        n * R * (2 * m + 1) := by
      rw [frameBank_replicate, List.length_flatMap, List.map_replicate, List.sum_replicate,
        smul_eq_mul, length_delimit, List.length_replicate]
    rw [List.length_append, length_delimit, hfb]; nlinarith
  have hinit_eq : gapVInit (delimit (List.replicate n true) ++ (delimit (List.replicate R true) ++
      List.replicate N true)) =
      delimit (frameBank (List.replicate m true) (List.replicate (n * R) true)) ++
        (delimit cfg ++ (delimit [] ++ (delimit (List.replicate (R - 1) true) ++
          (delimit [] ++ [])))) := by
    simp only [gapVInit, firstFrame_delimit, afterFrame_delimit, expand_mul, hu3R, huRm1, hmU, cfg]
  simp only [gapVEnc, show List.replicate (3 * n * R) true = List.replicate N true from rfl,
    hinit_eq]
  rw [iterate_of_ge (m := n * R) (by rw [h0]; exact hfix _) hle, h0]
  simp only [afterFrame_delimit, triplesV, List.flatMap_assoc]
  rw [← range_flatMap_mul n R]
  refine List.flatMap_congr fun w _ => List.flatMap_congr fun r hr => ?_
  have hrlt : r < R := List.mem_range.1 hr
  have hdv : (w * R + r) / R = w := by
    rw [mul_comm, Nat.mul_add_div (by omega : 0 < R), Nat.div_eq_of_lt hrlt, add_zero]
  have hmd : (w * R + r) % R = r := Nat.mul_add_mod_of_lt hrlt
  simp only [fV, hdv, hmd, rowV]

-- Piece 3: gapStream for triplesW0 n R
private def emitW3 (base u3NR : List Bool) : List Bool :=
  mkGap (true :: base) [true] u3NR.tail.tail ++
  mkGap base [true, true] u3NR.tail ++
  mkGap base [true] (true :: u3NR)

private theorem polyEmitW3 {fb fu : List Bool → List Bool}
    (hb : IsPolyTime fb) (hu : IsPolyTime fu) :
    IsPolyTime (fun x => emitW3 (fb x) (fu x)) :=
  polyAppend (polyAppend
    (polyMkGap (polyAppend (polyConst [true]) hb) (polyConst [true])
      ((hu.comp polyTail).comp polyTail))
    (polyMkGap hb (polyConst [true, true]) (hu.comp polyTail)))
    (polyMkGap hb (polyConst [true]) (polyAppend (polyConst [true]) hu))

private def gapW0Step (s : List Bool) : List Bool :=
  let bank := firstFrame s
  let r1 := afterFrame s
  let cfg := firstFrame r1
  let r2 := afterFrame r1
  let w3R := firstFrame r2
  let acc := afterFrame r2
  let u3NR := firstFrame cfg
  let u3R := afterFrame cfg
  let chunk := emitW3 (u3NR ++ u3NR ++ w3R) u3NR
  if bank.isEmpty then s
  else if unaryLt (delimit (firstFrame bank) ++ (chunk ++ u3R ++ [true, true, true, true])) then s
  else delimit (afterFrame bank) ++ (delimit cfg ++ (delimit (w3R ++ u3R) ++ (acc ++ chunk)))

private theorem isPolyTime_gapW0Step : IsPolyTime gapW0Step := by
  have hbank := polyFirstFrame
  have hr1 := polyAfterFrame
  have hcfg := hr1.comp polyFirstFrame
  have hr2 := hr1.comp polyAfterFrame
  have hw3R := hr2.comp polyFirstFrame
  have hacc := hr2.comp polyAfterFrame
  have hu3NR := hcfg.comp polyFirstFrame
  have hu3R := hcfg.comp polyAfterFrame
  have hchunk := polyEmitW3 (polyAppend (polyAppend hu3NR hu3NR) hw3R) hu3NR
  have hlt := (polyPack (hbank.comp polyFirstFrame)
    (polyAppend (polyAppend hchunk hu3R) (polyConst [true, true, true, true]))).comp
    isPolyTime_unaryLt
  have hbody := polyPack (hbank.comp polyAfterFrame)
    (polyPack hcfg (polyPack (polyAppend hw3R hu3R) (polyAppend hacc hchunk)))
  exact polyIte (hbank.comp polyIsEmpty) polyId (polyIte hlt polyId hbody)

private theorem gapW0Step_len (s : List Bool) : (gapW0Step s).length ≤ s.length := by
  unfold gapW0Step; dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · exact le_rfl
  · have hle := unaryLt_false_le _ _ (Bool.eq_false_iff.2 h2)
    have hf1 := length_frames s
    have hf2 := length_frames (afterFrame s)
    have hf3 := length_frames (afterFrame (afterFrame s))
    have hfb := length_frames (firstFrame s)
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil] at hle ⊢
    omega

private def gapW0Init (s : List Bool) : List Bool :=
  let uN := firstFrame s
  let r1 := afterFrame s
  let u3R := firstFrame r1
  let u3NR := afterFrame r1
  let cfg := delimit u3NR ++ u3R
  let mU := expandBlock (delimit (List.replicate 13 true) ++ u3NR) ++ u3R ++ List.replicate 16 true
  delimit (frameBank mU uN) ++ (delimit cfg ++ (delimit [] ++ []))

private def gapW0Enc (s : List Bool) : List Bool :=
  afterFrame (afterFrame (afterFrame (gapW0Step^[3 * (gapW0Init s).length + 1] (gapW0Init s))))

private theorem isPolyTime_gapW0Enc : IsPolyTime gapW0Enc := by
  have huN := polyFirstFrame
  have hr1 := polyAfterFrame
  have hu3R := hr1.comp polyFirstFrame
  have hu3NR := hr1.comp polyAfterFrame
  have hcfg := polyPack hu3NR hu3R
  have hmU := polyAppend (polyAppend
    ((polyPack (polyConst (List.replicate 13 true)) hu3NR).comp isPolyTime_expandBlock) hu3R)
    (polyConst (List.replicate 16 true))
  have hinit : IsPolyTime gapW0Init := by
    unfold gapW0Init
    exact polyPack (isPolyTime_frameBank hmU huN)
      (polyPack hcfg (polyConst (delimit [] ++ [])))
  have h1 := polyBankRun hinit isPolyTime_gapW0Step gapW0Step_len
  have hres := ((h1.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  dsimp only [Function.comp_def] at hres
  exact hres

private theorem emitW3_eq_tripleW {n R w r : ℕ} (hn : 3 ≤ n) (hR : 2 ≤ R) :
    emitW3 (List.replicate (6 * n * R + 3 * (w * R + r)) true) (List.replicate (3 * n * R) true) =
      ((List.range 3).map (tripleW n R w r)).flatMap gapTriple := by
  have hN : 3 ≤ 3 * n * R := by nlinarith
  have ht1 : (List.replicate (3 * n * R) true).tail = List.replicate (3 * n * R - 1) true := by
    rw [show 3 * n * R = (3 * n * R - 1) + 1 by omega, List.replicate_succ]; rfl
  have ht2 : (List.replicate (3 * n * R) true).tail.tail = List.replicate (3 * n * R - 2) true := by
    rw [ht1, show 3 * n * R - 1 = (3 * n * R - 2) + 1 by omega, List.replicate_succ]; rfl
  have hr3 : List.range 3 = [0, 1, 2] := by decide
  unfold emitW3
  rw [ht2, ht1]
  simp only [hr3, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, mkGap, gapTriple, tripleW, other1, other2, idxP, idxD,
    ← List.replicate_succ, List.append_assoc]
  have h2 : 6 * n * R + 3 * (w * R + r) + 2 - (6 * n * R + 3 * (w * R + r) + 1) = 1 := by omega
  have h3 : 9 * n * R + 3 * (w * R + r) + 0 - (6 * n * R + 3 * (w * R + r) + 2) = 3 * n * R - 2 :=
    by
    have : 9 * n * R = 6 * n * R + 3 * n * R := by ring
    omega
  have h4 : 6 * n * R + 3 * (w * R + r) + 2 - (6 * n * R + 3 * (w * R + r) + 0) = 2 := by omega
  have h5 : 9 * n * R + 3 * (w * R + r) + 1 - (6 * n * R + 3 * (w * R + r) + 2) = 3 * n * R - 1 :=
    by
    have : 9 * n * R = 6 * n * R + 3 * n * R := by ring
    omega
  have h6 : 6 * n * R + 3 * (w * R + r) + 1 - (6 * n * R + 3 * (w * R + r) + 0) = 1 := by omega
  have h7 : 9 * n * R + 3 * (w * R + r) + 2 - (6 * n * R + 3 * (w * R + r) + 1) = 3 * n * R + 1 :=
    by
    have : 9 * n * R = 6 * n * R + 3 * n * R := by ring
    omega
  rw [h2, h3, h4, h5, h6, h7]; rfl

private theorem gapW0Enc_spec {n R : ℕ} (hn : 3 ≤ n) (hR : 2 ≤ R) :
    gapW0Enc (delimit (List.replicate n true) ++ (delimit (List.replicate (3 * R) true) ++
      List.replicate (3 * n * R) true)) = (triplesW0 n R).flatMap gapTriple := by
  let N := 3 * n * R
  let cfg := delimit (List.replicate N true) ++ List.replicate (3 * R) true
  let m := 13 * N + 3 * R + 16
  have hmU : expandBlock (delimit (List.replicate 13 true) ++ List.replicate N true) ++
      List.replicate (3 * R) true ++ List.replicate 16 true = List.replicate m true := by
    rw [expand_mul, ← List.replicate_add, ← List.replicate_add]
  let fW (w : ℕ) : List Bool := ((List.range 3).map (tripleW n R w 0)).flatMap gapTriple
  have hrun : ∀ k w, k + w ≤ n →
      gapW0Step^[k] (delimit (frameBank (List.replicate m true) (List.replicate k true)) ++
        (delimit cfg ++ (delimit (List.replicate (3 * w * R) true) ++ (List.range w).flatMap fW))) =
      delimit [] ++ (delimit cfg ++ (delimit (List.replicate (3 * (w + k) * R) true) ++
        (List.range (w + k)).flatMap fW)) := by
    intro k; induction k with
    | zero => intro w _; rw [frameBank_replicate]; simp
    | succ k ih =>
      intro w hkw
      rw [Function.iterate_succ_apply]
      have hne : (frameBank (List.replicate m true) (List.replicate (k + 1) true)).isEmpty =
        false := by
        rw [frameBank_replicate,
          show List.replicate (k + 1) true = true :: List.replicate k true from List.replicate_succ,
          List.flatMap_cons]
        cases List.replicate m true <;> simp [delimit]
      have hff : firstFrame (frameBank (List.replicate m true) (List.replicate (k + 1) true)) =
          List.replicate m true := by
        rw [frameBank_replicate,
          show List.replicate (k + 1) true = true :: List.replicate k true from List.replicate_succ,
          List.flatMap_cons, firstFrame_delimit]
      have hbase : List.replicate N true ++ List.replicate N true ++ List.replicate (
        3 * w * R) true =
          List.replicate (6 * n * R + 3 * (w * R + 0)) true := by
        rw [← List.replicate_add, ← List.replicate_add]; congr 1; dsimp only [N]; ring
      have hchunk : emitW3 (List.replicate N true ++ List.replicate N true ++
          List.replicate (3 * w * R) true) (List.replicate N true) = fW w := by
        rw [hbase]; exact emitW3_eq_tripleW hn hR
      have hlt : unaryLt (delimit (List.replicate m true) ++
          (emitW3 (List.replicate N true ++ List.replicate N true ++ List.replicate (
            3 * w * R) true)
            (List.replicate N true) ++ List.replicate (3 * R) true ++
            [true, true, true, true])) = false :=
        unaryLt_le_false _ _ (by
          have htl : (List.replicate N true).tail.length ≤ N ∧
              (List.replicate N true).tail.tail.length ≤ N := by
            have h1 : ∀ l : List Bool, l.tail.length ≤ l.length := fun l => by cases l <;> simp
            exact ⟨(h1 _).trans (by simp), (h1 _).trans ((h1 _).trans (by simp))⟩
          simp only [emitW3, mkGap, List.length_append, List.length_replicate, List.length_cons,
            List.length_nil, m, N] at htl ⊢
          have : 3 * w * R ≤ 3 * n * R := by nlinarith
          nlinarith)
      have hstep : gapW0Step (delimit (frameBank (List.replicate m true)
            (List.replicate (k + 1) true)) ++
          (delimit cfg ++ (delimit (List.replicate (3 * w * R) true) ++
            (List.range w).flatMap fW))) =
          delimit (frameBank (List.replicate m true) (List.replicate k true)) ++
            (delimit cfg ++ (delimit (List.replicate (3 * (w + 1) * R) true) ++
              (List.range (w + 1)).flatMap fW)) := by
        unfold gapW0Step; dsimp only
        simp only [cfg, firstFrame_delimit, afterFrame_delimit, hne, hff,
          Bool.false_eq_true, ite_false, afterFrame_frameBank]
        rw [ite_eq_right_iff.2 (fun h => by rw [hlt] at h; exact absurd h (by decide)),
          hchunk, ← List.replicate_add, List.range_succ, List.flatMap_append,
            List.flatMap_singleton]
        congr 3; congr 1; congr 1; ring
      rw [hstep, ih (w + 1) (by omega), show w + 1 + k = w + (k + 1) by omega]
  have hfix : ∀ x, gapW0Step (delimit [] ++ x) = delimit [] ++ x := fun x => by simp [gapW0Step]
  have h0 := hrun n 0 (by omega)
  simp only [mul_zero, zero_mul, List.replicate_zero, List.range_zero, List.flatMap_nil,
    zero_add] at h0
  have hle : n ≤ 3 * (delimit (frameBank (List.replicate m true) (List.replicate n true)) ++
      (delimit cfg ++ (delimit [] ++ []))).length + 1 := by
    have hfb : (frameBank (List.replicate m true) (List.replicate n true)).length = n * (
      2 * m + 1) := by
      rw [frameBank_replicate, List.length_flatMap, List.map_replicate, List.sum_replicate,
        smul_eq_mul, length_delimit, List.length_replicate]
    rw [List.length_append, length_delimit, hfb]; nlinarith
  have hinit_eq : gapW0Init (delimit (List.replicate n true) ++
      (delimit (List.replicate (3 * R) true) ++ List.replicate N true)) =
      delimit (frameBank (List.replicate m true) (List.replicate n true)) ++
        (delimit cfg ++ (delimit [] ++ [])) := by
    simp only [gapW0Init, firstFrame_delimit, afterFrame_delimit, hmU, cfg]
  simp only [gapW0Enc, show List.replicate (3 * n * R) true = List.replicate N true from rfl,
    hinit_eq]
  rw [iterate_of_ge (m := n) (by rw [h0]; exact hfix _) hle, h0]
  simp only [afterFrame_delimit, triplesW0, List.flatMap_assoc, fW]

-- Piece 4: gapStream for es.zipIdx.flatMap (fun p => triplesForEdge n R p.2 p.1)
private def emitEu3 (base uRem : List Bool) : List Bool :=
  let t4 := uRem.tail.tail.tail.tail
  let t3 := uRem.tail.tail.tail
  mkGap (true :: base) [true] t4 ++ mkGap base [true, true] t4 ++ mkGap base [true] t3

private def emitEv3 (base uRem : List Bool) : List Bool :=
  let t3 := uRem.tail.tail.tail
  let t2 := uRem.tail.tail
  mkGap (true :: base) [true] t3 ++ mkGap base [true, true] t3 ++ mkGap base [true] t2

private theorem polyEmitEu3 {fb fr : List Bool → List Bool}
    (hb : IsPolyTime fb) (hr : IsPolyTime fr) :
    IsPolyTime (fun x => emitEu3 (fb x) (fr x)) := by
  have ht3 := ((hr.comp polyTail).comp polyTail).comp polyTail
  have ht4 := ht3.comp polyTail
  exact polyAppend (polyAppend (polyMkGap (polyAppend (polyConst [true]) hb)
    (polyConst [true]) ht4) (polyMkGap hb (polyConst [true, true]) ht4))
    (polyMkGap hb (polyConst [true]) ht3)

private theorem polyEmitEv3 {fb fr : List Bool → List Bool}
    (hb : IsPolyTime fb) (hr : IsPolyTime fr) :
    IsPolyTime (fun x => emitEv3 (fb x) (fr x)) := by
  have ht2 := (hr.comp polyTail).comp polyTail
  have ht3 := ht2.comp polyTail
  exact polyAppend (polyAppend (polyMkGap (polyAppend (polyConst [true]) hb)
    (polyConst [true]) ht3) (polyMkGap hb (polyConst [true, true]) ht3))
    (polyMkGap hb (polyConst [true]) ht2)

private def emitE0One (base diff3R remHi3R : List Bool) (cLo cHi : ℕ) : List Bool :=
  let i0 := List.replicate cLo true ++ base
  let d1 := List.replicate (2 + cHi - cLo) true ++ diff3R.tail.tail
  let d2 := match cHi with
    | 0 => remHi3R.tail.tail.tail
    | 1 => remHi3R.tail.tail.tail.tail
    | _ => remHi3R.tail.tail.tail.tail.tail
  mkGap i0 d1 d2

private theorem polyEmitE0One {fb fd fr : List Bool → List Bool}
    (hb : IsPolyTime fb) (hd : IsPolyTime fd) (hr : IsPolyTime fr) (cLo cHi : ℕ) :
    IsPolyTime (fun x => emitE0One (fb x) (fd x) (fr x) cLo cHi) := by
  have hi := polyAppend (polyConst (List.replicate cLo true)) hb
  have hd1 := polyAppend (polyConst (List.replicate (2 + cHi - cLo) true))
    ((hd.comp polyTail).comp polyTail)
  have ht3 := ((hr.comp polyTail).comp polyTail).comp polyTail
  have hd2 : IsPolyTime (fun x => match cHi with
      | 0 => (fr x).tail.tail.tail
      | 1 => (fr x).tail.tail.tail.tail
      | _ => (fr x).tail.tail.tail.tail.tail) := by
    cases cHi with
    | zero => exact ht3
    | succ c' =>
      cases c' with
      | zero => exact ht3.comp polyTail
      | succ _ => exact (ht3.comp polyTail).comp polyTail
  exact polyMkGap hi hd1 hd2

private def emitE06 (uN u3R u3NR eIdx3 uU uV : List Bool) : List Bool :=
  let lt := unaryLt (delimit uU ++ uV)
  let uLo := if lt then uU else uV
  let uHi := if lt then uV else uU
  let uDiff := unarySub (delimit uHi ++ uLo)
  let uRemHi := unarySub (delimit uN ++ uHi)
  let lo3R := expandBlock (delimit u3R ++ uLo)
  let diff3R := expandBlock (delimit u3R ++ uDiff)
  let remHi3R := expandBlock (delimit u3R ++ uRemHi)
  let base := u3NR ++ u3NR ++ u3NR ++ lo3R ++ ([true, true, true] ++ eIdx3)
  if lt then
    emitE0One base diff3R remHi3R 0 1 ++ emitE0One base diff3R remHi3R 0 2 ++
    emitE0One base diff3R remHi3R 1 0 ++ emitE0One base diff3R remHi3R 1 2 ++
    emitE0One base diff3R remHi3R 2 0 ++ emitE0One base diff3R remHi3R 2 1
  else
    emitE0One base diff3R remHi3R 1 0 ++ emitE0One base diff3R remHi3R 2 0 ++
    emitE0One base diff3R remHi3R 0 1 ++ emitE0One base diff3R remHi3R 2 1 ++
    emitE0One base diff3R remHi3R 0 2 ++ emitE0One base diff3R remHi3R 1 2

private theorem polyEmitE06 {fN f3R f3NR fe fu fv : List Bool → List Bool}
    (hN : IsPolyTime fN) (h3R : IsPolyTime f3R) (h3NR : IsPolyTime f3NR)
    (he : IsPolyTime fe) (hu : IsPolyTime fu) (hv : IsPolyTime fv) :
    IsPolyTime (fun x => emitE06 (fN x) (f3R x) (f3NR x) (fe x) (fu x) (fv x)) := by
  have hlt := (polyPack hu hv).comp isPolyTime_unaryLt
  have hlo := polyIte hlt hu hv
  have hhi := polyIte hlt hv hu
  have hdiff := (polyPack hhi hlo).comp isPolyTime_unarySub
  have hrem := (polyPack hN hhi).comp isPolyTime_unarySub
  have hlo3 := (polyPack h3R hlo).comp isPolyTime_expandBlock
  have hdiff3 := (polyPack h3R hdiff).comp isPolyTime_expandBlock
  have hrem3 := (polyPack h3R hrem).comp isPolyTime_expandBlock
  have hbase := polyAppend (polyAppend (polyAppend (polyAppend h3NR h3NR) h3NR) hlo3)
    (polyAppend (polyConst [true, true, true]) he)
  have h1 := polyEmitE0One hbase hdiff3 hrem3
  exact polyIte hlt
    (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend (h1 0 1) (h1 0 2)) (h1 1 0))
      (h1 1 2)) (h1 2 0)) (h1 2 1))
    (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend (h1 1 0) (h1 2 0)) (h1 0 1))
      (h1 2 1)) (h1 0 2)) (h1 1 2))

private def gapEStep (s : List Bool) : List Bool :=
  let bank := firstFrame s
  let r1 := afterFrame s
  let cfg := firstFrame r1
  let r2 := afterFrame r1
  let edges := firstFrame r2
  let r3 := afterFrame r2
  let eIdx3 := firstFrame r3
  let r4 := afterFrame r3
  let uW := firstFrame r4
  let r5 := afterFrame r4
  let remW := firstFrame r5
  let acc := afterFrame r5
  let uN := firstFrame cfg
  let c1 := afterFrame cfg
  let u3R := firstFrame c1
  let u3NR := afterFrame c1
  let curEdge := firstFrame edges
  let uU := firstFrame curEdge
  let uV := afterFrame curEdge
  let w3R := expandBlock (delimit u3R ++ uW)
  let remW3R := expandBlock (delimit u3R ++ remW)
  let base := u3NR ++ u3NR ++ w3R ++ ([true, true, true] ++ eIdx3)
  let uRem := u3NR ++ u3R ++ remW3R
  let vChunk :=
    if unaryEq (delimit uW ++ uU) then emitEu3 base uRem
    else if unaryEq (delimit uW ++ uV) then emitEv3 base uRem
    else emitW3 base u3NR
  let chunk :=
    if remW.isEmpty then vChunk ++ emitE06 uN u3R u3NR eIdx3 uU uV else vChunk
  let nextEdges := if remW.isEmpty then afterFrame edges else edges
  let nextEIdx3 := if remW.isEmpty then [true, true, true] ++ eIdx3 else eIdx3
  let nextUW := if remW.isEmpty then [] else true :: uW
  let nextRemW := if remW.isEmpty then uN.tail else remW.tail
  if bank.isEmpty then s
  else if unaryLt (delimit (firstFrame bank) ++ (chunk ++ uN ++ [true, true, true, true, true,
    true]))
    then s
  else delimit (afterFrame bank) ++ (delimit cfg ++ (delimit nextEdges ++
    (delimit nextEIdx3 ++ (delimit nextUW ++ (delimit nextRemW ++ (acc ++ chunk))))))

private theorem isPolyTime_gapEStep : IsPolyTime gapEStep := by
  have hbank := polyFirstFrame
  have hr1 := polyAfterFrame
  have hcfg := hr1.comp polyFirstFrame
  have hr2 := hr1.comp polyAfterFrame
  have hedges := hr2.comp polyFirstFrame
  have hr3 := hr2.comp polyAfterFrame
  have heIdx3 := hr3.comp polyFirstFrame
  have hr4 := hr3.comp polyAfterFrame
  have huW := hr4.comp polyFirstFrame
  have hr5 := hr4.comp polyAfterFrame
  have hremW := hr5.comp polyFirstFrame
  have hacc := hr5.comp polyAfterFrame
  have huN := hcfg.comp polyFirstFrame
  have hc1 := hcfg.comp polyAfterFrame
  have hu3R := hc1.comp polyFirstFrame
  have hu3NR := hc1.comp polyAfterFrame
  have hcurE := hedges.comp polyFirstFrame
  have huU := hcurE.comp polyFirstFrame
  have huV := hcurE.comp polyAfterFrame
  have hw3R := (polyPack hu3R huW).comp isPolyTime_expandBlock
  have hremW3R := (polyPack hu3R hremW).comp isPolyTime_expandBlock
  have hbase := polyAppend (polyAppend (polyAppend hu3NR hu3NR) hw3R)
    (polyAppend (polyConst [true, true, true]) heIdx3)
  have huRem := polyAppend (polyAppend hu3NR hu3R) hremW3R
  have hvChunk := polyIte ((polyPack huW huU).comp isPolyTime_unaryEq) (polyEmitEu3 hbase huRem)
    (polyIte ((polyPack huW huV).comp isPolyTime_unaryEq) (polyEmitEv3 hbase huRem)
      (polyEmitW3 hbase hu3NR))
  have hremE := hremW.comp polyIsEmpty
  have hchunk := polyIte hremE
    (polyAppend hvChunk (polyEmitE06 huN hu3R hu3NR heIdx3 huU huV)) hvChunk
  have hne := polyIte hremE (hedges.comp polyAfterFrame) hedges
  have hni := polyIte hremE (polyAppend (polyConst [true, true, true]) heIdx3) heIdx3
  have hnw := polyIte hremE (polyConst []) (polyAppend (polyConst [true]) huW)
  have hnr := polyIte hremE (huN.comp polyTail) (hremW.comp polyTail)
  have hlt := (polyPack (hbank.comp polyFirstFrame)
    (polyAppend (polyAppend hchunk huN) (polyConst (List.replicate 6 true)))).comp
    isPolyTime_unaryLt
  have hbody := polyPack (hbank.comp polyAfterFrame) (polyPack hcfg (polyPack hne
    (polyPack hni (polyPack hnw (polyPack hnr (polyAppend hacc hchunk))))))
  exact polyIte (hbank.comp polyIsEmpty) polyId (polyIte hlt polyId hbody)

private theorem gapEStep_len (s : List Bool) : (gapEStep s).length ≤ s.length := by
  unfold gapEStep
  apply len_guard_ite
  intro hle
  have hf1 := length_frames s
  have hf2 := length_frames (afterFrame s)
  have hf3 := length_frames (afterFrame (afterFrame s))
  have hf4 := length_frames (afterFrame (afterFrame (afterFrame s)))
  have hf5 := length_frames (afterFrame (afterFrame (afterFrame (afterFrame s))))
  have hf6 := length_frames (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame s)))))
  have hfb := length_frames (firstFrame s)
  have hta : (afterFrame (firstFrame (afterFrame (afterFrame s)))).length ≤
      (firstFrame (afterFrame (afterFrame s))).length := length_afterFrame_le _
  have htN : (firstFrame (firstFrame (afterFrame s))).tail.length ≤
      (firstFrame (firstFrame (afterFrame s))).length := by
    cases firstFrame (firstFrame (afterFrame s)) <;> simp
  have htR : (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (
    afterFrame s)))))).tail.length ≤
      (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame s)))))).length := by
    cases firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame s))))) <;> simp
  by_cases he : (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (
    afterFrame s)))))).isEmpty = true <;>
    simp only [he, Bool.false_eq_true, ite_true, ite_false, List.length_append, length_delimit,
      List.length_cons, List.length_nil] at hle ⊢ <;> omega

private def gapEInit (s : List Bool) : List Bool :=
  let uN := firstFrame s
  let r1 := afterFrame s
  let uM := firstFrame r1
  let r2 := afterFrame r1
  let u3R := firstFrame r2
  let r3 := afterFrame r2
  let u3NR := firstFrame r3
  let edges := afterFrame r3
  let uMN := expandBlock (delimit uM ++ uN)
  let cfg := delimit uN ++ (delimit u3R ++ u3NR)
  let mU := expandBlock (delimit (List.replicate 40 true) ++ u3NR) ++
    expandBlock (delimit (List.replicate 20 true) ++ u3R) ++ uN ++ List.replicate 40 true
  delimit (frameBank mU uMN) ++ (delimit cfg ++ (delimit edges ++
    (delimit [] ++ (delimit [] ++ (delimit uN.tail ++ [])))))

private def gapEEnc (s : List Bool) : List Bool :=
  afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame
    (gapEStep^[3 * (gapEInit s).length + 1] (gapEInit s)))))))

private theorem isPolyTime_gapEEnc : IsPolyTime gapEEnc := by
  have huN := polyFirstFrame
  have hr1 := polyAfterFrame
  have huM := hr1.comp polyFirstFrame
  have hr2 := hr1.comp polyAfterFrame
  have hu3R := hr2.comp polyFirstFrame
  have hr3 := hr2.comp polyAfterFrame
  have hu3NR := hr3.comp polyFirstFrame
  have hedges := hr3.comp polyAfterFrame
  have huMN := (polyPack huM huN).comp isPolyTime_expandBlock
  have hcfg := polyPack huN (polyPack hu3R hu3NR)
  have hmU := polyAppend (polyAppend (polyAppend
    ((polyPack (polyConst (List.replicate 40 true)) hu3NR).comp isPolyTime_expandBlock)
    ((polyPack (polyConst (List.replicate 20 true)) hu3R).comp isPolyTime_expandBlock)) huN)
    (polyConst (List.replicate 40 true))
  have hinit : IsPolyTime gapEInit := by
    unfold gapEInit
    exact polyPack (isPolyTime_frameBank hmU huMN)
      (polyPack hcfg (polyPack hedges (polyPack (polyConst [])
        (polyPack (polyConst []) (polyPack (huN.comp polyTail) (polyConst []))))))
  have h1 := polyBankRun hinit isPolyTime_gapEStep gapEStep_len
  have hres := (((((h1.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp
    polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  dsimp only [Function.comp_def] at hres
  exact hres

private theorem emitEu3_eq {n R eIdx u : ℕ} (hn : 3 ≤ n) (hR : 2 ≤ R) (hu : u < n)
    (hi : eIdx + 1 < R) :
    emitEu3 (List.replicate (6 * n * R + 3 * u * R + (3 + 3 * eIdx)) true)
      (List.replicate (3 * n * R + 3 * R + 3 * R * (n - 1 - u)) true) =
      ((List.range 3).map (tripleEu n R eIdx u)).flatMap gapTriple := by
  have hM : 3 * n * R + 3 * R + 3 * R * (n - 1 - u) = 6 * n * R - 3 * u * R := by
    have h1 : 3 * R * (n - 1 - u) + 3 * R + 3 * u * R = 3 * n * R := by
      have : (n - 1 - u) + 1 + u = n := by omega
      nlinarith
    have h2 : 3 * n * R + 3 * n * R = 6 * n * R := by ring
    omega
  have hge4 : 4 ≤ 6 * n * R - 3 * u * R := by nlinarith
  have ht3 : (List.replicate (6 * n * R - 3 * u * R) true).tail.tail.tail =
      List.replicate (6 * n * R - 3 * u * R - 3) true := by
    rw [show 6 * n * R - 3 * u * R = (6 * n * R - 3 * u * R - 3) + 1 + 1 + 1 by omega,
      List.replicate_succ, List.replicate_succ, List.replicate_succ]; rfl
  have ht4 : (List.replicate (6 * n * R - 3 * u * R) true).tail.tail.tail.tail =
      List.replicate (6 * n * R - 3 * u * R - 4) true := by
    rw [ht3, show 6 * n * R - 3 * u * R - 3 = (6 * n * R - 3 * u * R - 4) + 1 by omega,
      List.replicate_succ]; rfl
  have hr3 : List.range 3 = [0, 1, 2] := by decide
  rw [hM]; unfold emitEu3; dsimp only; rw [ht4, ht3]
  simp only [hr3, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, mkGap, gapTriple, tripleEu, other1, other2, idxP, idxT1,
    ← List.replicate_succ, List.append_assoc]
  have h12 : 12 * n * R = 6 * n * R + 6 * n * R := by ring
  have ha : 6 * n * R + 3 * (u * R + (eIdx + 1)) = 6 * n * R + 3 * u * R + (3 + 3 * eIdx) := by ring
  have hb : 12 * n * R + 3 * eIdx + 1 - (6 * n * R + 3 * (u * R + (eIdx + 1)) + 2) =
      6 * n * R - 3 * u * R - 4 := by omega
  have hc : 12 * n * R + 3 * eIdx + 1 - (6 * n * R + 3 * (u * R + (eIdx + 1)) + 1) =
      6 * n * R - 3 * u * R - 3 := by omega
  have hd : 6 * n * R + 3 * (u * R + (eIdx + 1)) + 2 -
      (6 * n * R + 3 * (u * R + (eIdx + 1)) + 1) = 1 := by omega
  have he : 6 * n * R + 3 * (u * R + (eIdx + 1)) + 2 -
      (6 * n * R + 3 * (u * R + (eIdx + 1)) + 0) = 2 := by omega
  have hf : 6 * n * R + 3 * (u * R + (eIdx + 1)) + 1 -
      (6 * n * R + 3 * (u * R + (eIdx + 1)) + 0) = 1 := by omega
  rw [hb, hc, hd, he, hf, ha]; rfl

private theorem emitEv3_eq {n R eIdx v : ℕ} (hn : 3 ≤ n) (hR : 2 ≤ R) (hv : v < n)
    (hi : eIdx + 1 < R) :
    emitEv3 (List.replicate (6 * n * R + 3 * v * R + (3 + 3 * eIdx)) true)
      (List.replicate (3 * n * R + 3 * R + 3 * R * (n - 1 - v)) true) =
      ((List.range 3).map (tripleEv n R eIdx v)).flatMap gapTriple := by
  have hM : 3 * n * R + 3 * R + 3 * R * (n - 1 - v) = 6 * n * R - 3 * v * R := by
    have h1 : 3 * R * (n - 1 - v) + 3 * R + 3 * v * R = 3 * n * R := by
      have : (n - 1 - v) + 1 + v = n := by omega
      nlinarith
    have h2 : 3 * n * R + 3 * n * R = 6 * n * R := by ring
    omega
  have hge3 : 3 ≤ 6 * n * R - 3 * v * R := by nlinarith
  have ht2 : (List.replicate (6 * n * R - 3 * v * R) true).tail.tail =
      List.replicate (6 * n * R - 3 * v * R - 2) true := by
    rw [show 6 * n * R - 3 * v * R = (6 * n * R - 3 * v * R - 2) + 1 + 1 by omega,
      List.replicate_succ, List.replicate_succ]; rfl
  have ht3 : (List.replicate (6 * n * R - 3 * v * R) true).tail.tail.tail =
      List.replicate (6 * n * R - 3 * v * R - 3) true := by
    rw [ht2, show 6 * n * R - 3 * v * R - 2 = (6 * n * R - 3 * v * R - 3) + 1 by omega,
      List.replicate_succ]; rfl
  have hr3 : List.range 3 = [0, 1, 2] := by decide
  rw [hM]; unfold emitEv3; dsimp only; rw [ht3, ht2]
  simp only [hr3, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, mkGap, gapTriple, tripleEv, other1, other2, idxP, idxT2,
    ← List.replicate_succ, List.append_assoc]
  have h12 : 12 * n * R = 6 * n * R + 6 * n * R := by ring
  have ha : 6 * n * R + 3 * (v * R + (eIdx + 1)) = 6 * n * R + 3 * v * R + (3 + 3 * eIdx) := by ring
  have hb : 12 * n * R + 3 * eIdx + 2 - (6 * n * R + 3 * (v * R + (eIdx + 1)) + 2) =
      6 * n * R - 3 * v * R - 3 := by omega
  have hc : 12 * n * R + 3 * eIdx + 2 - (6 * n * R + 3 * (v * R + (eIdx + 1)) + 1) =
      6 * n * R - 3 * v * R - 2 := by omega
  have hd : 6 * n * R + 3 * (v * R + (eIdx + 1)) + 2 -
      (6 * n * R + 3 * (v * R + (eIdx + 1)) + 1) = 1 := by omega
  have he : 6 * n * R + 3 * (v * R + (eIdx + 1)) + 2 -
      (6 * n * R + 3 * (v * R + (eIdx + 1)) + 0) = 2 := by omega
  have hf : 6 * n * R + 3 * (v * R + (eIdx + 1)) + 1 -
      (6 * n * R + 3 * (v * R + (eIdx + 1)) + 0) = 1 := by omega
  rw [hb, hc, hd, he, hf, ha]; rfl

private theorem emitE06_eq {n R eIdx u v : ℕ} (hR : 2 ≤ R) (hu : u < n) (hv : v < n)
    (huv : u ≠ v) :
    emitE06 (List.replicate n true) (List.replicate (3 * R) true) (List.replicate (3 * n * R) true)
      (List.replicate (3 * eIdx) true) (List.replicate u true) (List.replicate v true) =
      (distinctColorPairs.map fun p => tripleE0 n R eIdx u v p.1 p.2).flatMap gapTriple := by
  have hone : ∀ {lo hi : ℕ} (cLo cHi : ℕ), lo < hi → hi < n → cLo < 3 → cHi < 3 →
      emitE0One (List.replicate (9 * n * R + 3 * R * lo + (3 + 3 * eIdx)) true)
        (List.replicate (3 * R * (hi - lo)) true) (List.replicate (3 * R * (n - hi)) true) cLo cHi =
      gapTriple (idxD n R lo (eIdx + 1) cLo, idxD n R hi (eIdx + 1) cHi, idxT0 n R eIdx) := by
    intro lo hi cLo cHi hlh hhn hcLo hcHi
    have hdiff : 6 ≤ 3 * R * (hi - lo) :=
      (show 6 = 3 * 2 * 1 by norm_num).trans_le
        (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hR) (by omega))
    have hrem : 6 ≤ 3 * R * (n - hi) :=
      (show 6 = 3 * 2 * 1 by norm_num).trans_le
        (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hR) (by omega))
    have ht2 : (List.replicate (3 * R * (hi - lo)) true).tail.tail =
        List.replicate (3 * R * (hi - lo) - 2) true := by
      rw [show 3 * R * (hi - lo) = (3 * R * (hi - lo) - 2) + 1 + 1 by omega,
        List.replicate_succ, List.replicate_succ]; rfl
    have ht3 : (List.replicate (3 * R * (n - hi)) true).tail.tail.tail =
        List.replicate (3 * R * (n - hi) - 3) true := by
      rw [show 3 * R * (n - hi) = (3 * R * (n - hi) - 3) + 1 + 1 + 1 by omega,
        List.replicate_succ, List.replicate_succ, List.replicate_succ]; rfl
    have ht4 : (List.replicate (3 * R * (n - hi)) true).tail.tail.tail.tail =
        List.replicate (3 * R * (n - hi) - 4) true := by
      rw [ht3, show 3 * R * (n - hi) - 3 = (3 * R * (n - hi) - 4) + 1 by omega,
        List.replicate_succ]; rfl
    have ht5 : (List.replicate (3 * R * (n - hi)) true).tail.tail.tail.tail.tail =
        List.replicate (3 * R * (n - hi) - 5) true := by
      rw [ht4, show 3 * R * (n - hi) - 4 = (3 * R * (n - hi) - 5) + 1 by omega,
        List.replicate_succ]; rfl
    have hd2 : ∀ (k : ℕ), k < 3 → (match k with
        | 0 => (List.replicate (3 * R * (n - hi)) true).tail.tail.tail
        | 1 => (List.replicate (3 * R * (n - hi)) true).tail.tail.tail.tail
        | _ => (List.replicate (3 * R * (n - hi)) true).tail.tail.tail.tail.tail) =
        List.replicate (3 * R * (n - hi) - 3 - k) true := by
      intro k hk
      cases k with
      | zero => exact ht3
      | succ k' =>
        cases k' with
        | zero => exact ht4
        | succ k'' =>
          have h2 : k'' = 0 := by omega
          subst h2; exact ht5
    unfold emitE0One; dsimp only
    rw [hd2 cHi hcHi]
    simp only [mkGap, gapTriple, idxD, idxT0, ht2, ← List.replicate_add]
    have h1 : cLo + (9 * n * R + 3 * R * lo + (3 + 3 * eIdx)) =
        9 * n * R + 3 * (lo * R + (eIdx + 1)) + cLo := by ring
    have h2 : 2 + cHi - cLo + (3 * R * (hi - lo) - 2) =
        9 * n * R + 3 * (hi * R + (eIdx + 1)) + cHi -
          (9 * n * R + 3 * (lo * R + (eIdx + 1)) + cLo) := by
      have ha : 3 * (hi * R + (eIdx + 1)) = 3 * R * hi + 3 * eIdx + 3 := by ring
      have hb : 3 * (lo * R + (eIdx + 1)) = 3 * R * lo + 3 * eIdx + 3 := by ring
      have hc : 3 * R * (hi - lo) + 3 * R * lo = 3 * R * hi := by
        rw [← mul_add, Nat.sub_add_cancel hlh.le]
      omega
    have h3 : 3 * R * (n - hi) - 3 - cHi =
        12 * n * R + 3 * eIdx - (9 * n * R + 3 * (hi * R + (eIdx + 1)) + cHi) := by
      have ha : 3 * (hi * R + (eIdx + 1)) = 3 * R * hi + 3 * eIdx + 3 := by ring
      have hb : 12 * n * R = 9 * n * R + 3 * n * R := by ring
      have hc : 3 * R * (n - hi) + 3 * R * hi = 3 * n * R := by
        rw [← mul_add, Nat.sub_add_cancel hhn.le]; ring
      omega
    rw [h1, h2, h3]
  simp only [emitE06, unaryLt_delimit, distinctColorPairs, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, tripleE0]
  by_cases hlt : u < v
  · have hmin : ∀ cu cv, cu < 3 → cv < 3 →
        min (idxD n R u (eIdx + 1) cu) (idxD n R v (eIdx + 1) cv) = idxD n R u (eIdx + 1) cu ∧
        max (idxD n R u (eIdx + 1) cu) (idxD n R v (eIdx + 1) cv) = idxD n R v (eIdx + 1) cv := by
      intro cu cv hcu hcv
      have hle : idxD n R u (eIdx + 1) cu ≤ idxD n R v (eIdx + 1) cv := by
        simp only [idxD]; nlinarith
      exact ⟨min_eq_left hle, max_eq_right hle⟩
    simp only [hlt, decide_true, ite_true, unarySub_delimit, expand_mul,
      show [true, true, true] = List.replicate 3 true from rfl, ← List.replicate_add]
    have hb : 3 * n * R + 3 * n * R + 3 * n * R + 3 * R * u + (3 + 3 * eIdx) =
        9 * n * R + 3 * R * u + (3 + 3 * eIdx) := by ring
    rw [hb,
      (hmin 0 1 (by omega) (by omega)).1, (hmin 0 1 (by omega) (by omega)).2,
      (hmin 0 2 (by omega) (by omega)).1, (hmin 0 2 (by omega) (by omega)).2,
      (hmin 1 0 (by omega) (by omega)).1, (hmin 1 0 (by omega) (by omega)).2,
      (hmin 1 2 (by omega) (by omega)).1, (hmin 1 2 (by omega) (by omega)).2,
      (hmin 2 0 (by omega) (by omega)).1, (hmin 2 0 (by omega) (by omega)).2,
      (hmin 2 1 (by omega) (by omega)).1, (hmin 2 1 (by omega) (by omega)).2,
      hone 0 1 hlt hv (by omega) (by omega), hone 0 2 hlt hv (by omega) (by omega),
      hone 1 0 hlt hv (by omega) (by omega), hone 1 2 hlt hv (by omega) (by omega),
      hone 2 0 hlt hv (by omega) (by omega), hone 2 1 hlt hv (by omega) (by omega)]
    simp only [List.append_assoc]
  · have hgt : v < u := by omega
    have hmin : ∀ cu cv, cu < 3 → cv < 3 →
        min (idxD n R u (eIdx + 1) cu) (idxD n R v (eIdx + 1) cv) = idxD n R v (eIdx + 1) cv ∧
        max (idxD n R u (eIdx + 1) cu) (idxD n R v (eIdx + 1) cv) = idxD n R u (eIdx + 1) cu := by
      intro cu cv hcu hcv
      have hle : idxD n R v (eIdx + 1) cv ≤ idxD n R u (eIdx + 1) cu := by
        simp only [idxD]; nlinarith
      exact ⟨min_eq_right hle, max_eq_left hle⟩
    simp only [hlt, decide_false, Bool.false_eq_true, ite_false, unarySub_delimit, expand_mul,
      show [true, true, true] = List.replicate 3 true from rfl, ← List.replicate_add]
    have hb : 3 * n * R + 3 * n * R + 3 * n * R + 3 * R * v + (3 + 3 * eIdx) =
        9 * n * R + 3 * R * v + (3 + 3 * eIdx) := by ring
    rw [hb,
      (hmin 0 1 (by omega) (by omega)).1, (hmin 0 1 (by omega) (by omega)).2,
      (hmin 0 2 (by omega) (by omega)).1, (hmin 0 2 (by omega) (by omega)).2,
      (hmin 1 0 (by omega) (by omega)).1, (hmin 1 0 (by omega) (by omega)).2,
      (hmin 1 2 (by omega) (by omega)).1, (hmin 1 2 (by omega) (by omega)).2,
      (hmin 2 0 (by omega) (by omega)).1, (hmin 2 0 (by omega) (by omega)).2,
      (hmin 2 1 (by omega) (by omega)).1, (hmin 2 1 (by omega) (by omega)).2,
      hone 1 0 hgt hu (by omega) (by omega), hone 2 0 hgt hu (by omega) (by omega),
      hone 0 1 hgt hu (by omega) (by omega), hone 2 1 hgt hu (by omega) (by omega),
      hone 0 2 hgt hu (by omega) (by omega), hone 1 2 hgt hu (by omega) (by omega)]
    simp only [List.append_assoc]

private theorem gapEEnc_one_edge {n R : ℕ} (hn : 3 ≤ n) (hR : 2 ≤ R)
    (k : ℕ) (e : ℕ × ℕ) (rest : List (ℕ × ℕ)) (eIdx : ℕ) (acc : List Bool)
    (hu : e.1 < n) (hv : e.2 < n) (huv : e.1 ≠ e.2) (hi : eIdx + 1 < R) :
    let N := 3 * n * R
    let cfg := delimit (List.replicate n true) ++
      (delimit (List.replicate (3 * R) true) ++ List.replicate N true)
    let m := 40 * N + 20 * (3 * R) + n + 40
    gapEStep^[n] (delimit (frameBank (List.replicate m true) (List.replicate (n + k) true)) ++
      (delimit cfg ++ (delimit (encEdges (e :: rest)) ++ (delimit (List.replicate (
        3 * eIdx) true) ++
        (delimit [] ++ (delimit (List.replicate (n - 1) true) ++ acc)))))) =
    delimit (frameBank (List.replicate m true) (List.replicate k true)) ++
      (delimit cfg ++ (delimit (encEdges rest) ++ (delimit (List.replicate (3 * (eIdx + 1)) true) ++
        (delimit [] ++ (delimit (List.replicate (n - 1) true) ++
          (acc ++ (triplesForEdge n R eIdx e).flatMap gapTriple)))))) := by
  let N := 3 * n * R
  let cfg := delimit (List.replicate n true) ++
    (delimit (List.replicate (3 * R) true) ++ List.replicate N true)
  let m := 40 * N + 20 * (3 * R) + n + 40
  dsimp only
  have hNtail : (List.replicate n true).tail = List.replicate (n - 1) true := by
    rw [show n = (n - 1) + 1 by omega, List.replicate_succ]; rfl
  have hgap_bd : ∀ {t : ℕ × ℕ × ℕ}, t.1 ≤ t.2.1 → t.2.1 ≤ t.2.2 → t.2.2 ≤ 12 * n * R + 3 * R →
      (gapTriple t).length ≤ 12 * n * R + 3 * R + 3 := by
    intro t h1 h2 h3
    simp only [gapTriple, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil]
    omega
  let vList (w : ℕ) : List (ℕ × ℕ × ℕ) :=
    if w = e.1 then (List.range 3).map (tripleEu n R eIdx e.1)
    else if w = e.2 then (List.range 3).map (tripleEv n R eIdx e.2)
    else (List.range 3).map (tripleW n R w (eIdx + 1))
  let vRow (w : ℕ) : List Bool := (vList w).flatMap gapTriple
  have hvRow_bd : ∀ {w : ℕ}, w < n → (vRow w).length ≤ 3 * (12 * n * R + 3 * R + 3) := by
    intro w hw
    have hlen3 : (vList w).length = 3 := by dsimp only [vList]; split_ifs <;> simp
    have hltw : ∀ t ∈ vList w, (gapTriple t).length ≤ 12 * n * R + 3 * R + 3 := by
      intro t ht
      dsimp only [vList] at ht
      split_ifs at ht with hwu hwv <;>
        simp only [List.mem_map, List.mem_range] at ht <;>
        obtain ⟨c, hc, rfl⟩ := ht
      · apply hgap_bd <;> simp only [tripleEu, idxP, idxT1] <;>
          have ho := (show other1 c < other2 c ∧ other2 c < 3 by
            match c, hc with | 0, _ => decide | 1, _ => decide | 2, _ => decide) <;>
          nlinarith
      · apply hgap_bd <;> simp only [tripleEv, idxP, idxT2] <;>
          have ho := (show other1 c < other2 c ∧ other2 c < 3 by
            match c, hc with | 0, _ => decide | 1, _ => decide | 2, _ => decide) <;>
          nlinarith
      · apply hgap_bd <;> simp only [tripleW, idxP, idxD] <;>
          have ho := (show other1 c < other2 c ∧ other2 c < 3 by
            match c, hc with | 0, _ => decide | 1, _ => decide | 2, _ => decide) <;>
          nlinarith
    dsimp only [vRow]
    rw [List.length_flatMap]
    calc ((vList w).map (fun t => (gapTriple t).length)).sum
        ≤ ((vList w).map (fun _ => 12 * n * R + 3 * R + 3)).sum :=
          List.sum_le_sum fun t ht => hltw t ht
      _ = 3 * (12 * n * R + 3 * R + 3) := by
          rw [List.map_const', hlen3, List.sum_replicate, smul_eq_mul]
  have hv_step : ∀ j w, j + w ≤ n - 1 →
      gapEStep^[j] (delimit (frameBank (List.replicate m true)
          (List.replicate (n - w + k) true)) ++
        (delimit cfg ++ (delimit (encEdges (e :: rest)) ++
          (delimit (List.replicate (3 * eIdx) true) ++
            (delimit (List.replicate w true) ++
              (delimit (List.replicate (n - 1 - w) true) ++
                (acc ++ (List.range w).flatMap vRow))))))) =
      delimit (frameBank (List.replicate m true) (List.replicate (n - (w + j) + k) true)) ++
        (delimit cfg ++ (delimit (encEdges (e :: rest)) ++
          (delimit (List.replicate (3 * eIdx) true) ++
            (delimit (List.replicate (w + j) true) ++
              (delimit (List.replicate (n - 1 - (w + j)) true) ++
                (acc ++ (List.range (w + j)).flatMap vRow)))))) := by
    intro j; induction j with
    | zero => intro w _; simp
    | succ j ih =>
      intro w hjw
      rw [Function.iterate_succ_apply]
      have hrem_pos : 1 ≤ n - 1 - w := by omega
      have hbk : n - w + k = (n - (w + 1) + k) + 1 := by omega
      have hne : (frameBank (List.replicate m true) (List.replicate (n - w + k) true)).isEmpty =
          false := by
        rw [hbk, frameBank_replicate,
          show List.replicate (n - (w + 1) + k + 1) true =
            true :: List.replicate (n - (w + 1) + k) true from List.replicate_succ,
          List.flatMap_cons]
        cases List.replicate m true <;> simp [delimit]
      have hff : firstFrame (frameBank (List.replicate m true) (List.replicate (n - w + k) true)) =
          List.replicate m true := by
        rw [hbk, frameBank_replicate,
          show List.replicate (n - (w + 1) + k + 1) true =
            true :: List.replicate (n - (w + 1) + k) true from List.replicate_succ,
          List.flatMap_cons, firstFrame_delimit]
      have haf : afterFrame (frameBank (List.replicate m true) (List.replicate (n - w + k) true)) =
          frameBank (List.replicate m true) (List.replicate (n - (w + 1) + k) true) := by
        rw [hbk, afterFrame_frameBank]
      have hrem_ne : (List.replicate (n - 1 - w) true).isEmpty = false := by
        rw [show n - 1 - w = (n - 2 - w) + 1 by omega, List.replicate_succ]; rfl
      have hrem_tail : (List.replicate (n - 1 - w) true).tail =
          List.replicate (n - 1 - (w + 1)) true := by
        rw [show n - 1 - w = (n - 1 - (w + 1)) + 1 by omega, List.replicate_succ]; rfl
      have hv_eq :
          (if unaryEq (delimit (List.replicate w true) ++ List.replicate e.1 true) = true then
            emitEu3 (List.replicate N true ++ List.replicate N true ++
              List.replicate (3 * R * w) true ++
                ([true, true, true] ++ List.replicate (3 * eIdx) true))
              (List.replicate N true ++ List.replicate (3 * R) true ++
                List.replicate (3 * R * (n - 1 - w)) true)
          else if unaryEq (delimit (List.replicate w true) ++ List.replicate e.2 true) = true then
            emitEv3 (List.replicate N true ++ List.replicate N true ++
              List.replicate (3 * R * w) true ++
                ([true, true, true] ++ List.replicate (3 * eIdx) true))
              (List.replicate N true ++ List.replicate (3 * R) true ++
                List.replicate (3 * R * (n - 1 - w)) true)
          else emitW3 (List.replicate N true ++ List.replicate N true ++
              List.replicate (3 * R * w) true ++
                ([true, true, true] ++ List.replicate (3 * eIdx) true))
              (List.replicate N true)) = vRow w := by
        have hb1 : List.replicate N true ++ List.replicate N true ++
            List.replicate (3 * R * w) true ++
            ([true, true, true] ++ List.replicate (3 * eIdx) true) =
            List.replicate (6 * n * R + 3 * w * R + (3 + 3 * eIdx)) true := by
          rw [show [true, true, true] = List.replicate 3 true from rfl, ← List.replicate_add,
            ← List.replicate_add, ← List.replicate_add, ← List.replicate_add]
          congr 1; dsimp only [N]; ring
        have hb2 : List.replicate N true ++ List.replicate (3 * R) true ++
            List.replicate (3 * R * (n - 1 - w)) true =
            List.replicate (3 * n * R + 3 * R + 3 * R * (n - 1 - w)) true := by
          rw [← List.replicate_add, ← List.replicate_add]
        rw [hb1, hb2, unaryEq_delimit, unaryEq_delimit]
        simp only [decide_eq_true_eq, vRow, vList]
        split_ifs with hwu hwv
        · subst hwu; exact emitEu3_eq hn hR hu hi
        · subst hwv; exact emitEv3_eq hn hR hv hi
        · rw [show 6 * n * R + 3 * w * R + (3 + 3 * eIdx) =
              6 * n * R + 3 * (w * R + (eIdx + 1)) by ring]
          exact emitW3_eq_tripleW hn hR
      have hv_len : (vRow w).length + n + 6 ≤ m := by
        have := hvRow_bd (by omega : w < n); dsimp only [m, N]; nlinarith
      have hstep : gapEStep (delimit (frameBank (List.replicate m true)
            (List.replicate (n - w + k) true)) ++
          (delimit cfg ++ (delimit (encEdges (e :: rest)) ++
            (delimit (List.replicate (3 * eIdx) true) ++
              (delimit (List.replicate w true) ++
                (delimit (List.replicate (n - 1 - w) true) ++
                  (acc ++ (List.range w).flatMap vRow))))))) =
          delimit (frameBank (List.replicate m true) (List.replicate (n - (w + 1) + k) true)) ++
            (delimit cfg ++ (delimit (encEdges (e :: rest)) ++
              (delimit (List.replicate (3 * eIdx) true) ++
                (delimit (List.replicate (w + 1) true) ++
                  (delimit (List.replicate (n - 1 - (w + 1)) true) ++
                    (acc ++ (List.range (w + 1)).flatMap vRow)))))) := by
        unfold gapEStep; dsimp only
        simp only [cfg, encEdges, List.flatMap_cons, firstFrame_delimit,
          afterFrame_delimit, expand_mul, hne, hff, haf, hrem_ne, hrem_tail,
          Bool.false_eq_true, ite_false]
        rw [hv_eq]
        have hlt : unaryLt (delimit (List.replicate m true) ++
            (vRow w ++ List.replicate n true ++ [true, true, true, true, true, true])) = false :=
          unaryLt_le_false _ _ (by simp only [List.length_append, List.length_replicate,
            List.length_cons, List.length_nil]; omega)
        rw [ite_eq_right_iff.2 (fun h => by rw [hlt] at h; exact absurd h (by decide))]
        simp only [← List.replicate_succ, List.range_succ, List.flatMap_append,
          List.flatMap_singleton, List.append_assoc]
      rw [hstep, ih (w + 1) (by omega), show w + 1 + j = w + (j + 1) by omega]
  have hsplit_n : gapEStep^[n] = gapEStep^[1] ∘ gapEStep^[n - 1] := by
    funext s; rw [Function.comp_apply, ← Function.iterate_add_apply, show 1 + (n - 1) = n by omega]
  rw [hsplit_n, Function.comp_apply]
  have hpre := hv_step (n - 1) 0 (by omega)
  simp only [Nat.sub_zero, List.replicate_zero, List.range_zero, List.flatMap_nil,
    List.append_nil, zero_add, Nat.sub_self, show n - (n - 1) + k = k + 1 by omega] at hpre
  rw [hpre, Function.iterate_one]
  have hne : (frameBank (List.replicate m true) (List.replicate (k + 1) true)).isEmpty = false := by
    rw [frameBank_replicate,
      show List.replicate (k + 1) true = true :: List.replicate k true from List.replicate_succ,
      List.flatMap_cons]
    cases List.replicate m true <;> simp [delimit]
  have hff : firstFrame (frameBank (List.replicate m true) (List.replicate (k + 1) true)) =
      List.replicate m true := by
    rw [frameBank_replicate,
      show List.replicate (k + 1) true = true :: List.replicate k true from List.replicate_succ,
      List.flatMap_cons, firstFrame_delimit]
  have hv_last :
      (if unaryEq (delimit (List.replicate (n - 1) true) ++ List.replicate e.1 true) = true then
        emitEu3 (List.replicate N true ++ List.replicate N true ++
          List.replicate (3 * R * (n - 1)) true ++
            ([true, true, true] ++ List.replicate (3 * eIdx) true))
          (List.replicate N true ++ List.replicate (3 * R) true ++ [])
      else if unaryEq (delimit (List.replicate (n - 1) true) ++ List.replicate e.2 true) = true then
        emitEv3 (List.replicate N true ++ List.replicate N true ++
          List.replicate (3 * R * (n - 1)) true ++
            ([true, true, true] ++ List.replicate (3 * eIdx) true))
          (List.replicate N true ++ List.replicate (3 * R) true ++ [])
      else emitW3 (List.replicate N true ++ List.replicate N true ++
          List.replicate (3 * R * (n - 1)) true ++
            ([true, true, true] ++ List.replicate (3 * eIdx) true))
          (List.replicate N true)) = vRow (n - 1) := by
    have hb1 : List.replicate N true ++ List.replicate N true ++
        List.replicate (3 * R * (n - 1)) true ++
        ([true, true, true] ++ List.replicate (3 * eIdx) true) =
        List.replicate (6 * n * R + 3 * (n - 1) * R + (3 + 3 * eIdx)) true := by
      rw [show [true, true, true] = List.replicate 3 true from rfl, ← List.replicate_add,
        ← List.replicate_add, ← List.replicate_add, ← List.replicate_add]
      congr 1; dsimp only [N]; ring
    have hb2 : List.replicate N true ++ List.replicate (3 * R) true ++ [] =
        List.replicate (3 * n * R + 3 * R + 3 * R * (n - 1 - (n - 1))) true := by
      rw [Nat.sub_self, mul_zero, add_zero, List.append_nil, ← List.replicate_add]
    rw [hb1, hb2, unaryEq_delimit, unaryEq_delimit]
    dsimp only [vRow, vList]
    by_cases hwu : n - 1 = e.1
    · simp only [hwu, decide_true, ite_true]
      have h := emitEu3_eq hn hR (u := n - 1) (by omega) hi
      rw [hwu] at h
      exact h
    · simp only [hwu, decide_false, Bool.false_eq_true, ite_false]
      by_cases hwv : n - 1 = e.2
      · simp only [hwv, decide_true, ite_true]
        have h := emitEv3_eq hn hR (v := n - 1) (by omega) hi
        rw [hwv] at h
        exact h
      · simp only [hwv, decide_false, Bool.false_eq_true, ite_false]
        rw [show 6 * n * R + 3 * (n - 1) * R + (3 + 3 * eIdx) =
            6 * n * R + 3 * ((n - 1) * R + (eIdx + 1)) by ring]
        exact emitW3_eq_tripleW hn hR
  have hchunk_len : (vRow (n - 1) ++
      (distinctColorPairs.map fun p => tripleE0 n R eIdx e.1 e.2 p.1 p.2).flatMap gapTriple).length
        +
      n + 6 ≤ m := by
    have hv_bd := hvRow_bd (by omega : n - 1 < n)
    have he0_bd : ((distinctColorPairs.map fun p => tripleE0 n R eIdx e.1 e.2 p.1 p.2).flatMap
        gapTriple).length ≤ 6 * (12 * n * R + 3 * R + 3) := by
      rw [List.length_flatMap]
      have hlte : ∀ t ∈ distinctColorPairs.map (fun p => tripleE0 n R eIdx e.1 e.2 p.1 p.2),
          (gapTriple t).length ≤ 12 * n * R + 3 * R + 3 := by
        intro t ht
        simp only [List.mem_map] at ht
        obtain ⟨p, hp, rfl⟩ := ht
        have hp' := distinctColorPairs_mem hp
        apply hgap_bd
        · exact min_le_max
        · simp only [tripleE0, idxD, idxT0]; apply max_le <;> nlinarith
        · simp only [tripleE0, idxT0]; nlinarith
      calc ((distinctColorPairs.map _).map (fun t => (gapTriple t).length)).sum
          ≤ ((distinctColorPairs.map _).map (fun _ => 12 * n * R + 3 * R + 3)).sum :=
            List.sum_le_sum fun t ht => hlte t ht
        _ = 6 * (12 * n * R + 3 * R + 3) := by
            rw [List.map_const', List.length_map, show distinctColorPairs.length = 6 by decide,
              List.sum_replicate, smul_eq_mul]
    simp only [List.length_append]; dsimp only [m, N]; nlinarith
  have hexp0 : expandBlock (delimit (List.replicate (3 * R) true) ++ []) = [] := by
    rw [expandBlock_delimit]; rfl
  unfold gapEStep; dsimp only
  simp only [cfg, encEdges, List.flatMap_cons, firstFrame_delimit, afterFrame_delimit,
    expand_mul, hexp0, hne, hff, afterFrame_frameBank, List.isEmpty_nil, ite_true,
    Bool.false_eq_true, ite_false, hNtail]
  rw [hv_last, emitE06_eq hR hu hv huv]
  have hlt : unaryLt (delimit (List.replicate m true) ++
      (vRow (n - 1) ++
        (distinctColorPairs.map fun p => tripleE0 n R eIdx e.1 e.2 p.1 p.2).flatMap gapTriple ++
        List.replicate n true ++ [true, true, true, true, true, true])) = false :=
    unaryLt_le_false _ _ (by simp only [List.length_append, List.length_replicate,
      List.length_cons, List.length_nil] at hchunk_len ⊢; omega)
  rw [ite_eq_right_iff.2 (fun h => by rw [hlt] at h; exact absurd h (by decide))]
  have htr : (List.range (n - 1)).flatMap vRow ++
      (vRow (n - 1) ++ (distinctColorPairs.map fun p => tripleE0 n R eIdx e.1 e.2 p.1 p.2).flatMap
        gapTriple) = (triplesForEdge n R eIdx e).flatMap gapTriple := by
    rw [← List.append_assoc, ← List.flatMap_singleton (f := vRow), ← List.flatMap_append,
      ← List.range_succ, show (n - 1).succ = n by omega]
    simp only [triplesForEdge, List.flatMap_append, List.flatMap_assoc]
    exact congrArg (· ++ _) (List.flatMap_congr fun w _ => by
      dsimp only [vRow, vList]; split_ifs <;> rfl)
  rw [rep3_add eIdx, List.append_assoc, htr]

private theorem gapEEnc_spec {n : ℕ} {es : List (ℕ × ℕ)} (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    let R := colR es
    gapEEnc (delimit (List.replicate n true) ++ (delimit (List.replicate es.length true) ++
      (delimit (List.replicate (3 * R) true) ++ (delimit (List.replicate (3 * n * R) true) ++
        encEdges es)))) =
      (es.zipIdx.flatMap fun p => triplesForEdge n R p.2 p.1).flatMap gapTriple := by
  let R := colR es
  have hR : 2 ≤ R := by simp [R, colR]; omega
  let N := 3 * n * R
  let cfg := delimit (List.replicate n true) ++
    (delimit (List.replicate (3 * R) true) ++ List.replicate N true)
  let m := 40 * N + 20 * (3 * R) + n + 40
  have hmU : List.replicate (40 * N) true ++ List.replicate (20 * (3 * R)) true ++
      List.replicate n true ++ List.replicate 40 true = List.replicate m true := by
    rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add]
  have hNtail : (List.replicate n true).tail = List.replicate (n - 1) true := by
    rw [show n = (n - 1) + 1 by omega, List.replicate_succ]; rfl
  have hall : ∀ (l : List (ℕ × ℕ)) (eIdx : ℕ) (acc : List Bool),
      (∀ e ∈ l, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) → eIdx + l.length ≤ es.length →
      gapEStep^[l.length * n]
        (delimit (frameBank (List.replicate m true) (List.replicate (l.length * n) true)) ++
          (delimit cfg ++ (delimit (encEdges l) ++ (delimit (List.replicate (3 * eIdx) true) ++
            (delimit [] ++ (delimit (List.replicate (n - 1) true) ++ acc)))))) =
      delimit [] ++ (delimit cfg ++ (delimit [] ++
        (delimit (List.replicate (3 * (eIdx + l.length)) true) ++
          (delimit [] ++ (delimit (List.replicate (n - 1) true) ++
            (acc ++ (l.zipIdx eIdx).flatMap (fun p =>
              (triplesForEdge n R p.2 p.1).flatMap gapTriple))))))) := by
    intro l; induction l with
    | nil => intro eIdx acc _ _; rw [frameBank_replicate]; simp [encEdges]
    | cons e l ih =>
      intro eIdx acc hbl hlen
      obtain ⟨hu, hv, huv⟩ := hbl e (by simp)
      have hi : eIdx + 1 < R := by simp [R, colR]; simp at hlen; omega
      have hsp : gapEStep^[(e :: l).length * n] = gapEStep^[l.length * n] ∘ gapEStep^[n] := by
        funext s; rw [Function.comp_apply, ← Function.iterate_add_apply, List.length_cons,
          Nat.succ_mul]
      rw [hsp, Function.comp_apply,
        show (e :: l).length * n = n + l.length * n by rw [List.length_cons, Nat.succ_mul,
          add_comm]]
      have hone := gapEEnc_one_edge hn hR (l.length * n) e l eIdx acc hu hv huv hi
      dsimp only at hone
      rw [hone]
      rw [ih (eIdx + 1) _ (fun e' he' => hbl e' (by simp [he'])) (by simp at hlen; omega)]
      simp only [List.zipIdx_cons, List.flatMap_cons, List.append_assoc, List.length_cons,
        show eIdx + 1 + l.length = eIdx + (l.length + 1) by omega]
  have hfix : ∀ x, gapEStep (delimit [] ++ x) = delimit [] ++ x := fun x => by simp [gapEStep]
  have h0 := hall es 0 [] hb (by omega)
  simp only [mul_zero, List.replicate_zero, zero_add, List.nil_append] at h0
  have hle : es.length * n ≤ 3 * (delimit (frameBank (List.replicate m true)
      (List.replicate (es.length * n) true)) ++
      (delimit cfg ++ (delimit (encEdges es) ++ (delimit [] ++ (delimit [] ++
        (delimit (List.replicate (n - 1) true) ++ [])))))).length + 1 := by
    have hfb : (frameBank (List.replicate m true) (List.replicate (es.length * n) true)).length =
        es.length * n * (2 * m + 1) := by
      rw [frameBank_replicate, List.length_flatMap, List.map_replicate, List.sum_replicate,
        smul_eq_mul, length_delimit, List.length_replicate]
    rw [List.length_append, length_delimit, hfb]; nlinarith
  have hinit_eq : gapEInit (delimit (List.replicate n true) ++ (delimit (
    List.replicate es.length true) ++
      (delimit (List.replicate (3 * R) true) ++ (delimit (List.replicate N true) ++
        encEdges es)))) =
      delimit (frameBank (List.replicate m true) (List.replicate (es.length * n) true)) ++
        (delimit cfg ++ (delimit (encEdges es) ++ (delimit [] ++ (delimit [] ++
          (delimit (List.replicate (n - 1) true) ++ []))))) := by
    simp only [gapEInit, firstFrame_delimit, afterFrame_delimit, expand_mul, hmU, hNtail, cfg]
  change afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame
    (gapEStep^[3 * (gapEInit _).length + 1] (gapEInit _))))))) = _
  rw [show List.replicate (3 * n * R) true = List.replicate N true from rfl, hinit_eq]
  rw [iterate_of_ge (m := es.length * n) (by rw [h0]; exact hfix _) hle, h0]
  simp only [afterFrame_delimit, List.flatMap_assoc]
  rfl

/-! #### Full bit-string reduction `colToACSBit` and main theorem -/

private def colToACSBit (x : List Bool) : List Bool :=
  let uN := parseN x
  let uM := parseM x
  let edges := parseEdges x
  let uR := true :: uM
  let uNR := expandBlock (delimit uN ++ uR)
  let u3R := uR ++ uR ++ uR
  let u3NR := uNR ++ uNR ++ uNR
  let uQ := uNR ++ uNR ++ uNR ++ uNR ++ uM
  let uD := [true, true] ++ uQ
  let uS := uD ++ uD
  let u3Q1 := (uQ ++ uQ ++ uQ).tail
  let uP0 := expandBlock (delimit uS ++ u3Q1)
  let uSlen := u3NR ++ u3NR ++ u3NR ++ (uM ++ uM ++ uM ++ uM ++ uM ++ uM)
  let uK := uP0 ++ uSlen ++ uSlen ++ uQ.tail
  let powBits := powListEnc uP0
  let gaps := gapUEnc u3NR ++
    gapVEnc (delimit uN ++ (delimit uR ++ u3NR)) ++
    gapW0Enc (delimit uN ++ (delimit u3R ++ u3NR)) ++
    gapEEnc (delimit uN ++ (delimit uM ++ (delimit u3R ++ (delimit u3NR ++ edges))))
  let scaled := expandBlock (delimit uS ++ gaps)
  let rBits := scanRBits scaled
  let sBits := scanSBits scaled
  let onesPat := true :: (uS.tail.map fun _ => false)
  let onesBits := delimit (expandBlock (delimit onesPat ++ u3Q1) ++ [true])
  delimit (powBits ++ rBits ++ sBits ++ onesBits) ++ Computability.encodeNat uK.length

private theorem isPolyTime_colToACSBit : IsPolyTime colToACSBit := by
  have huN := isPolyTime_parseN
  have huM := isPolyTime_parseM
  have hedges := isPolyTime_parseEdges
  have huR := polyAppend (polyConst [true]) huM
  have huNR := (polyPack huN huR).comp isPolyTime_expandBlock
  have hu3R := polyAppend (polyAppend huR huR) huR
  have hu3NR := polyAppend (polyAppend huNR huNR) huNR
  have huQ := polyAppend (polyAppend (polyAppend (polyAppend huNR huNR) huNR) huNR) huM
  have huD := polyAppend (polyConst [true, true]) huQ
  have huS := polyAppend huD huD
  have hu3Q1 := (polyAppend (polyAppend huQ huQ) huQ).comp polyTail
  have huP0 := (polyPack huS hu3Q1).comp isPolyTime_expandBlock
  have hu6M := polyAppend (polyAppend (polyAppend (polyAppend (
    polyAppend huM huM) huM) huM) huM) huM
  have huSlen := polyAppend (polyAppend (polyAppend hu3NR hu3NR) hu3NR) hu6M
  have huK := polyAppend (polyAppend (polyAppend huP0 huSlen) huSlen) (huQ.comp polyTail)
  have hpow := huP0.comp isPolyTime_powListEnc
  have hgU := hu3NR.comp isPolyTime_gapUEnc
  have hgV := (polyPack huN (polyPack huR hu3NR)).comp isPolyTime_gapVEnc
  have hgW := (polyPack huN (polyPack hu3R hu3NR)).comp isPolyTime_gapW0Enc
  have hgE := (polyPack huN (polyPack huM (polyPack hu3R (polyPack hu3NR hedges)))).comp
    isPolyTime_gapEEnc
  have hgaps := polyAppend (polyAppend (polyAppend hgU hgV) hgW) hgE
  have hscaled := (polyPack huS hgaps).comp isPolyTime_expandBlock
  have hrBits := hscaled.comp isPolyTime_scanRBits
  have hsBits := hscaled.comp isPolyTime_scanSBits
  have honesPat := polyAppend (polyConst [true]) ((huS.comp polyTail).comp polyFlipFalse)
  have honesBits := (polyAppend ((polyPack honesPat hu3Q1).comp isPolyTime_expandBlock)
    (polyConst [true])).comp polyDelimit
  have hres := polyPack (polyAppend (polyAppend (polyAppend hpow hrBits) hsBits) honesBits)
    (huK.comp polyLengthBin)
  dsimp only [Function.comp_def] at hres
  exact hres

private theorem colToACSBit_encodeE {n : ℕ} {es : List (ℕ × ℕ)} (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    colToACSBit (Cslib.Complexity.Karp.encodeE n es) =
      bitEncode (x3cToACS (colQ n es) (colTriples n es)) := by
  let R := colR es
  have hR : 2 ≤ R := by simp [R, colR]; omega
  let q := colQ n es
  have hq : 2 ≤ q := by simp only [q, colQ, colR]; nlinarith
  have hRrep : true :: List.replicate es.length true = List.replicate R true := by
    simp [R, colR, List.replicate_succ]
  have h3R : List.replicate R true ++ List.replicate R true ++ List.replicate R true =
      List.replicate (3 * R) true := by
    rw [← List.replicate_add, ← List.replicate_add]; congr 1; omega
  have h3NR : List.replicate (n * R) true ++ List.replicate (n * R) true ++
      List.replicate (n * R) true = List.replicate (3 * n * R) true := by
    rw [← List.replicate_add, ← List.replicate_add]; congr 1; ring
  have hQ : List.replicate (n * R) true ++ List.replicate (n * R) true ++
      List.replicate (n * R) true ++ List.replicate (n * R) true ++
      List.replicate es.length true = List.replicate q true := by
    rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add, ← List.replicate_add]
    congr 1; simp [q, colQ, R]; ring
  have hD : [true, true] ++ List.replicate q true = List.replicate (x3cD q) true := by
    rw [show [true, true] = List.replicate 2 true from rfl, ← List.replicate_add]
    congr 1; simp [x3cD]; omega
  have hS : List.replicate (x3cD q) true ++ List.replicate (x3cD q) true =
      List.replicate (x3cStride q) true := by
    rw [← List.replicate_add]; congr 1; simp [x3cStride]; ring
  have h3Q1 : (List.replicate q true ++ List.replicate q true ++ List.replicate q true).tail =
      List.replicate (3 * q - 1) true := by
    rw [← List.replicate_add, ← List.replicate_add,
      show q + q + q = (3 * q - 1) + 1 by omega, List.replicate_succ]; rfl
  have hSlen : List.replicate (3 * n * R) true ++ List.replicate (3 * n * R) true ++
      List.replicate (3 * n * R) true ++
      (List.replicate es.length true ++ List.replicate es.length true ++
        List.replicate es.length true ++ List.replicate es.length true ++
        List.replicate es.length true ++ List.replicate es.length true) =
      List.replicate (colTriples n es).length true := by
    rw [colTriples_length, ← List.replicate_add, ← List.replicate_add, ← List.replicate_add,
      ← List.replicate_add, ← List.replicate_add, ← List.replicate_add, ← List.replicate_add,
      ← List.replicate_add]
    congr 1; simp only [R]; ring
  have hQtail : (List.replicate q true).tail = List.replicate (q - 1) true := by
    rw [show q = (q - 1) + 1 by omega, List.replicate_succ]; rfl
  have hK : List.replicate (x3cStride q * (3 * q - 1)) true ++
      List.replicate (colTriples n es).length true ++
      List.replicate (colTriples n es).length true ++ List.replicate (q - 1) true =
      List.replicate (x3cBound q (colTriples n es)) true := by
    rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add]
    congr 1; simp [x3cBound, x3cP0]; ring
  have hgaps : (triplesU n R).flatMap gapTriple ++ (triplesV n R).flatMap gapTriple ++
      (triplesW0 n R).flatMap gapTriple ++
      (es.zipIdx.flatMap fun p => triplesForEdge n R p.2 p.1).flatMap gapTriple =
      (colTriples n es).flatMap gapTriple := by
    simp only [colTriples, colTriplesAux, R, List.flatMap_append]
  have hStail : ((List.replicate (x3cStride q) true).tail.map fun _ => false) =
      List.replicate (x3cStride q - 1) false := by
    have hs : 1 ≤ x3cStride q := by simp [x3cStride, x3cD]; omega
    rw [show x3cStride q = (x3cStride q - 1) + 1 by omega, List.replicate_succ]; simp
  have hones : expandBlock (delimit (true :: List.replicate (x3cStride q - 1) false) ++
      List.replicate (3 * q - 1) true) ++ [true] = Computability.encodeNat (x3cOnes q) := by
    rw [expandBlock_delimit]
    have hfl : (List.replicate (3 * q - 1) true).flatMap
        (fun b => if b then true :: List.replicate (x3cStride q - 1) false else [false]) =
        (List.replicate (3 * q - 1) true).flatMap
          (fun _ => true :: List.replicate (x3cStride q - 1) false) := by
      generalize 3 * q - 1 = k
      induction k with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ, ih]
    rw [hfl, x3cOnes, encodeNat_x3cOnes_aux (by simp [x3cStride, x3cD]; omega) (by omega)]
  have hord := colTriples_ordered hb
  unfold colToACSBit
  simp only [parseN_encodeE, parseM_encodeE, parseEdges_encodeE, hRrep, expand_mul]
  rw [hQ, h3R, h3NR, hD, hS, h3Q1, expand_mul, hSlen, hQtail, hK, powListEnc_spec, gapUEnc_spec,
    gapVEnc_spec hn hR, gapW0Enc_spec hn hR, gapEEnc_spec hn hm hb, hgaps, scanRBits_spec hord,
    scanSBits_spec hord, hStail, hones, List.length_replicate]
  change delimit (bitEncode (x3cPowList q) ++ bitEncode (x3cRList q (colTriples n es)) ++
    bitEncode (x3cSList q (colTriples n es)) ++ delimit (Computability.encodeNat (x3cOnes q))) ++
    Computability.encodeNat (x3cBound q (colTriples n es)) =
    delimit (bitEncode (x3cSeq q (colTriples n es))) ++
      Computability.encodeNat (x3cBound q (colTriples n es))
  have h1 : delimit (Computability.encodeNat (x3cOnes q)) = bitEncode [x3cOnes q] := by
    change _ = (([Computability.encodeNat (x3cOnes q)]).map delimit).flatten; simp
  rw [h1, ← bitEncode_list_append, ← bitEncode_list_append, ← bitEncode_list_append]
  rfl

private theorem reduceCol_spec (x : List Bool) :
    ∃ n es, Cslib.Complexity.Karp.reduceCol x = Cslib.Complexity.Karp.encodeE n es ∧
      3 ≤ n ∧ 1 ≤ es.length ∧ (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) := by
  unfold Cslib.Complexity.Karp.reduceCol
  split
  next φ _ =>
    have hg := Cslib.Complexity.Karp.colGood_colSt φ
    refine ⟨(Cslib.Complexity.Karp.colSt φ).next, (Cslib.Complexity.Karp.colSt φ).em.reverse,
      rfl, hg.three_le, ?_, fun e he => hg.em_lt e (List.mem_reverse.1 he)⟩
    have hmem : (0, 1) ∈ (Cslib.Complexity.Karp.colSt φ).em.reverse :=
      List.mem_reverse.2 hg.palette.1
    cases h : (Cslib.Complexity.Karp.colSt φ).em.reverse with
    | nil => simp [h] at hmem
    | cons _ _ => simp
  next _ =>
    exact ⟨4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], rfl, by omega, by simp, by decide⟩

end PolyTime

/-- **SAT reduces to ADDITION CHAIN FOR A SEQUENCE.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Downey, Leong and Sethi (1981). -/
public theorem satDec_polyManyOneRed_additionChainSequence :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec additionChainSequenceDec := by
  classical
  refine ⟨colToACSBit ∘ Cslib.Complexity.Karp.reduceCol,
    Cslib.Complexity.Karp.isPolyTime_reduceCol.comp isPolyTime_colToACSBit, fun x => ?_⟩
  simp only [Function.comp_apply]
  obtain ⟨n, es, hred, hn, hm, hb⟩ := reduceCol_spec x
  rw [Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol x, hred, colToACSBit_encodeE hn hm hb]
  have hq : 2 ≤ colQ n es := by simp only [colQ, colR]; nlinarith
  have hwf : WellFormed (x3cToACS (colQ n es) (colTriples n es)) :=
    x3cToACS_wellFormed hq (colTriples n es)
  have hdec : additionChainSequenceDec
      (MetaMathlibExt.BitstringEncoding.bitEncode (x3cToACS (colQ n es) (colTriples n es))) =
      decide (WellFormed (x3cToACS (colQ n es) (colTriples n es)) ∧
        AdditionChainSequenceFeasible (x3cToACS (colQ n es) (colTriples n es))) := by
    simp [additionChainSequenceDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  rw [hdec, Bool.eq_iff_iff, Cslib.Complexity.Karp.col3Dec_encodeE_eq_true, decide_eq_true_eq]
  have h1 : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [iff_true_intro h1, true_and, iff_true_intro hwf, true_and,
    colorable_iff_exists_colProper hb, colProper_iff_exactCover hm hb,
    exactCover_iff_acsFeasible hq (colTriples_ordered hb) (colTriples_fst_snd_nodup hm hb)]

end MetaMathlibExt.Complexity.NPComplete.AdditionChainSequence
