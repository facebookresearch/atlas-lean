/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
import CSLibExt.Computability.Machines.Turing.MultiTape.Basic
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.InputFromTape
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.OutputToTape
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RewindInput
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RewindWork
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Sequential
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Sum

/-! Running one multi-tape machine on the output of another. -/

set_option autoImplicit false

namespace Cslib.UniformRefutersWanted.Internal

open _root_.Turing _root_.Turing.MultiTapeTM Function

-- The two states of the machine that marks the cell left of its head.
private inductive MarkState
  | start
  | write
  deriving DecidableEq

private instance : Fintype MarkState := ⟨{.start, .write}, fun q => by cases q <;> simp⟩

-- The one-tape machine that moves left, writes `true`, moves back and halts.
private def markTM : MultiTapeTM 1 Bool MarkState :=
  .ofTr .start fun q _ _ =>
    match q with
    | .start => ⟨0, fun _ => (none, -1), none, some .write⟩
    | .write => ⟨0, fun _ => (some (some true), 1), none, none⟩

-- In two steps the marking machine writes `true` on cell `-1` of a blank tape.
private theorem runFrom_markTM {x : List Bool} (ip : Fin (x.length + 2)) (out : List Bool) :
    markTM.runFrom
        (⟨some markTM.q₀, ip, fun _ _ => none, fun _ => 0, out⟩ : Cfg 1 Bool MarkState x) 2 =
      ⟨none, ip, fun _ => update (fun _ => none) (-1) (some true), fun _ => 0, out⟩ := by
  have h₁ : markTM.step
      (⟨some markTM.q₀, ip, fun _ _ => none, fun _ => 0, out⟩ : Cfg 1 Bool MarkState x) =
        ⟨some .write, ip, fun _ _ => none, fun _ => -1, out⟩ := by
    rw [step_of_state rfl]
    refine Cfg.ext ?_ ?_ ?_ ?_ ?_ <;> simp [markTM, Action.apply]
  have h₂ : markTM.step
      (⟨some .write, ip, fun _ _ => none, fun _ => -1, out⟩ : Cfg 1 Bool MarkState x) =
        ⟨none, ip, fun _ => update (fun _ => none) (-1) (some true), fun _ => 0, out⟩ := by
    rw [step_of_state rfl]
    refine Cfg.ext ?_ ?_ ?_ ?_ ?_ <;> simp [markTM, Action.apply]
  rw [show (2 : ℕ) = 1 + 1 from rfl, runFrom_add]
  simp only [runFrom, Function.iterate_one]
  rw [h₁, h₂]

-- The tapes of the composed machine: the `k₂` work tapes of the second machine, the tape that
-- carries the intermediate word, the flag tape of the second machine's input redirection, and
-- the `k₁` work tapes of the first machine.
private def wordTape (k₁ k₂ : ℕ) : Fin (k₂ + 2 + k₁) := ⟨k₂, by omega⟩

private def flagTape (k₁ k₂ : ℕ) : Fin (k₂ + 2 + k₁) := ⟨k₂ + 1, by omega⟩

private def firstFun (k₁ k₂ : ℕ) (i : Fin (k₁ + 1)) : Fin (k₂ + 2 + k₁) :=
  if h : i.val < k₁ then ⟨k₂ + 2 + i.val, by omega⟩ else wordTape k₁ k₂

private def firstEmb (k₁ k₂ : ℕ) : Fin (k₁ + 1) ↪ Fin (k₂ + 2 + k₁) :=
  ⟨firstFun k₁ k₂, by
    intro i j hij
    simp only [firstFun, wordTape] at hij
    split_ifs at hij with hi hj hj <;> simp only [Fin.mk.injEq] at hij <;> apply Fin.ext <;> omega⟩

private theorem firstEmb_apply {k₁ k₂ : ℕ} (i : Fin (k₁ + 1)) :
    firstEmb k₁ k₂ i = firstFun k₁ k₂ i := rfl

private theorem firstEmb_last (k₁ k₂ : ℕ) : firstEmb k₁ k₂ (Fin.last k₁) = wordTape k₁ k₂ := by
  simp [firstEmb_apply, firstFun]

private theorem notMem_range_firstEmb {k₁ k₂ : ℕ} {l : Fin (k₂ + 2 + k₁)} (hl : l.val ≤ k₂ + 1)
    (hv : l ≠ wordTape k₁ k₂) : l ∉ Set.range (firstEmb k₁ k₂) := by
  rintro ⟨i, rfl⟩
  rw [firstEmb_apply] at hl hv
  simp only [firstFun] at hl hv
  split_ifs at hl hv with h
  · simp at hl; omega
  · exact hv rfl

-- Running `tm₂` on the output of `tm₁`: the composed machine first runs `tm₁` with its output
-- redirected to a work tape, rewinds that tape, marks the cell left of it, rewinds the input,
-- and runs `tm₂` reading its input from that tape. The time is at most the two running times,
-- the length of the intermediate word, the first running time again (for rewinding the input),
-- and six steps.
public theorem exists_pipe {k₁ k₂ : ℕ} {S₁ S₂ : Type} [Finite S₁] [Finite S₂]
    (tm₁ : MultiTapeTM k₁ Bool S₁) (tm₂ : MultiTapeTM k₂ Bool S₂) :
    ∃ (k : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM k Bool S),
      ∀ (x y z : List Bool) (t₁ t₂ : ℕ), tm₁.Computes x y → tm₁.RunsInTime x t₁ →
        tm₂.Computes y z → tm₂.RunsInTime y t₂ →
          tm.Computes x z ∧ tm.RunsInTime x (2 * t₁ + y.length + t₂ + 6) := by
  classical
  let v := wordTape k₁ k₂
  let fl := flagTape k₁ k₂
  let e₁ := firstEmb k₁ k₂
  let A := tm₁.outputToTape.extendTapes e₁
  let B := (rewindWork Bool).extendTapes (tapeEmb v)
  let C := markTM.extendTapes (tapeEmb fl)
  let D := (rewindInput Bool).extendTapes (noTapes (k₂ + 2 + k₁))
  let E := tm₂.inputFromTape.extendTapes (Fin.castAddEmb k₁)
  refine ⟨k₂ + 2 + k₁, _, inferInstance, (((A.seq B).seq C).seq D).seq E,
    fun x y z t₁ t₂ hc₁ ht₁ hc₂ ht₂ => ?_⟩
  have hfv : fl ≠ v := by simp [fl, v, flagTape, wordTape]
  -- The first machine, with its output on the word tape.
  set c₁ := tm₁.runFrom (tm₁.initCfg x) t₁ with hc₁def
  have hh₁ : c₁.Halted := Cslib.Turing.MultiTapeTM.halted_runFrom_of_runsInTime ht₁
  have ho₁ : c₁.output = y :=
    (Cslib.Turing.MultiTapeTM.computes_iff_output_of_runsInTime ht₁).mp hc₁
  have hip : c₁.inputPos.val ≤ 1 + t₁ :=
    (inputPos_runFrom_le tm₁ (tm₁.initCfg x) t₁).trans (by simp [MultiTapeNTM.initCfg])
  obtain ⟨pA, hAh, hAl, hAlen, -⟩ := exists_runPath_extendTapes e₁
    (p := (MultiTapeNTM.RunPath.ofDeterministic tm₁ (tm₁.initCfg x) t₁).map (outCfgHom tm₁))
    (by rw [RelSeries.head_map]; exact (initCfg_outputToTape tm₁ x).symm) []
    (tapes := fun _ _ => none) (heads := fun _ => 0) (fun _ => rfl) (fun _ => rfl)
  set cA := embed e₁ (outCfg c₁) (fun _ _ => none) (fun _ => 0) with hcA
  have hAl' : pA.last = cA := by
    rw [hAl, RelSeries.last_map]
    rfl
  have hv : v = e₁ (Fin.last k₁) := (firstEmb_last k₁ k₂).symm
  have hAw : cA.workTapes v = tapeOfList y := by
    rw [hcA, hv, embed_workTapes_embed, outCfg_workTapes_last, ho₁]
  have hAp : cA.workTapePos v = y.length := by
    rw [hcA, hv, embed_workTapePos_embed, outCfg_workTapePos_last, ho₁]
  have hAfree {l : Fin (k₂ + 2 + k₁)} (hl : l.val ≤ k₂ + 1) (hv : l ≠ v) :
      cA.workTapes l = (fun _ => none) ∧ cA.workTapePos l = 0 :=
    ⟨embed_workTapes_of_notMem_range _ _ _ _ (notMem_range_firstEmb hl hv),
      embed_workTapePos_of_notMem_range _ _ _ _ (notMem_range_firstEmb hl hv)⟩
  -- Rewinding the word tape.
  let pB := MultiTapeNTM.RunPath.ofDeterministic B (cA.withState (some B.q₀)) (y.length + 2)
  set cB : Cfg (k₂ + 2 + k₁) Bool RewindWorkState x :=
    ⟨none, c₁.inputPos, update cA.workTapes v (tapeOfList y), update cA.workTapePos v 0, []⟩
    with hcB
  have hBl : pB.last = cB := by
    change B.runFrom _ (y.length + 2) = _
    rw [runFrom_tapeEmb]
    have h₀ : oneTapeCfg v (cA.withState (some B.q₀)) =
        ⟨some (rewindWork Bool).q₀, c₁.inputPos, fun _ => tapeOfList y,
          fun _ => (y.length : ℤ), []⟩ := by
      rw [← hAw, ← hAp]
      rfl
    rw [h₀, runFrom_rewindWork_none _ _ _ rfl le_rfl, embed_tapeEmb]
    rfl
  -- Marking the cell left of the flag tape.
  let pC := MultiTapeNTM.RunPath.ofDeterministic C (cB.withState (some C.q₀)) 2
  set cC : Cfg (k₂ + 2 + k₁) Bool MarkState x :=
    ⟨none, c₁.inputPos, update cB.workTapes fl (update (fun _ => none) (-1) (some true)),
      update cB.workTapePos fl 0, []⟩ with hcC
  have hCl : pC.last = cC := by
    change C.runFrom _ 2 = _
    rw [runFrom_tapeEmb]
    obtain ⟨hw, hp⟩ := hAfree (l := fl) (by simp [fl, flagTape]) hfv
    have h₀ : oneTapeCfg fl (cB.withState (some C.q₀)) =
        ⟨some markTM.q₀, c₁.inputPos, fun _ _ => none, fun _ => 0, []⟩ := by
      have hw' : cB.workTapes fl = fun _ => none := by
        rw [hcB]; simp only [update_of_ne hfv]; exact hw
      have hp' : cB.workTapePos fl = 0 := by
        rw [hcB]; simp only [update_of_ne hfv]; exact hp
      simp only [oneTapeCfg, Cfg.withState, hw', hp']
      rfl
    rw [h₀, runFrom_markTM, embed_tapeEmb]
    rfl
  -- Rewinding the input.
  obtain ⟨pD, hDh, hDl, hDlen, -⟩ := exists_runPath_rewindInput cC
  set cD : Cfg (k₂ + 2 + k₁) Bool RewindState x := ⟨none, 1, cC.workTapes, cC.workTapePos, []⟩
    with hcD
  have hDl' : pD.last = cD := hDl
  -- The second machine, reading its input from the word tape.
  set c₂ := tm₂.runFrom (tm₂.initCfg y) t₂ with hc₂def
  have hh₂ : c₂.Halted := Cslib.Turing.MultiTapeTM.halted_runFrom_of_runsInTime ht₂
  have ho₂ : c₂.output = z :=
    (Cslib.Turing.MultiTapeTM.computes_iff_output_of_runsInTime ht₂).mp hc₂
  let pE := ((MultiTapeNTM.RunPath.ofDeterministic tm₂ (tm₂.initCfg y) t₂).map
    (inCfgHom tm₂ true x)).map
      (embedHom tm₂.inputFromTape (Fin.castAddEmb k₁) cC.workTapes cC.workTapePos)
  have hEl : pE.last = embed (Fin.castAddEmb k₁) (inCfg true c₂ x) cC.workTapes cC.workTapePos :=
    by simp only [pE, RelSeries.last_map, embedHom_apply, inCfgHom_apply]; rfl
  have hEh : pE.head = cD.withState (some E.q₀) := by
    simp only [pE, RelSeries.head_map, embedHom_apply, inCfgHom_apply]
    rw [embed_eq_of_forall_embed]
    · rfl
    · intro j
      induction j using Fin.addCases with
      | left i =>
        have hi : (Fin.castAddEmb k₁ (Fin.castAdd 2 i)).val ≤ k₂ + 1 := by simp; omega
        have hiv : Fin.castAddEmb k₁ (Fin.castAdd 2 i) ≠ v := by
          intro h; have := congrArg Fin.val h; simp [v, wordTape] at this; omega
        have hif : Fin.castAddEmb k₁ (Fin.castAdd 2 i) ≠ fl := by
          intro h; have := congrArg Fin.val h; simp [fl, flagTape] at this; omega
        rw [inCfg_workTapes_castAdd, hcC]
        simp only [update_of_ne hif, hcB, update_of_ne hiv]
        exact (hAfree hi hiv).1
      | right i =>
        rcases i with ⟨_ | _ | i, hi⟩
        · change cC.workTapes v = (inCfg true (tm₂.initCfg y) x).workTapes (Fin.natAdd k₂ 0)
          rw [inCfg_workTapes_vip, hcC]
          simp only [update_of_ne hfv.symm, hcB, update_self]
        · change cC.workTapes fl = (inCfg true (tm₂.initCfg y) x).workTapes (Fin.natAdd k₂ 1)
          rw [inCfg_workTapes_flag, hcC]
          simp only [update_self]
        · omega
    · intro j
      induction j using Fin.addCases with
      | left i =>
        have hi : (Fin.castAddEmb k₁ (Fin.castAdd 2 i)).val ≤ k₂ + 1 := by simp; omega
        have hiv : Fin.castAddEmb k₁ (Fin.castAdd 2 i) ≠ v := by
          intro h; have := congrArg Fin.val h; simp [v, wordTape] at this; omega
        have hif : Fin.castAddEmb k₁ (Fin.castAdd 2 i) ≠ fl := by
          intro h; have := congrArg Fin.val h; simp [fl, flagTape] at this; omega
        rw [inCfg_workTapePos_castAdd, hcC]
        simp only [update_of_ne hif, hcB, update_of_ne hiv]
        exact (hAfree hi hiv).2
      | right i =>
        rcases i with ⟨_ | _ | i, hi⟩
        · change cC.workTapePos v =
            (inCfg true (tm₂.initCfg y) x).workTapePos (Fin.natAdd k₂ 0)
          rw [inCfg_workTapePos_natAdd, hcC]
          simp [update_of_ne hfv.symm, hcB, MultiTapeNTM.initCfg]
        · change cC.workTapePos fl =
            (inCfg true (tm₂.initCfg y) x).workTapePos (Fin.natAdd k₂ 1)
          rw [inCfg_workTapePos_natAdd, hcC]
          simp [MultiTapeNTM.initCfg]
        · omega
  -- The five runs compose.
  have hAh' : pA.last.Halted := by rw [hAl']; exact hh₁
  obtain ⟨p₁, hp₁h, hp₁l, hp₁len, -, -⟩ :=
    exists_runPath_seq (tm₀ := A) (tm₁ := B) (p₀ := pA) (p₁ := pB) hAh' (by rw [hAl']; rfl)
  obtain ⟨p₂, hp₂h, hp₂l, hp₂len, -, -⟩ :=
    exists_runPath_seq (tm₀ := A.seq B) (tm₁ := C) (p₀ := p₁) (p₁ := pC)
      (by rw [hp₁l, hBl]; rfl) (by rw [hp₁l, hBl]; rfl)
  obtain ⟨p₃, hp₃h, hp₃l, hp₃len, -, -⟩ :=
    exists_runPath_seq (tm₀ := (A.seq B).seq C) (tm₁ := D) (p₀ := p₂) (p₁ := pD)
      (by rw [hp₂l, hCl]; rfl) (by rw [hp₂l, hCl, hDh]; rfl)
  obtain ⟨p₄, hp₄h, hp₄l, hp₄len, -, -⟩ :=
    exists_runPath_seq (tm₀ := ((A.seq B).seq C).seq D) (tm₁ := E) (p₀ := p₃) (p₁ := pE)
      (by rw [hp₃l, hDl']; rfl) (by rw [hp₃l, hDl', hEh]; rfl)
  have hhead : p₄.head = ((((A.seq B).seq C).seq D).seq E).initCfg x := by
    rw [hp₄h, hp₃h, hp₂h, hp₁h, hAh]
    rfl
  have hrun := (runPath_last_eq_runFrom p₄).symm.trans hp₄l
  rw [hhead, hEl] at hrun
  have hhalt : ((((((A.seq B).seq C).seq D).seq E).runFrom
      (((((A.seq B).seq C).seq D).seq E).initCfg x) p₄.length)).Halted := by
    rw [hrun]
    change Option.map Sum.inr c₂.state = none
    rw [hh₂]
    rfl
  have hout : ((((((A.seq B).seq C).seq D).seq E).runFrom
      (((((A.seq B).seq C).seq D).seq E).initCfg x) p₄.length)).output = z := by
    rw [hrun]
    exact ho₂
  refine ⟨⟨p₄.length, hhalt, hout⟩, (runsInTime_of_halted hhalt).mono ?_⟩
  have hBlen : pB.length = y.length + 2 := rfl
  have hClen : pC.length = 2 := rfl
  have hElen : pE.length = t₂ := rfl
  have hDlen' : pD.length ≤ t₁ + 2 := by
    rw [hDlen]
    have : cC.inputPos = c₁.inputPos := rfl
    rw [this]
    omega
  have hAlen' : pA.length = t₁ := hAlen
  omega

end Cslib.UniformRefutersWanted.Internal
