/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.Relabel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.PSPACEL.Internal.OneTape

open _root_.Turing Cslib.Turing.MultiTapeTM

-- ---------------------------------------------------------------------------
-- 1. Head-position bound from visited-cell space
-- ---------------------------------------------------------------------------

private lemma step_pos_range {k : ℕ} {Symbol State : Type*} {x : List Symbol}
    (tm : MultiTapeTM k Symbol State) (i : Fin k) :
    ∀ (t : ℕ) (z : ℤ),
      (0 ≤ z ∧ z ≤ (tm.runFrom (tm.initCfg x) t).workTapePos i) ∨
      ((tm.runFrom (tm.initCfg x) t).workTapePos i ≤ z ∧ z ≤ 0) →
      z ∈ tm.visitedByTapeHead (tm.initCfg x) t i := by
  intro t
  induction t with
  | zero =>
    intro z hz
    have h0 : (tm.runFrom (tm.initCfg x) 0).workTapePos i = 0 := rfl
    rw [h0] at hz
    have hze : z = 0 := by omega
    subst hze
    exact Finset.mem_image.mpr ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_univ _, rfl⟩
  | succ t ih =>
    intro z hz
    have hprev : tm.visitedByTapeHead (tm.initCfg x) t i ⊆
        tm.visitedByTapeHead (tm.initCfg x) (t + 1) i := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨n, _, rfl⟩
      exact Finset.mem_image.mpr ⟨⟨n.val, by omega⟩, Finset.mem_univ _, rfl⟩
    have hcur : (tm.runFrom (tm.initCfg x) (t + 1)).workTapePos i ∈
        tm.visitedByTapeHead (tm.initCfg x) (t + 1) i :=
      Finset.mem_image.mpr ⟨⟨t + 1, Nat.lt_succ_self _⟩, Finset.mem_univ _, rfl⟩
    set p := (tm.runFrom (tm.initCfg x) t).workTapePos i
    set p' := (tm.runFrom (tm.initCfg x) (t + 1)).workTapePos i
    have hdiff : |p' - p| ≤ 1 := by
      have hsucc : p' = (tm.step (tm.runFrom (tm.initCfg x) t)).workTapePos i := by
        simp [p', MultiTapeTM.runFrom_succ]
      rw [hsucc]
      cases hq : (tm.runFrom (tm.initCfg x) t).state with
      | none => rw [MultiTapeTM.step_of_halt hq]; simp [p]
      | some q =>
        rw [MultiTapeTM.step_of_state hq]
        exact workTapePos_apply_le _ _ i
    have hstep : p' = p - 1 ∨ p' = p ∨ p' = p + 1 := by
      rw [abs_le] at hdiff
      omega
    by_cases hze : z = p'
    · exact hze ▸ hcur
    · apply hprev (ih z ?_)
      rcases hstep with hp | hp | hp <;> omega

lemma natAbs_workTapePos_lt_spaceUsed {k : ℕ} {Symbol State : Type*} {x : List Symbol}
    {tm : MultiTapeTM k Symbol State} {s : ℕ} (hs : tm.RunsInSpace x s)
    (t : ℕ) (i : Fin k) :
    ((tm.runFrom (tm.initCfg x) t).workTapePos i).natAbs < s := by
  set p := (tm.runFrom (tm.initCfg x) t).workTapePos i
  have hsub : Finset.Icc (min 0 p) (max 0 p) ⊆ tm.visitedByTapeHead (tm.initCfg x) t i := by
    intro z hz
    rw [Finset.mem_Icc] at hz
    apply step_pos_range tm i t z
    rcases le_total 0 p with h | h
    · rw [min_eq_left h, max_eq_right h] at hz; exact Or.inl hz
    · rw [min_eq_right h, max_eq_left h] at hz; exact Or.inr hz
  have hcard : p.natAbs + 1 ≤ tm.spaceUsedByTape (tm.initCfg x) t i := by
    have hc := Finset.card_le_card hsub
    rw [Int.card_Icc] at hc
    have hlen : (max 0 p + 1 - min 0 p).toNat = p.natAbs + 1 := by omega
    rwa [hlen] at hc
  have hsum : tm.spaceUsedByTape (tm.initCfg x) t i ≤ tm.spaceUsed (tm.initCfg x) t :=
    Finset.single_le_sum (f := fun j => tm.spaceUsedByTape (tm.initCfg x) t j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hsp : tm.spaceUsed (tm.initCfg x) t ≤ s :=
    (runsInSpace_iff_forall_spaceUsed_le.mp hs) t
  omega

-- ---------------------------------------------------------------------------
-- 2. Zero-tape to one-tape lift
-- ---------------------------------------------------------------------------

private noncomputable def liftZero {State : Type} (tm : MultiTapeTM 0 Bool State) :
    MultiTapeTM 1 Bool State :=
  MultiTapeTM.ofTr tm.q₀ fun q a _ =>
    let act := tm.tr q a Fin.elim0
    ⟨act.inputTape, fun _ => (none, 0), act.output, act.state⟩

private lemma liftZero_runFrom {State : Type} (tm : MultiTapeTM 0 Bool State) (x : List Bool)
    (t : ℕ) :
    let c := tm.runFrom (tm.initCfg x) t
    let d := (liftZero tm).runFrom ((liftZero tm).initCfg x) t
    d.state = c.state ∧ d.inputPos = c.inputPos ∧ d.output = c.output ∧
      d.workTapePos 0 = 0 := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨hst, hin, hout, hpos⟩ := ih
    dsimp only
    rw [MultiTapeTM.runFrom_succ, MultiTapeTM.runFrom_succ]
    set c := tm.runFrom (tm.initCfg x) t
    set d := (liftZero tm).runFrom ((liftZero tm).initCfg x) t
    cases hq : c.state with
    | none =>
      have hq' : d.state = none := hst.trans hq
      rw [MultiTapeTM.step_of_halt hq, MultiTapeTM.step_of_halt hq']
      exact ⟨hst, hin, hout, hpos⟩
    | some q =>
      have hq' : d.state = some q := hst.trans hq
      rw [MultiTapeTM.step_of_state hq, MultiTapeTM.step_of_state hq']
      have hsym : d.inputSymbol = c.inputSymbol := by
        unfold Cfg.inputSymbol; simp only [hin]
      have hw : c.workTapeSymbols = Fin.elim0 := funext fun i => i.elim0
      have htr : (liftZero tm).tr q d.inputSymbol d.workTapeSymbols =
          ⟨(tm.tr q c.inputSymbol c.workTapeSymbols).inputTape, fun _ => (none, 0),
            (tm.tr q c.inputSymbol c.workTapeSymbols).output,
            (tm.tr q c.inputSymbol c.workTapeSymbols).state⟩ := by
        rw [liftZero, MultiTapeTM.tr_ofTr, hsym, hw]
      rw [htr]
      exact ⟨rfl, by simp [Action.apply, hin], by simp [Action.apply, hout],
        by simp [Action.apply, hpos]⟩

private lemma exists_one_tape_zero {State : Type} [Finite State]
    (tm : MultiTapeTM 0 Bool State) {L : Set (List Bool)} {s t : ℕ → ℕ}
    (hd : Decides tm L) (ht : TimeBoundedBy tm t) :
    ∃ (tm₁ : MultiTapeTM 1 Bool State),
      Decides tm₁ L ∧ SpaceBoundedBy tm₁ (fun n => 0 * s n + 1) ∧ TimeBoundedBy tm₁ t := by
  refine ⟨liftZero tm, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · obtain ⟨u, hu, ho⟩ := hd x
    obtain ⟨hst, _, hout, _⟩ := liftZero_runFrom tm x u
    exact ⟨u, hst.trans hu, hout.trans ho⟩
  · rw [runsInSpace_iff_forall_spaceUsed_le]
    intro u
    change ∑ i : Fin 1, ((liftZero tm).visitedByTapeHead ((liftZero tm).initCfg x) u i).card ≤ _
    rw [Fin.sum_univ_one]
    have hsub : (liftZero tm).visitedByTapeHead ((liftZero tm).initCfg x) u 0 ⊆ {0} := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨n, _, rfl⟩
      exact Finset.mem_singleton.mpr (liftZero_runFrom tm x n).2.2.2
    exact (Finset.card_le_card hsub).trans (by simp)
  · rw [runsInTime_iff_halted]
    exact (liftZero_runFrom tm x (t x.length)).1.trans (halted_runFrom_of_runsInTime (ht x))

-- ---------------------------------------------------------------------------
-- 3. Multi-tape to one-work-tape simulation for k ≥ 1
-- ---------------------------------------------------------------------------

private def encSym : Option Bool → Bool × Bool
  | none => (false, false)
  | some false => (true, false)
  | some true => (true, true)

private def decSym (b1 b2 : Bool) : Option Bool :=
  if b1 then some b2 else none

private lemma decSym_encSym (o : Option Bool) : decSym (encSym o).1 (encSym o).2 = o := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

private abbrev WorkAct (k : ℕ) := Fin k → Option (Option Bool) × SignType

private def applySymWrite (old : Option Bool) (w : Option (Option Bool)) : Option Bool :=
  match w with
  | none => old
  | some s => s

private inductive Phase (k : ℕ) (State : Type)
  | init0 (i : Fin (k + 1))
  | init1 (i : Fin k)
  | init2 (i : Fin k)
  | initRew
  | read0 (q : State) (acc : Fin k → Option Bool) (i : Fin (k + 1))
  | read1 (q : State) (acc : Fin k → Option Bool) (i : Fin k) (h : Bool)
  | read2 (q : State) (acc : Fin k → Option Bool) (i : Fin k) (h b1 : Bool)
  | rewind (q' : State) (wact : WorkAct k)
  | upd0 (q' : State) (wact : WorkAct k) (carry : Fin k → Bool) (i : Fin (k + 1))
  | upd1 (q' : State) (wact : WorkAct k) (carry : Fin k → Bool) (i : Fin k) (h : Bool)
  | upd2 (q' : State) (wact : WorkAct k) (carry : Fin k → Bool) (i : Fin k) (h : Bool)
  | extR0 (q' : State) (wact : WorkAct k) (carry : Fin k → Bool) (i : Fin (k + 1))
  | extR1 (q' : State) (wact : WorkAct k) (carry : Fin k → Bool) (i : Fin k)
  | extR2 (q' : State) (wact : WorkAct k) (carry : Fin k → Bool) (i : Fin k)
  | neg2 (q' : State) (wact : WorkAct k) (carry : Fin k → Bool) (i : Fin (k + 1))
  | neg1 (q' : State) (wact : WorkAct k) (carry : Fin k → Bool) (i : Fin k)
  | neg0 (q' : State) (wact : WorkAct k) (carry : Fin k → Bool) (i : Fin k)
  | extL2 (q' : State) (wact : WorkAct k) (carry : Fin k → Bool) (i : Fin (k + 1))
  | extL1 (q' : State) (wact : WorkAct k) (carry : Fin k → Bool) (i : Fin k)
  | extL0 (q' : State) (wact : WorkAct k) (carry : Fin k → Bool) (i : Fin k)

private instance instFinitePhase {k : ℕ} {State : Type} [Finite State] :
    Finite (Phase k State) := by
  let enc : Phase k State →
      Fin 20 × Option State × Option (Fin k → Option Bool) × Option (WorkAct k) ×
      Option (Fin k → Bool) × Option (Fin (k + 1)) × Bool × Bool
    | .init0 i => (0, none, none, none, none, some i, false, false)
    | .init1 i => (1, none, none, none, none, some i.castSucc, false, false)
    | .init2 i => (2, none, none, none, none, some i.castSucc, false, false)
    | .initRew => (3, none, none, none, none, none, false, false)
    | .read0 q acc i => (4, some q, some acc, none, none, some i, false, false)
    | .read1 q acc i h => (5, some q, some acc, none, none, some i.castSucc, h, false)
    | .read2 q acc i h b1 => (6, some q, some acc, none, none, some i.castSucc, h, b1)
    | .rewind q' wact => (7, some q', none, some wact, none, none, false, false)
    | .upd0 q' wact c i => (8, some q', none, some wact, some c, some i, false, false)
    | .upd1 q' wact c i h => (9, some q', none, some wact, some c, some i.castSucc, h, false)
    | .upd2 q' wact c i h => (10, some q', none, some wact, some c, some i.castSucc, h, false)
    | .extR0 q' wact c i => (11, some q', none, some wact, some c, some i, false, false)
    | .extR1 q' wact c i => (12, some q', none, some wact, some c, some i.castSucc, false, false)
    | .extR2 q' wact c i => (13, some q', none, some wact, some c, some i.castSucc, false, false)
    | .neg2 q' wact c i => (14, some q', none, some wact, some c, some i, false, false)
    | .neg1 q' wact c i => (15, some q', none, some wact, some c, some i.castSucc, false, false)
    | .neg0 q' wact c i => (16, some q', none, some wact, some c, some i.castSucc, false, false)
    | .extL2 q' wact c i => (17, some q', none, some wact, some c, some i, false, false)
    | .extL1 q' wact c i => (18, some q', none, some wact, some c, some i.castSucc, false, false)
    | .extL0 q' wact c i => (19, some q', none, some wact, some c, some i.castSucc, false, false)
  have : Finite SignType := Finite.of_injective (fun s : SignType =>
    match s with | .neg => (0 : Fin 3) | .zero => 1 | .pos => 2)
    (by intro a b h; cases a <;> cases b <;> simp at h ⊢)
  exact Finite.of_injective enc fun a b h => by
    cases a <;> cases b <;>
      simp only [enc, Prod.mk.injEq, Option.some.injEq, Fin.castSucc_inj, Fin.reduceEq,
        false_and, and_false, reduceCtorEq] at h
    all_goals simp_all

private def mkAct {Q : Type} (q : Option Q) (dm : SignType := 0)
    (w : Option (Option Bool) := none) (wm : SignType := 0)
    (out : Option Bool := none) : Action 1 Bool Q :=
  ⟨dm, fun _ => (w, wm), out, q⟩

private def anyTrue {k : ℕ} (f : Fin k → Bool) : Bool :=
  decide (∃ i : Fin k, f i = true)

private noncomputable def simTr {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (ph : Phase k State) (inp : Option Bool) (w : Fin 1 → Option Bool) :
    Action 1 Bool (Phase k State) :=
  let sym := w 0
  match ph with
  | .init0 i =>
    if h : i.val < k then
      mkAct (some (.init1 ⟨i.val, h⟩)) (w := some (some true)) (wm := 1)
    else
      mkAct (some .initRew) (wm := -1)
  | .init1 i => mkAct (some (.init2 i)) (w := some (some false)) (wm := 1)
  | .init2 i => mkAct (some (.init0 ⟨i.val + 1, by omega⟩)) (w := some (some false)) (wm := 1)
  | .initRew =>
    match sym with
    | some _ => mkAct (some .initRew) (wm := -1)
    | none => mkAct (some (.read0 tm.q₀ (fun _ => none) 0)) (wm := 1)
  | .read0 q acc i =>
    if h : i.val < k then
      match sym with
      | none =>
        let act := tm.tr q inp acc
        match act.state with
        | none => mkAct none (dm := act.inputTape) (out := act.output)
        | some q' =>
          mkAct (some (.rewind q' act.workTapes)) (dm := act.inputTape) (wm := -1)
            (out := act.output)
      | some hb => mkAct (some (.read1 q acc ⟨i.val, h⟩ hb)) (wm := 1)
    else
      mkAct (some (.read0 q acc 0)) (wm := 0)
  | .read1 q acc i hb =>
    mkAct (some (.read2 q acc i hb (sym.getD false))) (wm := 1)
  | .read2 q acc i hb b1 =>
    let acc' := if hb then Function.update acc i (decSym b1 (sym.getD false)) else acc
    mkAct (some (.read0 q acc' ⟨i.val + 1, by omega⟩)) (wm := 1)
  | .rewind q' wact =>
    match sym with
    | some _ => mkAct (some (.rewind q' wact)) (wm := -1)
    | none => mkAct (some (.upd0 q' wact (fun _ => false) 0)) (wm := 1)
  | .upd0 q' wact carry i =>
    if h : i.val < k then
      match sym with
      | none =>
        if anyTrue carry then
          mkAct (some (.extR0 q' wact carry 0)) (wm := 0)
        else
          mkAct (some (.neg2 q' wact (fun _ => false) ⟨k, Nat.lt_succ_self k⟩)) (wm := -1)
      | some hb =>
        let j : Fin k := ⟨i.val, h⟩
        let mov := (wact j).2
        let newH := if carry j then true else if hb && (mov == .pos) then false else hb
        let carry' :=
          if carry j then Function.update carry j false
          else if hb && (mov == .pos) then Function.update carry j true
          else carry
        mkAct (some (.upd1 q' wact carry' j hb)) (w := some (some newH)) (wm := 1)
    else
      mkAct (some (.upd0 q' wact carry 0)) (wm := 0)
  | .upd1 q' wact carry j hb =>
    let wbit :=
      if hb then match (wact j).1 with
        | none => none
        | some s => some (some (encSym s).1)
      else none
    mkAct (some (.upd2 q' wact carry j hb)) (w := wbit) (wm := 1)
  | .upd2 q' wact carry j hb =>
    let wbit :=
      if hb then match (wact j).1 with
        | none => none
        | some s => some (some (encSym s).2)
      else none
    mkAct (some (.upd0 q' wact carry ⟨j.val + 1, by omega⟩)) (w := wbit) (wm := 1)
  | .extR0 q' wact carry i =>
    if h : i.val < k then
      let j : Fin k := ⟨i.val, h⟩
      mkAct (some (.extR1 q' wact carry j)) (w := some (some (carry j))) (wm := 1)
    else
      mkAct (some (.neg2 q' wact (fun _ => false) ⟨k, Nat.lt_succ_self k⟩)) (wm := -1)
  | .extR1 q' wact carry j =>
    mkAct (some (.extR2 q' wact carry j)) (w := some (some false)) (wm := 1)
  | .extR2 q' wact carry j =>
    mkAct (some (.extR0 q' wact carry ⟨j.val + 1, by omega⟩)) (w := some (some false)) (wm := 1)
  | .neg2 q' wact carry i =>
    if h : 0 < i.val then
      match sym with
      | none =>
        if anyTrue carry then
          mkAct (some (.extL2 q' wact carry ⟨k, Nat.lt_succ_self k⟩)) (wm := 0)
        else
          mkAct (some (.read0 q' (fun _ => none) 0)) (wm := 1)
      | some _ => mkAct (some (.neg1 q' wact carry ⟨i.val - 1, by omega⟩)) (wm := -1)
    else
      mkAct (some (.neg2 q' wact carry ⟨k, Nat.lt_succ_self k⟩)) (wm := 0)
  | .neg1 q' wact carry j =>
    mkAct (some (.neg0 q' wact carry j)) (wm := -1)
  | .neg0 q' wact carry j =>
    let hb := sym.getD false
    let mov := (wact j).2
    let newH := if carry j then true else if hb && (mov == .neg) then false else hb
    let carry' :=
      if carry j then Function.update carry j false
      else if hb && (mov == .neg) then Function.update carry j true
      else carry
    mkAct (some (.neg2 q' wact carry' ⟨j.val, by omega⟩)) (w := some (some newH)) (wm := -1)
  | .extL2 q' wact carry i =>
    if h : 0 < i.val then
      mkAct (some (.extL1 q' wact carry ⟨i.val - 1, by omega⟩)) (w := some (some false)) (wm := -1)
    else
      mkAct (some (.read0 q' (fun _ => none) 0)) (wm := 1)
  | .extL1 q' wact carry j =>
    mkAct (some (.extL0 q' wact carry j)) (w := some (some false)) (wm := -1)
  | .extL0 q' wact carry j =>
    mkAct (some (.extL2 q' wact carry ⟨j.val, by omega⟩)) (w := some (some (carry j))) (wm := -1)

private noncomputable def simTM {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) :
    MultiTapeTM 1 Bool (Phase k State) :=
  MultiTapeTM.ofTr (.init0 0) (simTr tm)

-- ---------------------------------------------------------------------------
-- 4. Tape encoding and bounded-walk predicate
-- ---------------------------------------------------------------------------

private def blockCell {k : ℕ} (pos : Fin k → ℤ) (tapes : Fin k → ℤ → Option Bool)
    (z : ℤ) (i : Fin k) : Fin 3 → Bool
  | ⟨0, _⟩ => decide (pos i = z)
  | ⟨1, _⟩ => (encSym (tapes i z)).1
  | ⟨2, _⟩ => (encSym (tapes i z)).2

private def HoldsGrid (k : ℕ) (L R : ℤ) (pos : Fin k → ℤ) (tapes : Fin k → ℤ → Option Bool)
    (tape : ℤ → Option Bool) : Prop :=
  (∀ z : ℤ, L ≤ z → z ≤ R → ∀ (i : Fin k) (r : Fin 3),
    tape (3 * (k : ℤ) * z + 3 * (i.val : ℤ) + (r.val : ℤ)) = some (blockCell pos tapes z i r)) ∧
  (∀ p : ℤ, p < 3 * (k : ℤ) * L ∨ 3 * (k : ℤ) * (R + 1) ≤ p → tape p = none)

private def RunInRange {Q : Type} (M : MultiTapeTM 1 Bool Q) {x : List Bool}
    (lo hi : ℤ) (c d : Cfg 1 Bool Q x) : Prop :=
  ∃ u : ℕ, M.runFrom c u = d ∧ ∀ j ≤ u, lo ≤ (M.runFrom c j).workTapePos 0 ∧
    (M.runFrom c j).workTapePos 0 ≤ hi

private lemma runInRange_refl {Q : Type} {M : MultiTapeTM 1 Bool Q} {x : List Bool}
    {lo hi : ℤ} {c : Cfg 1 Bool Q x} (hlo : lo ≤ c.workTapePos 0) (hhi : c.workTapePos 0 ≤ hi) :
    RunInRange M lo hi c c :=
  ⟨0, rfl, fun j hj => by obtain rfl : j = 0 := Nat.le_zero.mp hj; exact ⟨hlo, hhi⟩⟩

private lemma runInRange_step {Q : Type} {M : MultiTapeTM 1 Bool Q} {x : List Bool}
    {lo hi : ℤ} {c d : Cfg 1 Bool Q x} (hstep : M.step c = d)
    (hc1 : lo ≤ c.workTapePos 0) (hc2 : c.workTapePos 0 ≤ hi)
    (hd1 : lo ≤ d.workTapePos 0) (hd2 : d.workTapePos 0 ≤ hi) :
    RunInRange M lo hi c d := by
  refine ⟨1, hstep, fun j hj => ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
  · exact ⟨hc1, hc2⟩
  · simpa [MultiTapeTM.runFrom, hstep] using ⟨hd1, hd2⟩

private lemma runInRange_trans {Q : Type} {M : MultiTapeTM 1 Bool Q} {x : List Bool}
    {lo hi : ℤ} {c d e : Cfg 1 Bool Q x}
    (h1 : RunInRange M lo hi c d) (h2 : RunInRange M lo hi d e) :
    RunInRange M lo hi c e := by
  obtain ⟨u1, hu1, hb1⟩ := h1
  obtain ⟨u2, hu2, hb2⟩ := h2
  refine ⟨u1 + u2, by rw [MultiTapeTM.runFrom_add, hu1, hu2], fun j hj => ?_⟩
  rcases le_or_gt j u1 with hju | hju
  · exact hb1 j hju
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hju.le
    rw [MultiTapeTM.runFrom_add, hu1]
    exact hb2 m (by omega)

private lemma runInRange_mono {Q : Type} {M : MultiTapeTM 1 Bool Q} {x : List Bool}
    {lo hi lo' hi' : ℤ} {c d : Cfg 1 Bool Q x}
    (h : RunInRange M lo hi c d) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    RunInRange M lo' hi' c d := by
  obtain ⟨u, hu, hb⟩ := h
  exact ⟨u, hu, fun j hj => ⟨hlo.trans (hb j hj).1, (hb j hj).2.trans hhi⟩⟩

private abbrev cfg1 {Q : Type} {x : List Bool} (q : Option Q) (ip : Fin (x.length + 2))
    (tape : ℤ → Option Bool) (pos : ℤ) (out : List Bool) : Cfg 1 Bool Q x :=
  ⟨q, ip, fun _ => tape, fun _ => pos, out⟩

private lemma runInRange_refl1 {Q : Type} {M : MultiTapeTM 1 Bool Q} {x : List Bool}
    {lo hi : ℤ} {q : Option Q} {ip : Fin (x.length + 2)}
    {t : ℤ → Option Bool} {p : ℤ} {o : List Bool}
    (h1 : lo ≤ p) (h2 : p ≤ hi) :
    RunInRange M lo hi (cfg1 q ip t p o) (cfg1 q ip t p o) :=
  runInRange_refl h1 h2

private lemma runInRange_step1 {Q : Type} {M : MultiTapeTM 1 Bool Q} {x : List Bool}
    {lo hi : ℤ} {q1 q2 : Option Q} {ip1 ip2 : Fin (x.length + 2)}
    {t1 t2 : ℤ → Option Bool} {p1 p2 : ℤ} {o1 o2 : List Bool}
    (hstep : M.step (cfg1 q1 ip1 t1 p1 o1) = cfg1 q2 ip2 t2 p2 o2)
    (h1 : lo ≤ p1) (h2 : p1 ≤ hi) (h3 : lo ≤ p2) (h4 : p2 ≤ hi) :
    RunInRange M lo hi (cfg1 q1 ip1 t1 p1 o1) (cfg1 q2 ip2 t2 p2 o2) :=
  runInRange_step hstep h1 h2 h3 h4

private lemma step_cfg1 {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) {x : List Bool}
    (ph : Phase k State) (ip : Fin (x.length + 2)) (tape : ℤ → Option Bool) (pos : ℤ)
    (out : List Bool) :
    (simTM tm).step (cfg1 (some ph) ip tape pos out) =
      let a := simTr tm ph (cfg1 (some ph) ip tape pos out).inputSymbol (fun _ => tape pos)
      cfg1 a.state (moveInputPos ip a.inputTape)
        (match (a.workTapes 0).1 with
          | none => tape
          | some s => Function.update tape pos s)
        (pos + (a.workTapes 0).2) (out ++ a.output.toList) := by
  rw [simTM, MultiTapeTM.step_of_state rfl, MultiTapeTM.tr_ofTr]
  have hw : (cfg1 (some ph) ip tape pos out).workTapeSymbols = fun _ => tape pos := by
    funext i; fin_cases i; rfl
  rw [hw]
  apply Cfg.ext <;> try rfl
  · funext i; rw [Subsingleton.elim i 0]
    cases h : ((simTr tm ph (cfg1 (some ph) ip tape pos out).inputSymbol
        (fun _ => tape pos)).workTapes 0).1 <;> simp [Action.apply, h]
  · funext i; rw [Subsingleton.elim i 0]; rfl

-- ---------------------------------------------------------------------------
-- 5. Generic rewind and single-block helpers
-- ---------------------------------------------------------------------------

private lemma rewind_walk {k : ℕ} {State : Type} {x : List Bool} (tm : MultiTapeTM k Bool State)
    (phRew phNext : Phase k State)
    (hstepSome : ∀ (ip : Fin (x.length + 2)) (tape : ℤ → Option Bool) (pos : ℤ) (out : List Bool)
      (b : Bool), tape pos = some b →
      (simTM tm).step (cfg1 (some phRew) ip tape pos out) =
        cfg1 (some phRew) ip tape (pos - 1) out)
    (hstepNone : ∀ (ip : Fin (x.length + 2)) (tape : ℤ → Option Bool) (pos : ℤ) (out : List Bool),
      tape pos = none →
      (simTM tm).step (cfg1 (some phRew) ip tape pos out) =
        cfg1 (some phNext) ip tape (pos + 1) out)
    (ip : Fin (x.length + 2)) (tape : ℤ → Option Bool) (out : List Bool)
    (lo hi : ℤ) (hlohi : lo ≤ hi) (hblank : tape (lo - 1) = none)
    (hsome : ∀ p : ℤ, lo ≤ p → p ≤ hi → (tape p).isSome) :
    ∀ (d : ℕ) (p : ℤ), p = lo - 1 + (d : ℤ) → p ≤ hi →
      RunInRange (simTM tm) (lo - 1) hi
        (cfg1 (some phRew) ip tape p out) (cfg1 (some phNext) ip tape lo out) := by
  intro d
  induction d with
  | zero =>
    intro p hp hle
    have hpe : p = lo - 1 := by omega
    subst hpe
    have hs := hstepNone ip tape (lo - 1) out hblank
    have hadd : lo - 1 + 1 = lo := by omega
    rw [hadd] at hs
    exact runInRange_step1 hs le_rfl (by omega) (by omega) hlohi
  | succ d ih =>
    intro p hp hle
    have hge : lo ≤ p := by omega
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hsome p hge hle)
    have hs := hstepSome ip tape p out b hb
    exact runInRange_trans
      (runInRange_step1 hs (by omega) (by omega) (by omega) (by omega))
      (ih (p - 1) (by omega) (by omega))

private lemma holdsGrid_isSome {k : ℕ} (hk : 0 < k) {L R : ℤ} {pos : Fin k → ℤ}
    {tapes : Fin k → ℤ → Option Bool} {tape : ℤ → Option Bool}
    (hgrid : HoldsGrid k L R pos tapes tape) {p : ℤ}
    (h1 : 3 * (k : ℤ) * L ≤ p) (h2 : p ≤ 3 * (k : ℤ) * (R + 1) - 1) : (tape p).isSome := by
  have hLR : L ≤ R := by nlinarith
  set off := (p - 3 * (k : ℤ) * L).toNat
  have hoff : p = 3 * (k : ℤ) * L + (off : ℤ) := by omega
  set dz := off / (3 * k)
  set rem := off % (3 * k)
  have hmul : (3 * (k : ℤ)) * ((R + 1 - L).toNat : ℤ) = 3 * (k : ℤ) * (R + 1 - L) := by
    rw [Int.toNat_of_nonneg (by omega)]
  have hoff_lt : off < (R + 1 - L).toNat * (3 * k) := by
    have : (off : ℤ) < 3 * (k : ℤ) * (R + 1 - L) := by linarith
    have : (off : ℤ) < ((R + 1 - L).toNat * (3 * k) : ℕ) := by
      push_cast; rw [mul_comm, hmul]; exact this
    exact_mod_cast this
  have hdz_lt : dz < (R + 1 - L).toNat := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hdz : L + (dz : ℤ) ≤ R := by
    have : (dz : ℤ) < ((R + 1 - L).toNat : ℤ) := by exact_mod_cast hdz_lt
    rw [Int.toNat_of_nonneg (by omega)] at this
    omega
  have hrem_lt : rem < 3 * k := Nat.mod_lt _ (by omega)
  have hi : rem / 3 < k := by omega
  have hr : rem % 3 < 3 := Nat.mod_lt _ (by decide)
  have hpe : 3 * (k : ℤ) * (L + (dz : ℤ)) + 3 * ((rem / 3 : ℕ) : ℤ) + ((rem % 3 : ℕ) : ℤ) = p := by
    have hdiv : 3 * k * dz + rem = off := Nat.div_add_mod off (3 * k)
    have hdiv3 : 3 * (rem / 3) + rem % 3 = rem := Nat.div_add_mod rem 3
    have hdivZ : (3 * (k : ℤ)) * (dz : ℤ) + (rem : ℤ) = (off : ℤ) := by exact_mod_cast hdiv
    have hdiv3Z : 3 * ((rem / 3 : ℕ) : ℤ) + ((rem % 3 : ℕ) : ℤ) = (rem : ℤ) := by
      exact_mod_cast hdiv3
    linarith
  have hc := hgrid.1 (L + (dz : ℤ)) (by linarith [Int.natCast_nonneg dz]) hdz
    ⟨rem / 3, hi⟩ ⟨rem % 3, hr⟩
  rw [hpe] at hc; simp [hc]

-- Phase A: init0 loop 0 .. k, then step left into initRew, then rewind to 0
private lemma init_loop {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) {x : List Bool}
    (ip : Fin (x.length + 2)) (out : List Bool) :
    ∀ (rem m : ℕ) (hm : m + rem = k) (tape : ℤ → Option Bool),
      (∀ p : ℤ, p < 0 ∨ 3 * (m : ℤ) ≤ p → tape p = none) →
      (∀ (j : Fin k), j.val < m → ∀ (r : Fin 3),
        tape (3 * (j.val : ℤ) + (r.val : ℤ)) =
          some (blockCell (fun _ => (0 : ℤ)) (fun _ _ => none) 0 j r)) →
      ∃ tape' : ℤ → Option Bool,
        RunInRange (simTM tm) 0 (3 * (k : ℤ))
          (cfg1 (some (.init0 ⟨m, by omega⟩)) ip tape (3 * (m : ℤ)) out)
          (cfg1 (some (.init0 ⟨k, Nat.lt_succ_self k⟩)) ip tape' (3 * (k : ℤ)) out) ∧
        HoldsGrid k 0 0 (fun _ => 0) (fun _ _ => none) tape' := by
  intro rem
  induction rem with
  | zero =>
    intro m hm tape hnone hprev
    have hmk : m = k := by omega
    subst hmk
    refine ⟨tape, runInRange_refl1 (by omega) le_rfl, ?_, ?_⟩
    · intro z h1 h2 j r
      have hz : z = 0 := by omega
      subst hz
      simpa using hprev j j.isLt r
    · intro p hp; exact hnone p (by omega)
  | succ rem ih =>
    intro m hm tape hnone hprev
    have hlt : m < k := by omega
    set t1 := Function.update tape (3 * (m : ℤ)) (some true)
    set t2 := Function.update t1 (3 * (m : ℤ) + 1) (some false)
    set t3 := Function.update t2 (3 * (m : ℤ) + 2) (some false)
    have s1 : (simTM tm).step (cfg1 (some (.init0 ⟨m, by omega⟩)) ip tape (3 * (m : ℤ)) out) =
        cfg1 (some (.init1 ⟨m, hlt⟩)) ip t1 (3 * (m : ℤ) + 1) out := by
      rw [step_cfg1]; simp [simTr, mkAct, hlt, t1]
    have s2 : (simTM tm).step (cfg1 (some (.init1 ⟨m, hlt⟩)) ip t1 (3 * (m : ℤ) + 1) out) =
        cfg1 (some (.init2 ⟨m, hlt⟩)) ip t2 (3 * (m : ℤ) + 2) out := by
      rw [step_cfg1]; simp [simTr, mkAct, t2]; ring_nf
    have s3 : (simTM tm).step (cfg1 (some (.init2 ⟨m, hlt⟩)) ip t2 (3 * (m : ℤ) + 2) out) =
        cfg1 (some (.init0 ⟨m + 1, by omega⟩)) ip t3 (3 * ((m + 1 : ℕ) : ℤ)) out := by
      rw [step_cfg1]; simp [simTr, mkAct, t3]; ring_nf
    obtain ⟨tape', hrun, hgrid⟩ := ih (m + 1) (by omega) t3
      (fun p hp => by
        simp only [t3, t2, t1, Function.update_of_ne (show p ≠ 3 * (m : ℤ) + 2 by omega),
          Function.update_of_ne (show p ≠ 3 * (m : ℤ) + 1 by omega),
          Function.update_of_ne (show p ≠ 3 * (m : ℤ) by omega)]
        exact hnone p (by omega))
      (fun j hj r => by
        by_cases hjm : j.val < m
        · simp only [t3, t2, t1,
            Function.update_of_ne (show 3 * (j.val : ℤ) + (r.val : ℤ) ≠ 3 * (m : ℤ) + 2 by omega),
            Function.update_of_ne (show 3 * (j.val : ℤ) + (r.val : ℤ) ≠ 3 * (m : ℤ) + 1 by omega),
            Function.update_of_ne (show 3 * (j.val : ℤ) + (r.val : ℤ) ≠ 3 * (m : ℤ) by omega)]
          exact hprev j hjm r
        · have hje : j.val = m := by omega
          rw [hje]; fin_cases r <;> simp [t3, t2, t1, blockCell, encSym, Function.update_of_ne])
    exact ⟨tape', runInRange_trans (runInRange_step1 s1 (by omega) (by omega) (by omega) (by omega))
      (runInRange_trans (runInRange_step1 s2 (by omega) (by omega) (by omega) (by omega))
        (runInRange_trans (runInRange_step1 s3 (by omega) (by omega) (by omega) (by omega)) hrun)),
      hgrid⟩

private lemma init_run {k : ℕ} (hk : 0 < k) {State : Type} (tm : MultiTapeTM k Bool State)
    (x : List Bool) :
    ∃ tape : ℤ → Option Bool,
      RunInRange (simTM tm) (-1) (3 * (k : ℤ))
        ((simTM tm).initCfg x)
        (cfg1 (some (.read0 tm.q₀ (fun _ => none) 0)) 1 tape 0 []) ∧
      HoldsGrid k 0 0 (fun _ => 0) (fun _ _ => none) tape := by
  have hinit : (simTM tm).initCfg x = cfg1 (some (.init0 0)) 1 (fun _ => none) 0 [] := rfl
  rw [hinit]
  obtain ⟨tape, h1, hgrid⟩ := init_loop tm (x := x) 1 [] k 0 (by omega) (fun _ => none)
    (fun _ _ => rfl) (fun j hj => by omega)
  simp only [Nat.cast_zero, mul_zero] at h1
  have hs : (simTM tm).step (cfg1 (x := x) (some (.init0 ⟨k, Nat.lt_succ_self k⟩)) 1 tape
      (3 * (k : ℤ)) []) =
      cfg1 (x := x) (some .initRew) 1 tape (3 * (k : ℤ) - 1) [] := by
    rw [step_cfg1]; simp [simTr, mkAct]; ring_nf
  have h2 := rewind_walk (x := x) tm .initRew (.read0 tm.q₀ (fun _ => none) 0)
    (fun ip t pos out b hb => by rw [step_cfg1]; simp [simTr, mkAct, hb]; ring_nf)
    (fun ip t pos out hb => by rw [step_cfg1]; simp [simTr, mkAct, hb])
    1 tape [] 0 (3 * (k : ℤ) - 1) (by omega) (by simpa using hgrid.2 (-1) (Or.inl (by omega)))
    (fun p hp1 hp2 => holdsGrid_isSome hk hgrid (by linarith) (by linarith))
    (3 * k) (3 * (k : ℤ) - 1) (by omega) le_rfl
  exact ⟨tape, runInRange_trans (runInRange_mono h1 (by omega) le_rfl)
    (runInRange_trans (runInRange_step1 hs (by omega) le_rfl (by omega) (by omega))
      (runInRange_mono h2 le_rfl (by omega))), hgrid⟩

-- Phase B: read one block L -> R
private lemma read_block_loop {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) {x : List Bool}
    (L R z : ℤ) (hLz : L ≤ z) (hzR : z ≤ R)
    (pos : Fin k → ℤ) (tapes : Fin k → ℤ → Option Bool) (tape : ℤ → Option Bool)
    (hgrid : HoldsGrid k L R pos tapes tape)
    (q : State) (ip : Fin (x.length + 2)) (out : List Bool) :
    ∀ (rem m : ℕ) (hm : m + rem = k) (acc : Fin k → Option Bool),
      RunInRange (simTM tm) (3 * (k : ℤ) * z) (3 * (k : ℤ) * (z + 1))
        (cfg1 (some (.read0 q acc ⟨m, by omega⟩)) ip tape (3 * (k : ℤ) * z + 3 * (m : ℤ)) out)
        (cfg1 (some (.read0 q (fun i => if m ≤ i.val ∧ pos i = z then tapes i z else acc i)
          ⟨k, Nat.lt_succ_self k⟩)) ip tape (3 * (k : ℤ) * (z + 1)) out) := by
  intro rem
  induction rem with
  | zero =>
    intro m hm acc
    have hmk : m = k := by omega
    subst hmk
    have heq : (fun i : Fin m => if m ≤ i.val ∧ pos i = z then tapes i z else acc i) = acc := by
      funext i; simp [show ¬ (m ≤ i.val ∧ pos i = z) by omega]
    rw [heq, show 3 * (m : ℤ) * z + 3 * (m : ℤ) = 3 * (m : ℤ) * (z + 1) by ring]
    exact runInRange_refl1 (by nlinarith) le_rfl
  | succ rem ih =>
    intro m hm acc
    have hlt : m < k := by omega
    set i : Fin k := ⟨m, hlt⟩
    have hc0 := hgrid.1 z hLz hzR i ⟨0, by decide⟩
    have hc1 := hgrid.1 z hLz hzR i ⟨1, by decide⟩
    have hc2 := hgrid.1 z hLz hzR i ⟨2, by decide⟩
    simp only [i, Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat] at hc0 hc1 hc2
    have s1 : (simTM tm).step (cfg1 (some (.read0 q acc ⟨m, by omega⟩)) ip tape
        (3 * (k : ℤ) * z + 3 * (m : ℤ)) out) =
        cfg1 (some (.read1 q acc i (decide (pos i = z)))) ip tape
        (3 * (k : ℤ) * z + 3 * (m : ℤ) + 1) out := by
      rw [step_cfg1]; simp [simTr, mkAct, hlt, hc0, blockCell, i]
    have s2 : (simTM tm).step (cfg1 (some (.read1 q acc i (decide (pos i = z)))) ip tape
        (3 * (k : ℤ) * z + 3 * (m : ℤ) + 1) out) =
        cfg1 (some (.read2 q acc i (decide (pos i = z)) (encSym (tapes i z)).1)) ip tape
        (3 * (k : ℤ) * z + 3 * (m : ℤ) + 2) out := by
      rw [step_cfg1]; simp [simTr, mkAct, hc1, blockCell, i]; ring_nf
    set acc' := if decide (pos i = z) then Function.update acc i (tapes i z) else acc
    have s3 : (simTM tm).step
        (cfg1 (some (.read2 q acc i (decide (pos i = z)) (encSym (tapes i z)).1)) ip tape
          (3 * (k : ℤ) * z + 3 * (m : ℤ) + 2) out) =
        cfg1 (some (.read0 q acc' ⟨m + 1, by omega⟩)) ip tape
        (3 * (k : ℤ) * z + 3 * ((m + 1 : ℕ) : ℤ)) out := by
      rw [step_cfg1]; simp [simTr, mkAct, hc2, blockCell, decSym_encSym, acc', i]; ring_nf
    have hrest := ih (m + 1) (by omega) acc'
    have hacc : (fun j : Fin k => if m + 1 ≤ j.val ∧ pos j = z then tapes j z else acc' j) =
        (fun j : Fin k => if m ≤ j.val ∧ pos j = z then tapes j z else acc j) := by
      funext j
      by_cases hjm : j.val = m
      · have hji : j = i := Fin.ext hjm
        subst hji; by_cases hp : pos i = z <;> simp [acc', hp, i]
      · have hne : j ≠ i := fun h => hjm (congrArg Fin.val h)
        have hne' : acc' j = acc j := by
          unfold acc'; split_ifs <;> simp [Function.update_of_ne hne]
        by_cases hj : m + 1 ≤ j.val
        · have hj' : m ≤ j.val := by omega
          by_cases hp : pos j = z <;> simp [hj, hj', hp, hne']
        · have hj' : ¬ (m ≤ j.val) := by omega
          simp [hj, hj', hne']
    rw [hacc] at hrest
    exact runInRange_trans
      (runInRange_step1 s1 (by linarith) (by linarith) (by linarith) (by linarith))
      (runInRange_trans
        (runInRange_step1 s2 (by linarith) (by linarith) (by linarith) (by linarith))
        (runInRange_trans
          (runInRange_step1 s3 (by linarith) (by linarith) (by push_cast; linarith)
            (by push_cast; linarith)) hrest))

private lemma read_sweep {k : ℕ} (hk : 0 < k) {State : Type} (tm : MultiTapeTM k Bool State)
    {x : List Bool} (L R : ℤ) (hLR : L ≤ R)
    (pos : Fin k → ℤ) (tapes : Fin k → ℤ → Option Bool) (tape : ℤ → Option Bool)
    (hgrid : HoldsGrid k L R pos tapes tape)
    (q : State) (ip : Fin (x.length + 2)) (out : List Bool) :
    ∀ (d : ℕ) (z : ℤ) (acc : Fin k → Option Bool),
      L ≤ z → z + (d : ℤ) = R + 1 →
      RunInRange (simTM tm) (3 * (k : ℤ) * L) (3 * (k : ℤ) * (R + 1))
        (cfg1 (some (.read0 q acc 0)) ip tape (3 * (k : ℤ) * z) out)
        (cfg1 (some (.read0 q (fun i => if z ≤ pos i ∧ pos i ≤ R then tapes i (pos i) else acc i)
          0)) ip tape (3 * (k : ℤ) * (R + 1)) out) := by
  intro d
  induction d with
  | zero =>
    intro z acc hLz hzd
    have hze : z = R + 1 := by omega
    subst hze
    have heq : (fun i => if R + 1 ≤ pos i ∧ pos i ≤ R then tapes i (pos i) else acc i) = acc := by
      funext i; simp [show ¬ (R + 1 ≤ pos i ∧ pos i ≤ R) by omega]
    rw [heq]
    exact runInRange_refl1 (by nlinarith) le_rfl
  | succ d ih =>
    intro z acc hLz hzd
    have hzR : z ≤ R := by omega
    have hb := read_block_loop tm L R z hLz hzR pos tapes tape hgrid q ip out k 0 (by omega) acc
    simp only [Nat.cast_zero, mul_zero, add_zero, Nat.zero_le, true_and] at hb
    set acc1 := fun i => if pos i = z then tapes i z else acc i
    have hwrap : (simTM tm).step (cfg1 (some (.read0 q acc1 ⟨k, Nat.lt_succ_self k⟩)) ip tape
        (3 * (k : ℤ) * (z + 1)) out) =
        cfg1 (some (.read0 q acc1 0)) ip tape (3 * (k : ℤ) * (z + 1)) out := by
      rw [step_cfg1]; simp [simTr, mkAct]
    have hrest := ih (z + 1) acc1 (by omega) (by omega)
    have hacc : (fun i => if z + 1 ≤ pos i ∧ pos i ≤ R then tapes i (pos i) else acc1 i) =
        (fun i => if z ≤ pos i ∧ pos i ≤ R then tapes i (pos i) else acc i) := by
      funext i
      by_cases h1 : pos i = z
      · subst h1; simp [acc1, hzR]
      · by_cases h2 : z + 1 ≤ pos i ∧ pos i ≤ R
        · have h3 : z ≤ pos i ∧ pos i ≤ R := ⟨by omega, h2.2⟩
          simp [acc1, h2, h3]
        · have h3 : ¬ (z ≤ pos i ∧ pos i ≤ R) := by omega
          simp [acc1, h1, h2, h3]
    rw [hacc] at hrest
    exact runInRange_trans (runInRange_mono hb (by nlinarith) (by nlinarith))
      (runInRange_trans (runInRange_step1 hwrap (by nlinarith) (by nlinarith)
        (by nlinarith) (by nlinarith)) hrest)

-- Phase C: update symbols and execute .pos head moves, L -> R
private def posPos {k : ℕ} (pos : Fin k → ℤ) (wact : WorkAct k) (i : Fin k) : ℤ :=
  if (wact i).2 = .pos then pos i + 1 else pos i

private def updatedTapes {k : ℕ} (pos : Fin k → ℤ) (tapes : Fin k → ℤ → Option Bool)
    (wact : WorkAct k) (i : Fin k) (z : ℤ) : Option Bool :=
  if z = pos i then applySymWrite (tapes i z) (wact i).1 else tapes i z

private lemma upd_block_loop {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) {x : List Bool}
    (z : ℤ) (pos : Fin k → ℤ) (tapes : Fin k → ℤ → Option Bool) (wact : WorkAct k)
    (q' : State) (ip : Fin (x.length + 2)) (out : List Bool)
    (carry0 : Fin k → Bool)
    (hcarry0 : ∀ i, carry0 i = decide (pos i = z - 1 ∧ (wact i).2 = .pos)) :
    ∀ (rem m : ℕ) (hm : m + rem = k) (tape : ℤ → Option Bool) (carry : Fin k → Bool),
      (∀ i, carry i = if i.val < m then decide (pos i = z ∧ (wact i).2 = .pos) else carry0 i) →
      (∀ j : Fin k, m ≤ j.val → ∀ r : Fin 3,
        tape (3 * (k : ℤ) * z + 3 * (j.val : ℤ) + (r.val : ℤ)) =
          some (blockCell pos tapes z j r)) →
      (∀ j : Fin k, j.val < m → ∀ r : Fin 3,
        tape (3 * (k : ℤ) * z + 3 * (j.val : ℤ) + (r.val : ℤ)) =
          some (blockCell (posPos pos wact) (updatedTapes pos tapes wact) z j r)) →
      ∃ tape' : ℤ → Option Bool,
        RunInRange (simTM tm) (3 * (k : ℤ) * z) (3 * (k : ℤ) * (z + 1))
          (cfg1 (some (.upd0 q' wact carry ⟨m, by omega⟩)) ip tape
            (3 * (k : ℤ) * z + 3 * (m : ℤ)) out)
          (cfg1 (some (.upd0 q' wact (fun i => decide (pos i = z ∧ (wact i).2 = .pos))
            ⟨k, Nat.lt_succ_self k⟩)) ip tape' (3 * (k : ℤ) * (z + 1)) out) ∧
        (∀ j : Fin k, ∀ r : Fin 3,
          tape' (3 * (k : ℤ) * z + 3 * (j.val : ℤ) + (r.val : ℤ)) =
            some (blockCell (posPos pos wact) (updatedTapes pos tapes wact) z j r)) ∧
        (∀ p : ℤ, p < 3 * (k : ℤ) * z ∨ 3 * (k : ℤ) * (z + 1) ≤ p → tape' p = tape p) := by
  intro rem
  induction rem with
  | zero =>
    intro m hm tape carry hc _ hlt
    have hmk : m = k := by omega
    subst hmk
    have hc_eq : carry = fun i => decide (pos i = z ∧ (wact i).2 = .pos) := by
      funext i; rw [hc i]; simp [i.isLt]
    rw [hc_eq, show 3 * (m : ℤ) * z + 3 * (m : ℤ) = 3 * (m : ℤ) * (z + 1) by ring]
    exact ⟨tape, runInRange_refl1 (by nlinarith) le_rfl, fun j r => hlt j j.isLt r, fun _ _ => rfl⟩
  | succ rem ih =>
    intro m hm tape carry hc hge hlt
    have hmlt : m < k := by omega
    set i : Fin k := ⟨m, hmlt⟩
    set base := 3 * (k : ℤ) * z + 3 * (m : ℤ)
    have hc0 := hge i le_rfl ⟨0, by decide⟩
    have hc1 := hge i le_rfl ⟨1, by decide⟩
    have hc2 := hge i le_rfl ⟨2, by decide⟩
    simp only [i, Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat] at hc0 hc1 hc2
    have hci : carry i = decide (pos i = z - 1 ∧ (wact i).2 = .pos) := by
      rw [hc i]; simp [i, hcarry0]
    have hnewH : (if carry i then true else if decide (pos i = z) && ((wact i).2 == .pos) then false
        else decide (pos i = z)) = decide (posPos pos wact i = z) := by
      rw [hci]; unfold posPos
      cases (wact i).2 <;> by_cases hp : pos i = z <;> by_cases hp1 : pos i = z - 1 <;>
        simp [hp, hp1] <;> omega
    set carry' := fun j : Fin k => if j.val < m + 1 then decide (pos j = z ∧ (wact j).2 = .pos)
      else carry0 j
    have hcarry' : (if carry i then Function.update carry i false
        else if decide (pos i = z) && ((wact i).2 == .pos) then Function.update carry i true
        else carry) = carry' := by
      funext j
      by_cases hji : j = i
      · subst hji; simp only [carry', show i.val < m + 1 by simp [i], ↓reduceIte]
        have hz1 : z ≠ z - 1 := by omega
        cases hm' : (wact i).2 <;> by_cases hp : pos i = z <;> by_cases hp1 : pos i = z - 1 <;>
          simp [hci, hm', hp, hp1, hz1]
      · have hne : j.val ≠ m := fun h => hji (Fin.ext h)
        have hltiff : (j.val < m + 1) ↔ (j.val < m) := by omega
        have hcj : carry j = carry' j := by
          simp only [hc j, carry', hltiff]
        split_ifs <;> simp [Function.update_of_ne hji, hcj]
    set t1 := Function.update tape base (some (decide (posPos pos wact i = z)))
    set w1 := if decide (pos i = z) then match (wact i).1 with
      | none => none | some s => some (some (encSym s).1) else none
    set t2 := match w1 with | none => t1 | some s => Function.update t1 (base + 1) s
    set w2 := if decide (pos i = z) then match (wact i).1 with
      | none => none | some s => some (some (encSym s).2) else none
    set t3 := match w2 with | none => t2 | some s => Function.update t2 (base + 2) s
    have s1 : (simTM tm).step (cfg1 (some (.upd0 q' wact carry ⟨m, by omega⟩)) ip tape base out) =
        cfg1 (some (.upd1 q' wact carry' i (decide (pos i = z)))) ip t1 (base + 1) out := by
      rw [step_cfg1]
      have htb : tape base = some (decide (pos i = z)) := by simpa [base, blockCell] using hc0
      simp only [simTr, hmlt, ↓reduceDIte, htb, mkAct, moveInputPos_zero, Option.toList_none,
        List.append_nil, SignType.coe_one]
      change cfg1 (some (Phase.upd1 q' wact _ i (decide (pos i = z)))) ip _ (base + 1) out = _
      rw [hcarry', hnewH]
    have s2 : (simTM tm).step (cfg1 (some (.upd1 q' wact carry' i (decide (pos i = z)))) ip t1
        (base + 1) out) =
        cfg1 (some (.upd2 q' wact carry' i (decide (pos i = z)))) ip t2 (base + 2) out := by
      rw [step_cfg1]
      simp only [simTr, mkAct, moveInputPos_zero, Option.toList_none, List.append_nil,
        SignType.coe_one, w1, t2]
      congr 1; ring
    have s3 : (simTM tm).step (cfg1 (some (.upd2 q' wact carry' i (decide (pos i = z)))) ip t2
        (base + 2) out) =
        cfg1 (some (.upd0 q' wact carry' ⟨m + 1, by omega⟩)) ip t3
        (3 * (k : ℤ) * z + 3 * ((m + 1 : ℕ) : ℤ)) out := by
      rw [step_cfg1]
      simp only [simTr, mkAct, moveInputPos_zero, Option.toList_none, List.append_nil,
        SignType.coe_one, w2, t3, i]
      congr 1; simp only [base]; push_cast; ring
    have ht_ne : ∀ p : ℤ, p ≠ base → p ≠ base + 1 → p ≠ base + 2 → t3 p = tape p := by
      intro p h0 h1 h2
      have ht3 : t3 p = t2 p := by cases hw2 : w2 <;> simp [t3, hw2, Function.update_of_ne h2]
      have ht2 : t2 p = t1 p := by cases hw1 : w1 <;> simp [t2, hw1, Function.update_of_ne h1]
      rw [ht3, ht2]; simp [t1, Function.update_of_ne h0]
    have hge' : ∀ j : Fin k, m + 1 ≤ j.val → ∀ r : Fin 3,
        t3 (3 * (k : ℤ) * z + 3 * (j.val : ℤ) + (r.val : ℤ)) =
          some (blockCell pos tapes z j r) := by
      intro j hj r
      rw [ht_ne _ (by simp only [base]; omega) (by simp only [base]; omega)
        (by simp only [base]; omega)]
      exact hge j (by omega) r
    have hlt' : ∀ j : Fin k, j.val < m + 1 → ∀ r : Fin 3,
        t3 (3 * (k : ℤ) * z + 3 * (j.val : ℤ) + (r.val : ℤ)) =
          some (blockCell (posPos pos wact) (updatedTapes pos tapes wact) z j r) := by
      intro j hj r
      by_cases hjm : j.val < m
      · rw [ht_ne _ (by simp only [base]; omega) (by simp only [base]; omega)
          (by simp only [base]; omega)]
        exact hlt j hjm r
      · have hji : j = i := Fin.ext (by simp only [i]; omega)
        subst hji
        fin_cases r <;>
          simp only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat, i, blockCell]
        · have ht3 : t3 base = t2 base := by
            cases hw2 : w2 <;> simp [t3, hw2]
          have ht2 : t2 base = t1 base := by
            cases hw1 : w1 <;> simp [t2, hw1]
          change t3 base = some (decide (posPos pos wact i = z))
          rw [ht3, ht2]; simp [t1]
        · have ht3 : t3 (base + 1) = t2 (base + 1) := by
            cases hw2 : w2 <;> simp [t3, hw2]
          change t3 (base + 1) = some (encSym (updatedTapes pos tapes wact i z)).1
          rw [ht3]
          by_cases hp : pos i = z
          · cases hwa : (wact i).1 with
            | none =>
              have hw1 : w1 = none := by simp [w1, hp, hwa]
              simp only [t2, hw1, t1, Function.update_of_ne (show base + 1 ≠ base by omega)]
              simpa [base, blockCell, updatedTapes, hp, applySymWrite, hwa] using hc1
            | some s =>
              have hw1 : w1 = some (some (encSym s).1) := by simp [w1, hp, hwa]
              simp [t2, hw1, updatedTapes, hp, applySymWrite, hwa]
          · have hw1 : w1 = none := by simp [w1, hp]
            simp only [t2, hw1, t1, Function.update_of_ne (show base + 1 ≠ base by omega)]
            simpa [base, blockCell, updatedTapes, Ne.symm hp] using hc1
        · change t3 (base + 2) = some (encSym (updatedTapes pos tapes wact i z)).2
          by_cases hp : pos i = z
          · cases hwa : (wact i).1 with
            | none =>
              have hw2 : w2 = none := by simp [w2, hp, hwa]
              have hw1 : w1 = none := by simp [w1, hp, hwa]
              simp only [t3, hw2, t2, hw1, t1,
                Function.update_of_ne (show base + 2 ≠ base by omega)]
              simpa [base, blockCell, updatedTapes, hp, applySymWrite, hwa] using hc2
            | some s =>
              have hw2 : w2 = some (some (encSym s).2) := by simp [w2, hp, hwa]
              simp [t3, hw2, updatedTapes, hp, applySymWrite, hwa]
          · have hw2 : w2 = none := by simp [w2, hp]
            have hw1 : w1 = none := by simp [w1, hp]
            simp only [t3, hw2, t2, hw1, t1,
              Function.update_of_ne (show base + 2 ≠ base by omega)]
            simpa [base, blockCell, updatedTapes, Ne.symm hp] using hc2
    obtain ⟨tape', hrun, hblk, hout'⟩ := ih (m + 1) (by omega) t3 carry' (fun _ => rfl) hge' hlt'
    refine ⟨tape', runInRange_trans
      (runInRange_step1 s1 (by simp only [base]; linarith) (by simp only [base]; linarith)
        (by simp only [base]; linarith) (by simp only [base]; linarith))
      (runInRange_trans
        (runInRange_step1 s2 (by simp only [base]; linarith) (by simp only [base]; linarith)
          (by simp only [base]; linarith) (by simp only [base]; linarith))
        (runInRange_trans
          (runInRange_step1 s3 (by simp only [base]; linarith) (by simp only [base]; linarith)
            (by push_cast; linarith) (by push_cast; linarith)) hrun)),
      hblk, fun p hp => (hout' p hp).trans (ht_ne p
        (by rcases hp with h | h <;> simp only [base] <;> linarith)
        (by rcases hp with h | h <;> simp only [base] <;> linarith)
        (by rcases hp with h | h <;> simp only [base] <;> linarith))⟩

private lemma upd_sweep {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) {x : List Bool}
    (L R : ℤ) (hLR : L ≤ R)
    (pos : Fin k → ℤ) (tapes : Fin k → ℤ → Option Bool) (wact : WorkAct k)
    (q' : State) (ip : Fin (x.length + 2)) (out : List Bool) :
    ∀ (d : ℕ) (z : ℤ) (tape : ℤ → Option Bool),
      L ≤ z → z + (d : ℤ) = R + 1 →
      (∀ w : ℤ, L ≤ w → w < z → ∀ i r,
        tape (3 * (k : ℤ) * w + 3 * (i.val : ℤ) + (r.val : ℤ)) =
          some (blockCell (posPos pos wact) (updatedTapes pos tapes wact) w i r)) →
      (∀ w : ℤ, z ≤ w → w ≤ R → ∀ i r,
        tape (3 * (k : ℤ) * w + 3 * (i.val : ℤ) + (r.val : ℤ)) =
          some (blockCell pos tapes w i r)) →
      (∀ p : ℤ, p < 3 * (k : ℤ) * L ∨ 3 * (k : ℤ) * (R + 1) ≤ p → tape p = none) →
      ∃ tape' : ℤ → Option Bool,
        RunInRange (simTM tm) (3 * (k : ℤ) * L) (3 * (k : ℤ) * (R + 1))
          (cfg1 (some (.upd0 q' wact (fun i => decide (pos i = z - 1 ∧ (wact i).2 = .pos)) 0))
            ip tape (3 * (k : ℤ) * z) out)
          (cfg1 (some (.upd0 q' wact (fun i => decide (pos i = R ∧ (wact i).2 = .pos)) 0))
            ip tape' (3 * (k : ℤ) * (R + 1)) out) ∧
        HoldsGrid k L R (posPos pos wact) (updatedTapes pos tapes wact) tape' := by
  intro d
  induction d with
  | zero =>
    intro z tape hLz hzd hlo _ hnone
    have hze : z = R + 1 := by omega
    subst hze
    have hsub : R + 1 - 1 = R := by omega
    rw [hsub]
    exact ⟨tape, runInRange_refl1 (by nlinarith) le_rfl,
      ⟨fun w h1 h2 => hlo w h1 (by omega), hnone⟩⟩
  | succ d ih =>
    intro z tape hLz hzd hlo hhi hnone
    have hzR : z ≤ R := by omega
    obtain ⟨t1, hrun1, hblk1, hout1⟩ := upd_block_loop tm z pos tapes wact q' ip out
      (fun i => decide (pos i = z - 1 ∧ (wact i).2 = .pos)) (fun _ => rfl)
      k 0 (by omega) tape (fun i => decide (pos i = z - 1 ∧ (wact i).2 = .pos))
      (fun _ => by simp) (fun j _ r => hhi z le_rfl hzR j r) (fun j hj => by omega)
    simp only [Nat.cast_zero, mul_zero, add_zero] at hrun1
    have hwrap : (simTM tm).step (cfg1 (some (.upd0 q' wact (fun i => decide (pos i = z ∧
        (wact i).2 = .pos)) ⟨k, Nat.lt_succ_self k⟩)) ip t1 (3 * (k : ℤ) * (z + 1)) out) =
        cfg1 (some (.upd0 q' wact (fun i => decide (pos i = z ∧ (wact i).2 = .pos)) 0))
          ip t1 (3 * (k : ℤ) * (z + 1)) out := by
      rw [step_cfg1]; simp [simTr, mkAct]
    obtain ⟨tape', hrun2, hgrid⟩ := ih (z + 1) t1 (by omega) (by omega)
      (fun w h1 h2 i r => by
        by_cases hwz : w = z
        · subst hwz; exact hblk1 i r
        · have hwle : w ≤ z - 1 := by omega
          rw [hout1 _ (Or.inl (by nlinarith [i.isLt, r.isLt]))]; exact hlo w h1 (by omega) i r)
      (fun w h1 h2 i r => by
        rw [hout1 _ (Or.inr (by nlinarith [i.isLt, r.isLt]))]; exact hhi w (by omega) h2 i r)
      (fun p hp => by
        rw [hout1 p (hp.elim (fun h => Or.inl (by nlinarith)) (fun h => Or.inr (by nlinarith)))]
        exact hnone p hp)
    have hsub : z + 1 - 1 = z := by omega
    rw [hsub] at hrun2
    exact ⟨tape', runInRange_trans (runInRange_mono hrun1 (by nlinarith) (by nlinarith))
      (runInRange_trans (runInRange_step1 hwrap (by nlinarith) (by nlinarith)
        (by nlinarith) (by nlinarith)) hrun2), hgrid⟩

-- Phase C2: extR writes block R + 1
private lemma extR_loop {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) {x : List Bool}
    (L R : ℤ) (hLR : L ≤ R) (pos : Fin k → ℤ) (tapes : Fin k → ℤ → Option Bool) (wact : WorkAct k)
    (q' : State) (ip : Fin (x.length + 2)) (out : List Bool)
    (hbound : ∀ i, L ≤ pos i ∧ pos i ≤ R) (hblank : ∀ i, tapes i (R + 1) = none) :
    ∀ (rem m : ℕ) (hm : m + rem = k) (tape : ℤ → Option Bool),
      (∀ w : ℤ, L ≤ w → w ≤ R → ∀ i r,
        tape (3 * (k : ℤ) * w + 3 * (i.val : ℤ) + (r.val : ℤ)) =
          some (blockCell (posPos pos wact) (updatedTapes pos tapes wact) w i r)) →
      (∀ j : Fin k, j.val < m → ∀ r : Fin 3,
        tape (3 * (k : ℤ) * (R + 1) + 3 * (j.val : ℤ) + (r.val : ℤ)) =
          some (blockCell (posPos pos wact) (updatedTapes pos tapes wact) (R + 1) j r)) →
      (∀ p : ℤ, p < 3 * (k : ℤ) * L ∨ 3 * (k : ℤ) * (R + 1) + 3 * (m : ℤ) ≤ p → tape p = none) →
      ∃ tape' : ℤ → Option Bool,
        RunInRange (simTM tm) (3 * (k : ℤ) * (R + 1)) (3 * (k : ℤ) * (R + 2))
          (cfg1 (some (.extR0 q' wact (fun i => decide (pos i = R ∧ (wact i).2 = .pos))
            ⟨m, by omega⟩)) ip tape (3 * (k : ℤ) * (R + 1) + 3 * (m : ℤ)) out)
          (cfg1 (some (.extR0 q' wact (fun i => decide (pos i = R ∧ (wact i).2 = .pos))
            ⟨k, Nat.lt_succ_self k⟩)) ip tape' (3 * (k : ℤ) * (R + 2)) out) ∧
        HoldsGrid k L (R + 1) (posPos pos wact) (updatedTapes pos tapes wact) tape' := by
  intro rem
  set carry : Fin k → Bool := fun i => decide (pos i = R ∧ (wact i).2 = .pos)
  have hcellR1 : ∀ (j : Fin k) (r : Fin 3),
      blockCell (posPos pos wact) (updatedTapes pos tapes wact) (R + 1) j r =
        match r with | ⟨0, _⟩ => carry j | _ => false := by
    intro j r
    have hpos_ne : R + 1 ≠ pos j := by have := (hbound j).2; omega
    have hup : updatedTapes pos tapes wact j (R + 1) = none := by
      simp [updatedTapes, hpos_ne, hblank j]
    fin_cases r <;> dsimp only
    · rw [Bool.eq_iff_iff]
      simp only [blockCell, carry, decide_eq_true_eq]
      simp only [posPos]
      have := (hbound j).2
      cases (wact j).2 <;> simp <;> omega
    · simp [blockCell, hup, encSym]
    · simp [blockCell, hup, encSym]
  induction rem with
  | zero =>
    intro m hm tape hpre hlt hnone
    have hmk : m = k := by omega
    subst hmk
    have hpos_eq : 3 * (m : ℤ) * (R + 1) + 3 * (m : ℤ) = 3 * (m : ℤ) * (R + 2) := by ring
    rw [hpos_eq]
    refine ⟨tape, runInRange_refl1 (by nlinarith) le_rfl, ?_, ?_⟩
    · intro w hw1 hw2 j r
      by_cases hwR : w ≤ R
      · exact hpre w hw1 hwR j r
      · have hwe : w = R + 1 := by omega
        subst hwe; exact hlt j j.isLt r
    · intro p hp
      exact hnone p (hp.elim Or.inl fun h => Or.inr (by linarith))
  | succ rem ih =>
    intro m hm tape hpre hlt hnone
    have hmlt : m < k := by omega
    set i : Fin k := ⟨m, hmlt⟩
    set base := 3 * (k : ℤ) * (R + 1) + 3 * (m : ℤ)
    set t1 := Function.update tape base (some (carry i))
    set t2 := Function.update t1 (base + 1) (some false)
    set t3 := Function.update t2 (base + 2) (some false)
    have s1 : (simTM tm).step (cfg1 (some (.extR0 q' wact carry ⟨m, by omega⟩)) ip tape base out) =
        cfg1 (some (.extR1 q' wact carry i)) ip t1 (base + 1) out := by
      rw [step_cfg1]; simp [simTr, mkAct, hmlt, t1, i]
    have s2 : (simTM tm).step (cfg1 (some (.extR1 q' wact carry i)) ip t1 (base + 1) out) =
        cfg1 (some (.extR2 q' wact carry i)) ip t2 (base + 2) out := by
      rw [step_cfg1]; simp [simTr, mkAct, t2]; ring_nf
    have s3 : (simTM tm).step (cfg1 (some (.extR2 q' wact carry i)) ip t2 (base + 2) out) =
        cfg1 (some (.extR0 q' wact carry ⟨m + 1, by omega⟩)) ip t3
          (3 * (k : ℤ) * (R + 1) + 3 * ((m + 1 : ℕ) : ℤ)) out := by
      rw [step_cfg1]; simp [simTr, mkAct, t3, base, i]; ring_nf
    obtain ⟨tape', hrun, hgrid⟩ := ih (m + 1) (by omega) t3
      (fun w hw1 hw2 j r => by
        set p := 3 * (k : ℤ) * w + 3 * (j.val : ℤ) + (r.val : ℤ)
        have hlt_b : p < base := by simp only [p, base]; nlinarith [j.isLt, r.isLt]
        simp only [t3, t2, t1, Function.update_of_ne (show p ≠ base + 2 by omega),
          Function.update_of_ne (show p ≠ base + 1 by omega),
          Function.update_of_ne (show p ≠ base by omega)]
        exact hpre w hw1 hw2 j r)
      (fun j hj r => by
        by_cases hjm : j.val < m
        · set p := 3 * (k : ℤ) * (R + 1) + 3 * (j.val : ℤ) + (r.val : ℤ)
          have hlt_b : p < base := by simp only [p, base]; omega
          simp only [t3, t2, t1, Function.update_of_ne (show p ≠ base + 2 by omega),
            Function.update_of_ne (show p ≠ base + 1 by omega),
            Function.update_of_ne (show p ≠ base by omega)]
          exact hlt j hjm r
        · have hji : j = i := Fin.ext (by simp only [i]; omega)
          subst hji; rw [hcellR1]
          fin_cases r <;> simp only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat, i]
          · change t3 base = some (carry i); simp [t3, t2, t1]
          · change t3 (base + 1) = some false
            simp [t3, t2]
          · change t3 (base + 2) = some false
            simp [t3])
      (fun p hp => by
        have hne : p < base ∨ base + 3 ≤ p := by
          rcases hp with h | h
          · left; simp only [base]; nlinarith
          · right; simp only [base]; push_cast at h; linarith
        simp only [t3, t2, t1, Function.update_of_ne (show p ≠ base + 2 by omega),
          Function.update_of_ne (show p ≠ base + 1 by omega),
          Function.update_of_ne (show p ≠ base by omega)]
        exact hnone p (hp.elim Or.inl fun h =>
          Or.inr (by simp only [base]; push_cast at h; linarith)))
    exact ⟨tape', runInRange_trans
      (runInRange_step1 s1 (by simp only [base]; linarith) (by simp only [base]; linarith)
        (by simp only [base]; linarith) (by simp only [base]; linarith))
      (runInRange_trans
        (runInRange_step1 s2 (by simp only [base]; linarith) (by simp only [base]; linarith)
          (by simp only [base]; linarith) (by simp only [base]; linarith))
        (runInRange_trans
          (runInRange_step1 s3 (by simp only [base]; linarith) (by simp only [base]; linarith)
            (by push_cast; linarith) (by push_cast; linarith)) hrun)),
      hgrid⟩

-- Phase D: execute .neg head moves, R' -> L
private def nextPos {k : ℕ} (pos : Fin k → ℤ) (wact : WorkAct k) (i : Fin k) : ℤ :=
  pos i + (wact i).2

private lemma nextPos_eq_posPos_neg {k : ℕ} (pos : Fin k → ℤ) (wact : WorkAct k) (i : Fin k) :
    nextPos pos wact i =
      if (wact i).2 = .neg then posPos pos wact i - 1 else posPos pos wact i := by
  unfold nextPos posPos
  cases (wact i).2 <;> simp [SignType.cast]
  omega

private lemma neg_block_loop {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) {x : List Bool}
    (z : ℤ) (pos0 : Fin k → ℤ) (tapes1 : Fin k → ℤ → Option Bool) (wact : WorkAct k)
    (q' : State) (ip : Fin (x.length + 2)) (out : List Bool)
    (carry0 : Fin k → Bool)
    (hcarry0 : ∀ i, carry0 i = decide (posPos pos0 wact i = z + 1 ∧ (wact i).2 = .neg)) :
    ∀ (m : ℕ) (hm : m ≤ k) (tape : ℤ → Option Bool) (carry : Fin k → Bool),
      (∀ i, carry i = if m ≤ i.val then decide (posPos pos0 wact i = z ∧ (wact i).2 = .neg)
        else carry0 i) →
      (∀ j : Fin k, j.val < m → ∀ r : Fin 3,
        tape (3 * (k : ℤ) * z + 3 * (j.val : ℤ) + (r.val : ℤ)) =
          some (blockCell (posPos pos0 wact) tapes1 z j r)) →
      (∀ j : Fin k, m ≤ j.val → ∀ r : Fin 3,
        tape (3 * (k : ℤ) * z + 3 * (j.val : ℤ) + (r.val : ℤ)) =
          some (blockCell (nextPos pos0 wact) tapes1 z j r)) →
      ∃ tape' : ℤ → Option Bool,
        RunInRange (simTM tm) (3 * (k : ℤ) * z - 1) (3 * (k : ℤ) * (z + 1) - 1)
          (cfg1 (some (.neg2 q' wact carry ⟨m, by omega⟩)) ip tape
            (3 * (k : ℤ) * z + 3 * (m : ℤ) - 1) out)
          (cfg1 (some (.neg2 q' wact (fun i => decide (posPos pos0 wact i = z ∧ (wact i).2 = .neg))
            0)) ip tape' (3 * (k : ℤ) * z - 1) out) ∧
        (∀ j : Fin k, ∀ r : Fin 3,
          tape' (3 * (k : ℤ) * z + 3 * (j.val : ℤ) + (r.val : ℤ)) =
            some (blockCell (nextPos pos0 wact) tapes1 z j r)) ∧
        (∀ p : ℤ, p < 3 * (k : ℤ) * z ∨ 3 * (k : ℤ) * (z + 1) ≤ p → tape' p = tape p) := by
  intro m
  induction m with
  | zero =>
    intro _ tape carry hc _ hge
    have hc_eq : carry = fun i => decide (posPos pos0 wact i = z ∧ (wact i).2 = .neg) := by
      funext i; rw [hc i]; simp
    simp only [Nat.cast_zero, mul_zero, add_zero, hc_eq]
    exact ⟨tape, runInRange_refl1 le_rfl (by nlinarith), fun j r => hge j (Nat.zero_le _) r,
      fun _ _ => rfl⟩
  | succ m ih =>
    intro hm tape carry hc hlt hge
    set i : Fin k := ⟨m, by omega⟩
    set base := 3 * (k : ℤ) * z + 3 * (m : ℤ)
    have hc0 := hlt i (Nat.lt_succ_self m) ⟨0, by decide⟩
    have hc2 := hlt i (Nat.lt_succ_self m) ⟨2, by decide⟩
    simp only [i, Nat.cast_zero, add_zero, Nat.cast_ofNat] at hc0 hc2
    have hci : carry i = decide (posPos pos0 wact i = z + 1 ∧ (wact i).2 = .neg) := by
      rw [hc i]; simp [i, hcarry0]
    have hnewH : (if carry i then true else
        if decide (posPos pos0 wact i = z) && ((wact i).2 == .neg)
        then false else decide (posPos pos0 wact i = z)) = decide (nextPos pos0 wact i = z) := by
      rw [hci, nextPos_eq_posPos_neg]
      cases (wact i).2 <;> by_cases hp : posPos pos0 wact i = z <;>
        by_cases hp1 : posPos pos0 wact i = z + 1 <;> simp [hp, hp1]
      omega
    set carry' := fun j : Fin k =>
      if m ≤ j.val then decide (posPos pos0 wact j = z ∧ (wact j).2 = .neg) else carry0 j
    have hcarry' : (if carry i then Function.update carry i false
        else if decide (posPos pos0 wact i = z) && ((wact i).2 == .neg)
        then Function.update carry i true else carry) = carry' := by
      funext j
      by_cases hji : j = i
      · subst hji; simp only [carry', show m ≤ i.val by simp [i], ↓reduceIte]
        have hz1 : z ≠ z + 1 := by omega
        cases hm' : (wact i).2 <;> by_cases hp : posPos pos0 wact i = z <;>
          by_cases hp1 : posPos pos0 wact i = z + 1 <;> simp [hci, hm', hp, hp1, hz1]
      · have hne : j.val ≠ m := fun h => hji (Fin.ext h)
        have hgeiff : (m ≤ j.val) ↔ (m + 1 ≤ j.val) := by omega
        have hcj : carry j = carry' j := by simp only [hc j, carry', hgeiff]
        split_ifs <;> simp [Function.update_of_ne hji, hcj]
    set t1 := Function.update tape base (some (decide (nextPos pos0 wact i = z)))
    have hpos_m : 3 * (k : ℤ) * z + 3 * ((m + 1 : ℕ) : ℤ) - 1 = base + 2 := by
      simp only [base]; push_cast; ring
    rw [hpos_m]
    have s1 : (simTM tm).step (cfg1 (some (.neg2 q' wact carry ⟨m + 1, by omega⟩)) ip tape
        (base + 2) out) =
        cfg1 (some (.neg1 q' wact carry i)) ip tape (base + 1) out := by
      rw [step_cfg1]; simp [simTr, mkAct, hc2, base, i]; ring_nf
    have s2 : (simTM tm).step (cfg1 (some (.neg1 q' wact carry i)) ip tape (base + 1) out) =
        cfg1 (some (.neg0 q' wact carry i)) ip tape base out := by
      rw [step_cfg1]; simp [simTr, mkAct, base]
    have s3 : (simTM tm).step (cfg1 (some (.neg0 q' wact carry i)) ip tape base out) =
        cfg1 (some (.neg2 q' wact carry' ⟨m, by omega⟩)) ip t1 (base - 1) out := by
      rw [step_cfg1]
      have htb : tape base = some (decide (posPos pos0 wact i = z)) := by
        simpa [base, blockCell] using hc0
      simp only [simTr, htb, Option.getD_some, mkAct, moveInputPos_zero, Option.toList_none,
        List.append_nil, SignType.coe_neg_one]
      change cfg1 (some (Phase.neg2 q' wact _ ⟨m, by omega⟩)) ip _ (base + -1) out = _
      rw [hcarry', hnewH]
      congr 1
    obtain ⟨tape', hrun, hblk, hout'⟩ := ih (by omega) t1 carry' (fun _ => rfl)
      (fun j hj r => by
        set p := 3 * (k : ℤ) * z + 3 * (j.val : ℤ) + (r.val : ℤ)
        have hne : p ≠ base := by simp only [p, base]; omega
        simp only [t1, Function.update_of_ne hne]
        exact hlt j (by omega) r)
      (fun j hj r => by
        by_cases hji : j = i
        · subst hji
          fin_cases r <;>
            simp only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat, i, blockCell]
          · change t1 base = some (decide (nextPos pos0 wact i = z)); simp [t1]
          · change t1 (base + 1) = some (encSym (tapes1 i z)).1
            simp only [t1, Function.update_of_ne (show base + 1 ≠ base by omega)]
            simpa [base, blockCell, i] using hlt i (Nat.lt_succ_self m) ⟨1, by decide⟩
          · change t1 (base + 2) = some (encSym (tapes1 i z)).2
            simp only [t1, Function.update_of_ne (show base + 2 ≠ base by omega)]
            simpa [base, blockCell, i] using hlt i (Nat.lt_succ_self m) ⟨2, by decide⟩
        · have hjge : m + 1 ≤ j.val := by have : j.val ≠ m := fun h => hji (Fin.ext h); omega
          set p := 3 * (k : ℤ) * z + 3 * (j.val : ℤ) + (r.val : ℤ)
          have hne : p ≠ base := by simp only [p, base]; omega
          simp only [t1, Function.update_of_ne hne]
          exact hge j hjge r)
    exact ⟨tape', runInRange_trans
      (runInRange_step1 s1 (by simp only [base]; linarith) (by simp only [base]; linarith)
        (by simp only [base]; linarith) (by simp only [base]; linarith))
      (runInRange_trans
        (runInRange_step1 s2 (by simp only [base]; linarith) (by simp only [base]; linarith)
          (by simp only [base]; linarith) (by simp only [base]; linarith))
        (runInRange_trans
          (runInRange_step1 s3 (by simp only [base]; linarith) (by simp only [base]; linarith)
            (by simp only [base]; linarith) (by simp only [base]; linarith)) hrun)),
      hblk, fun p hp => (hout' p hp).trans (by
        have hne : p ≠ base := hp.elim (fun h => by simp only [base]; linarith)
          (fun h => by simp only [base]; linarith)
        simp [t1, Function.update_of_ne hne])⟩

private lemma neg_sweep {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) {x : List Bool}
    (L R' : ℤ) (hLR : L ≤ R')
    (pos0 : Fin k → ℤ) (tapes1 : Fin k → ℤ → Option Bool) (wact : WorkAct k)
    (q' : State) (ip : Fin (x.length + 2)) (out : List Bool) :
    ∀ (d : ℕ) (z : ℤ) (tape : ℤ → Option Bool),
      z ≤ R' → z - (d : ℤ) = L - 1 →
      (∀ w : ℤ, L ≤ w → w ≤ z → ∀ i r,
        tape (3 * (k : ℤ) * w + 3 * (i.val : ℤ) + (r.val : ℤ)) =
          some (blockCell (posPos pos0 wact) tapes1 w i r)) →
      (∀ w : ℤ, z < w → w ≤ R' → ∀ i r,
        tape (3 * (k : ℤ) * w + 3 * (i.val : ℤ) + (r.val : ℤ)) =
          some (blockCell (nextPos pos0 wact) tapes1 w i r)) →
      (∀ p : ℤ, p < 3 * (k : ℤ) * L ∨ 3 * (k : ℤ) * (R' + 1) ≤ p → tape p = none) →
      ∃ tape' : ℤ → Option Bool,
        RunInRange (simTM tm) (3 * (k : ℤ) * L - 1) (3 * (k : ℤ) * (R' + 1) - 1)
          (cfg1 (some (.neg2 q' wact
            (fun i => decide (posPos pos0 wact i = z + 1 ∧ (wact i).2 = .neg))
            ⟨k, Nat.lt_succ_self k⟩)) ip tape (3 * (k : ℤ) * (z + 1) - 1) out)
          (cfg1 (some (.neg2 q' wact
            (fun i => decide (posPos pos0 wact i = L ∧ (wact i).2 = .neg))
            ⟨k, Nat.lt_succ_self k⟩)) ip tape' (3 * (k : ℤ) * L - 1) out) ∧
        HoldsGrid k L R' (nextPos pos0 wact) tapes1 tape' := by
  intro d
  induction d with
  | zero =>
    intro z tape hzR hzd _ hhi hnone
    have hze : z = L - 1 := by omega
    subst hze
    have hadd : L - 1 + 1 = L := by omega
    rw [hadd]
    exact ⟨tape, runInRange_refl1 le_rfl (by nlinarith),
      ⟨fun w h1 h2 => hhi w (by omega) h2, hnone⟩⟩
  | succ d ih =>
    intro z tape hzR hzd hlo hhi hnone
    have hLz : L ≤ z := by omega
    obtain ⟨t1, hrun1, hblk1, hout1⟩ := neg_block_loop tm z pos0 tapes1 wact q' ip out
      (fun i => decide (posPos pos0 wact i = z + 1 ∧ (wact i).2 = .neg)) (fun _ => rfl)
      k le_rfl tape (fun i => decide (posPos pos0 wact i = z + 1 ∧ (wact i).2 = .neg))
      (fun j => by simp [show ¬ (k ≤ j.val) by omega])
      (fun j _ r => hlo z hLz le_rfl j r) (fun j hj => by omega)
    have hpos_eq : 3 * (k : ℤ) * z + 3 * (k : ℤ) - 1 = 3 * (k : ℤ) * (z + 1) - 1 := by ring
    rw [hpos_eq] at hrun1
    have hwrap : (simTM tm).step (cfg1 (some (.neg2 q' wact
        (fun i => decide (posPos pos0 wact i = z ∧ (wact i).2 = .neg)) 0)) ip t1
        (3 * (k : ℤ) * z - 1) out) =
        cfg1 (some (.neg2 q' wact (fun i => decide (posPos pos0 wact i = z ∧ (wact i).2 = .neg))
          ⟨k, Nat.lt_succ_self k⟩)) ip t1 (3 * (k : ℤ) * z - 1) out := by
      rw [step_cfg1]; simp [simTr, mkAct]
    obtain ⟨tape', hrun2, hgrid⟩ := ih (z - 1) t1 (by omega) (by omega)
      (fun w h1 h2 i r => by
        rw [hout1 _ (Or.inl (by nlinarith [i.isLt, r.isLt]))]; exact hlo w h1 (by omega) i r)
      (fun w h1 h2 i r => by
        by_cases hwz : w = z
        · subst hwz; exact hblk1 i r
        · have hwge : z + 1 ≤ w := by omega
          rw [hout1 _ (Or.inr (by nlinarith [i.isLt, r.isLt]))]; exact hhi w (by omega) h2 i r)
      (fun p hp => by
        rw [hout1 p (hp.elim (fun h => Or.inl (by nlinarith)) (fun h => Or.inr (by nlinarith)))]
        exact hnone p hp)
    have hsub : z - 1 + 1 = z := by omega
    rw [hsub] at hrun2
    exact ⟨tape', runInRange_trans (runInRange_mono hrun1 (by nlinarith) (by nlinarith))
      (runInRange_trans (runInRange_step1 hwrap (by nlinarith) (by nlinarith)
        (by nlinarith) (by nlinarith)) hrun2), hgrid⟩

-- Phase D2: extL writes block L - 1 moving left
private lemma extL_loop {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) {x : List Bool}
    (L R' : ℤ) (hLR : L ≤ R') (pos0 : Fin k → ℤ) (tapes1 : Fin k → ℤ → Option Bool)
    (wact : WorkAct k) (q' : State) (ip : Fin (x.length + 2)) (out : List Bool)
    (hbound : ∀ i, L ≤ posPos pos0 wact i ∧ posPos pos0 wact i ≤ R')
    (hblank : ∀ i, tapes1 i (L - 1) = none) :
    ∀ (m : ℕ) (hm : m ≤ k) (tape : ℤ → Option Bool),
      (∀ w : ℤ, L ≤ w → w ≤ R' → ∀ i r,
        tape (3 * (k : ℤ) * w + 3 * (i.val : ℤ) + (r.val : ℤ)) =
          some (blockCell (nextPos pos0 wact) tapes1 w i r)) →
      (∀ j : Fin k, m ≤ j.val → ∀ r : Fin 3,
        tape (3 * (k : ℤ) * (L - 1) + 3 * (j.val : ℤ) + (r.val : ℤ)) =
          some (blockCell (nextPos pos0 wact) tapes1 (L - 1) j r)) →
      (∀ p : ℤ, p < 3 * (k : ℤ) * (L - 1) + 3 * (m : ℤ) ∨ 3 * (k : ℤ) * (R' + 1) ≤ p →
        tape p = none) →
      ∃ tape' : ℤ → Option Bool,
        RunInRange (simTM tm) (3 * (k : ℤ) * (L - 1) - 1) (3 * (k : ℤ) * L - 1)
          (cfg1 (some (.extL2 q' wact (fun i => decide (posPos pos0 wact i = L ∧ (wact i).2 = .neg))
            ⟨m, by omega⟩)) ip tape (3 * (k : ℤ) * (L - 1) + 3 * (m : ℤ) - 1) out)
          (cfg1 (some (.extL2 q' wact (fun i => decide (posPos pos0 wact i = L ∧ (wact i).2 = .neg))
            0)) ip tape' (3 * (k : ℤ) * (L - 1) - 1) out) ∧
        HoldsGrid k (L - 1) R' (nextPos pos0 wact) tapes1 tape' := by
  intro m
  set carry : Fin k → Bool := fun i => decide (posPos pos0 wact i = L ∧ (wact i).2 = .neg)
  have hcellL1 : ∀ (j : Fin k) (r : Fin 3),
      blockCell (nextPos pos0 wact) tapes1 (L - 1) j r =
        match r with | ⟨0, _⟩ => carry j | _ => false := by
    intro j r
    fin_cases r <;> dsimp only
    · rw [Bool.eq_iff_iff]
      simp only [blockCell, carry, decide_eq_true_eq, nextPos_eq_posPos_neg]
      have := (hbound j).1
      cases (wact j).2 <;> simp <;> omega
    · simp [blockCell, hblank j, encSym]
    · simp [blockCell, hblank j, encSym]
  induction m with
  | zero =>
    intro _ tape hpre hge hnone
    simp only [Nat.cast_zero, mul_zero, add_zero] at hnone ⊢
    refine ⟨tape, runInRange_refl1 le_rfl (by nlinarith), ?_, hnone⟩
    intro w hw1 hw2 j r
    by_cases hwL : L ≤ w
    · exact hpre w hwL hw2 j r
    · have hwe : w = L - 1 := by omega
      subst hwe; exact hge j (Nat.zero_le _) r
  | succ m ih =>
    intro hm tape hpre hge hnone
    set i : Fin k := ⟨m, by omega⟩
    set base := 3 * (k : ℤ) * (L - 1) + 3 * (m : ℤ)
    set t1 := Function.update tape (base + 2) (some false)
    set t2 := Function.update t1 (base + 1) (some false)
    set t3 := Function.update t2 base (some (carry i))
    have hpos_m : 3 * (k : ℤ) * (L - 1) + 3 * ((m + 1 : ℕ) : ℤ) - 1 = base + 2 := by
      simp only [base]; push_cast; ring
    rw [hpos_m]
    have s1 : (simTM tm).step (cfg1 (some (.extL2 q' wact carry ⟨m + 1, by omega⟩)) ip tape
        (base + 2) out) =
        cfg1 (some (.extL1 q' wact carry i)) ip t1 (base + 1) out := by
      rw [step_cfg1]; simp [simTr, mkAct, t1, i]; ring_nf
    have s2 : (simTM tm).step (cfg1 (some (.extL1 q' wact carry i)) ip t1 (base + 1) out) =
        cfg1 (some (.extL0 q' wact carry i)) ip t2 base out := by
      rw [step_cfg1]; simp [simTr, mkAct, t2]
    have s3 : (simTM tm).step (cfg1 (some (.extL0 q' wact carry i)) ip t2 base out) =
        cfg1 (some (.extL2 q' wact carry ⟨m, by omega⟩)) ip t3 (base - 1) out := by
      rw [step_cfg1]; simp [simTr, mkAct, t3, i]; ring_nf
    obtain ⟨tape', hrun, hgrid⟩ := ih (by omega) t3
      (fun w hw1 hw2 j r => by
        set p := 3 * (k : ℤ) * w + 3 * (j.val : ℤ) + (r.val : ℤ)
        have hgt_b : base + 2 < p := by simp only [p, base]; nlinarith
        simp only [t3, t2, t1, Function.update_of_ne (show p ≠ base by omega),
          Function.update_of_ne (show p ≠ base + 1 by omega),
          Function.update_of_ne (show p ≠ base + 2 by omega)]
        exact hpre w hw1 hw2 j r)
      (fun j hj r => by
        by_cases hji : j = i
        · subst hji; rw [hcellL1]
          fin_cases r <;> simp only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat, i]
          · change t3 base = some (carry i); simp [t3]
          · change t3 (base + 1) = some false; simp [t3, t2]
          · change t3 (base + 2) = some false; simp [t3, t2, t1]
        · have hjge : m + 1 ≤ j.val := by have : j.val ≠ m := fun h => hji (Fin.ext h); omega
          set p := 3 * (k : ℤ) * (L - 1) + 3 * (j.val : ℤ) + (r.val : ℤ)
          have hgt_b : base + 2 < p := by simp only [p, base]; omega
          simp only [t3, t2, t1, Function.update_of_ne (show p ≠ base by omega),
            Function.update_of_ne (show p ≠ base + 1 by omega),
            Function.update_of_ne (show p ≠ base + 2 by omega)]
          exact hge j hjge r)
      (fun p hp => by
        have hne : p < base ∨ base + 3 ≤ p := by
          rcases hp with h | h
          · left; simp only [base]; linarith
          · right; simp only [base]; nlinarith
        simp only [t3, t2, t1, Function.update_of_ne (show p ≠ base by omega),
          Function.update_of_ne (show p ≠ base + 1 by omega),
          Function.update_of_ne (show p ≠ base + 2 by omega)]
        exact hnone p (hp.elim (fun h => Or.inl (by push_cast; linarith)) Or.inr))
    exact ⟨tape', runInRange_trans
      (runInRange_step1 s1 (by simp only [base]; linarith) (by simp only [base]; linarith)
        (by simp only [base]; linarith) (by simp only [base]; linarith))
      (runInRange_trans
        (runInRange_step1 s2 (by simp only [base]; linarith) (by simp only [base]; linarith)
          (by simp only [base]; linarith) (by simp only [base]; linarith))
        (runInRange_trans
          (runInRange_step1 s3 (by simp only [base]; linarith) (by simp only [base]; linarith)
            (by simp only [base]; linarith) (by simp only [base]; linarith)) hrun)),
      hgrid⟩

-- ---------------------------------------------------------------------------
-- 6. One simulated step and full run simulation
-- ---------------------------------------------------------------------------

private structure Inv (k : ℕ) (L R : ℤ) {State : Type} {x : List Bool}
    (c : Cfg k Bool State x) (tape : ℤ → Option Bool) : Prop where
  hLR : L ≤ R
  hpos : ∀ i, L ≤ c.workTapePos i ∧ c.workTapePos i ≤ R
  hblank : ∀ i z, z < L ∨ R < z → c.workTapes i z = none
  hgrid : HoldsGrid k L R c.workTapePos c.workTapes tape

private lemma sim_step {k : ℕ} (hk : 0 < k) {State : Type} (tm : MultiTapeTM k Bool State)
    {x : List Bool} {L R : ℤ} {c : Cfg k Bool State x} {q : State} {tape : ℤ → Option Bool}
    (hq : c.state = some q) (hinv : Inv k L R c tape) :
    let c' := tm.step c
    let L' := if ∃ i, c'.workTapePos i < L then L - 1 else L
    let R' := if ∃ i, R < c'.workTapePos i then R + 1 else R
    ∃ d : Cfg 1 Bool (Phase k State) x,
      RunInRange (simTM tm) (3 * (k : ℤ) * L' - 1) (3 * (k : ℤ) * (R' + 1))
        (cfg1 (some (.read0 q (fun _ => none) 0)) c.inputPos tape (3 * (k : ℤ) * L) c.output) d ∧
      d.output = c'.output ∧ d.inputPos = c'.inputPos ∧
      match c'.state with
      | none => d.Halted
      | some q' => ∃ tape', d = cfg1 (some (.read0 q' (fun _ => none) 0))
          c'.inputPos tape' (3 * (k : ℤ) * L') c'.output ∧ Inv k L' R' c' tape' := by
  set act := tm.tr q c.inputSymbol c.workTapeSymbols
  have hc' : tm.step c = act.apply c := MultiTapeTM.step_of_state hq
  have hread := read_sweep hk tm L R hinv.hLR c.workTapePos c.workTapes tape hinv.hgrid
    q c.inputPos c.output (R + 1 - L).toNat L (fun _ => none) le_rfl (by have := hinv.hLR; omega)
  have hacc : (fun i => if L ≤ c.workTapePos i ∧ c.workTapePos i ≤ R then
      c.workTapes i (c.workTapePos i) else none) = c.workTapeSymbols := by
    funext i; simp [hinv.hpos i, Cfg.workTapeSymbols]
  rw [hacc] at hread
  have hnoneR : tape (3 * (k : ℤ) * (R + 1)) = none := hinv.hgrid.2 _ (Or.inr le_rfl)
  set L' := if ∃ i, (tm.step c).workTapePos i < L then L - 1 else L
  set R' := if ∃ i, R < (tm.step c).workTapePos i then R + 1 else R
  have hL'_le : L' ≤ L := by unfold L'; split_ifs <;> omega
  have hR_le : R ≤ R' := by unfold R'; split_ifs <;> omega
  have hsym_eq : (cfg1 (some (Phase.read0 q c.workTapeSymbols 0)) c.inputPos tape
      (3 * (k : ℤ) * (R + 1)) c.output).inputSymbol = c.inputSymbol := rfl
  cases hact : act.state with
  | none =>
    have hstep_halt : (simTM tm).step (cfg1 (some (.read0 q c.workTapeSymbols 0))
        c.inputPos tape (3 * (k : ℤ) * (R + 1)) c.output) =
        cfg1 none (moveInputPos c.inputPos act.inputTape) tape (3 * (k : ℤ) * (R + 1))
          (c.output ++ act.output.toList) := by
      rw [step_cfg1]; simp [simTr, mkAct, hk, hnoneR, hsym_eq, act, hact]
    have hLR := hinv.hLR
    have hrun_halt : RunInRange (simTM tm) (3 * (k : ℤ) * L' - 1) (3 * (k : ℤ) * (R' + 1))
        (cfg1 (some (.read0 q (fun _ => none) 0)) c.inputPos tape (3 * (k : ℤ) * L) c.output)
        (cfg1 none (moveInputPos c.inputPos act.inputTape) tape (3 * (k : ℤ) * (R + 1))
          (c.output ++ act.output.toList)) :=
      runInRange_trans (runInRange_mono hread (by nlinarith) (by nlinarith))
        (runInRange_step1 hstep_halt (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith))
    refine ⟨_, hrun_halt, by simp [hc', Action.apply], by simp [hc', Action.apply], ?_⟩
    simp [hc', Action.apply, hact, Cfg.Halted]
  | some q' =>
    set ip' := moveInputPos c.inputPos act.inputTape
    set out' := c.output ++ act.output.toList
    have hstep_rew : (simTM tm).step (cfg1 (some (.read0 q c.workTapeSymbols 0))
        c.inputPos tape (3 * (k : ℤ) * (R + 1)) c.output) =
        cfg1 (some (.rewind q' act.workTapes)) ip' tape (3 * (k : ℤ) * (R + 1) - 1) out' := by
      rw [step_cfg1]; simp [simTr, mkAct, hk, hnoneR, hsym_eq, act, hact, ip', out']; ring_nf
    have hrew := rewind_walk tm (.rewind q' act.workTapes)
      (.upd0 q' act.workTapes (fun _ => false) 0)
      (fun ip t pos out b hb => by rw [step_cfg1]; simp [simTr, mkAct, hb]; ring_nf)
      (fun ip t pos out hb => by rw [step_cfg1]; simp [simTr, mkAct, hb])
      ip' tape out' (3 * (k : ℤ) * L) (3 * (k : ℤ) * (R + 1) - 1)
      (by have := hinv.hLR; nlinarith)
      (hinv.hgrid.2 _ (Or.inl (by omega)))
      (fun p hp1 hp2 => holdsGrid_isSome hk hinv.hgrid hp1 hp2)
      (3 * k * (R + 1 - L).toNat) (3 * (k : ℤ) * (R + 1) - 1)
      (by
        have h1 : ((3 * k * (R + 1 - L).toNat : ℕ) : ℤ) = 3 * (k : ℤ) * (R + 1 - L) := by
          push_cast; rw [Int.toNat_of_nonneg (by have := hinv.hLR; omega)]
        linarith)
      le_rfl
    have hcarry_init : (fun _ : Fin k => false) =
        fun i => decide (c.workTapePos i = L - 1 ∧ (act.workTapes i).2 = .pos) := by
      funext i; have := (hinv.hpos i).1; simp [show c.workTapePos i ≠ L - 1 by omega]
    rw [hcarry_init] at hrew
    obtain ⟨t1, hupd, hgrid1⟩ := upd_sweep tm L R hinv.hLR c.workTapePos c.workTapes
      act.workTapes q' ip' out' (R + 1 - L).toNat L tape le_rfl (by have := hinv.hLR; omega)
      (fun w h1 h2 => by omega) (fun w h1 h2 => hinv.hgrid.1 w h1 h2) hinv.hgrid.2
    have hR'_iff : (∃ i, R < (tm.step c).workTapePos i) ↔
        (∃ i, c.workTapePos i = R ∧ (act.workTapes i).2 = .pos) := by
      constructor <;> rintro ⟨i, hi⟩ <;> refine ⟨i, ?_⟩
      · have hp := (hinv.hpos i).2
        rw [hc', Action.apply_workTapePos] at hi; dsimp only at hi
        cases hm : (act.workTapes i).2 <;> simp [hm, SignType.cast] at hi ⊢ <;> omega
      · rw [hc', Action.apply_workTapePos]; dsimp only
        rw [hi.1, hi.2]; simp [SignType.cast]
    have hposPos_bound : ∀ i, L ≤ posPos c.workTapePos act.workTapes i ∧
        posPos c.workTapePos act.workTapes i ≤ R' := by
      intro i
      have hp := hinv.hpos i
      unfold posPos
      split_ifs with hm
      · refine ⟨by omega, ?_⟩
        by_cases hR : c.workTapePos i = R
        · have hex : ∃ j, R < (tm.step c).workTapePos j := hR'_iff.mpr ⟨i, hR, hm⟩
          simp [R', hex, hR]
        · omega
      · exact ⟨hp.1, hp.2.trans hR_le⟩
    have hneg_start : ∃ t2 : ℤ → Option Bool,
        RunInRange (simTM tm) (3 * (k : ℤ) * L' - 1) (3 * (k : ℤ) * (R' + 1))
          (cfg1 (some (.upd0 q' act.workTapes (fun i => decide (c.workTapePos i = R ∧
            (act.workTapes i).2 = .pos)) 0)) ip' t1 (3 * (k : ℤ) * (R + 1)) out')
          (cfg1 (some (.neg2 q' act.workTapes (fun _ => false) ⟨k, Nat.lt_succ_self k⟩)) ip' t2
            (3 * (k : ℤ) * (R' + 1) - 1) out') ∧
        HoldsGrid k L R' (posPos c.workTapePos act.workTapes)
          (updatedTapes c.workTapePos c.workTapes act.workTapes) t2 := by
      have hnone1 : t1 (3 * (k : ℤ) * (R + 1)) = none := hgrid1.2 _ (Or.inr le_rfl)
      have hLR := hinv.hLR
      by_cases hR' : ∃ i, R < (tm.step c).workTapePos i
      · have hR'eq : R' = R + 1 := by simp [R', hR']
        have hany : anyTrue (fun i => decide (c.workTapePos i = R ∧ (act.workTapes i).2 = .pos)) =
            true := by
          unfold anyTrue; simp only [decide_eq_true_eq]; exact hR'_iff.mp hR'
        have hs0 : (simTM tm).step (cfg1 (some (.upd0 q' act.workTapes
            (fun i => decide (c.workTapePos i = R ∧ (act.workTapes i).2 = .pos)) 0))
            ip' t1 (3 * (k : ℤ) * (R + 1)) out') =
            cfg1 (some (.extR0 q' act.workTapes (fun i => decide (c.workTapePos i = R ∧
              (act.workTapes i).2 = .pos)) 0)) ip' t1 (3 * (k : ℤ) * (R + 1)) out' := by
          rw [step_cfg1]
          simp only [simTr, Fin.val_zero, hk, ↓reduceDIte, hnone1, hany, ↓reduceIte, mkAct,
            moveInputPos_zero, Option.toList_none, List.append_nil, SignType.coe_zero, add_zero]
        obtain ⟨t2, hext, hgrid2⟩ := extR_loop tm L R hinv.hLR c.workTapePos c.workTapes
          act.workTapes q' ip' out' hinv.hpos (fun i => hinv.hblank i (R + 1) (Or.inr (by omega)))
          k 0 (by omega) t1 hgrid1.1 (fun j hj => by omega) (by simpa using hgrid1.2)
        simp only [Nat.cast_zero, mul_zero, add_zero] at hext
        have hs1 : (simTM tm).step (cfg1 (some (.extR0 q' act.workTapes (fun i => decide
            (c.workTapePos i = R ∧ (act.workTapes i).2 = .pos)) ⟨k, Nat.lt_succ_self k⟩))
            ip' t2 (3 * (k : ℤ) * (R + 2)) out') =
            cfg1 (some (.neg2 q' act.workTapes (fun _ => false) ⟨k, Nat.lt_succ_self k⟩))
              ip' t2 (3 * (k : ℤ) * (R + 2) - 1) out' := by
          rw [step_cfg1]; simp [simTr, mkAct]; ring_nf
        rw [hR'eq, show R + 1 + 1 = R + 2 by ring]
        refine ⟨t2, runInRange_trans
          (runInRange_step1 hs0 (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith))
          (runInRange_trans (runInRange_mono hext (by nlinarith) (by nlinarith))
            (runInRange_step1 hs1 (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith))),
          hgrid2⟩
      · have hR'eq : R' = R := by simp [R', hR']
        have hany : anyTrue (fun i => decide (c.workTapePos i = R ∧ (act.workTapes i).2 = .pos)) =
            false := by
          unfold anyTrue; simp only [decide_eq_false_iff_not, decide_eq_true_eq, ← hR'_iff]
          exact hR'
        have hs0 : (simTM tm).step (cfg1 (some (.upd0 q' act.workTapes
            (fun i => decide (c.workTapePos i = R ∧ (act.workTapes i).2 = .pos)) 0))
            ip' t1 (3 * (k : ℤ) * (R + 1)) out') =
            cfg1 (some (.neg2 q' act.workTapes (fun _ => false) ⟨k, Nat.lt_succ_self k⟩)) ip' t1
              (3 * (k : ℤ) * (R + 1) - 1) out' := by
          rw [step_cfg1]
          simp only [simTr, Fin.val_zero, hk, ↓reduceDIte, hnone1, hany, Bool.false_eq_true,
            ↓reduceIte, mkAct, moveInputPos_zero, Option.toList_none, List.append_nil,
            SignType.coe_neg_one]
          congr 1
        rw [hR'eq]
        exact ⟨t1, runInRange_step1 hs0 (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith),
          hgrid1⟩
    obtain ⟨t2, hstep_extR, hgrid2⟩ := hneg_start
    have hcarry_neg0 : (fun _ : Fin k => false) = fun i =>
        decide (posPos c.workTapePos act.workTapes i = R' + 1 ∧ (act.workTapes i).2 = .neg) := by
      funext i; have := (hposPos_bound i).2
      simp [show posPos c.workTapePos act.workTapes i ≠ R' + 1 by omega]
    rw [hcarry_neg0] at hstep_extR
    obtain ⟨t3, hneg, hgrid3⟩ := neg_sweep tm L R' (hinv.hLR.trans hR_le) c.workTapePos
      (updatedTapes c.workTapePos c.workTapes act.workTapes) act.workTapes q' ip' out'
      (R' + 1 - L).toNat R' t2 le_rfl (by have := hinv.hLR; omega)
      hgrid2.1 (fun w h1 h2 => by omega) hgrid2.2
    have hL'_iff : (∃ i, (tm.step c).workTapePos i < L) ↔
        (∃ i, posPos c.workTapePos act.workTapes i = L ∧ (act.workTapes i).2 = .neg) := by
      constructor <;> rintro ⟨i, hi⟩ <;> refine ⟨i, ?_⟩
      · have hp := (hinv.hpos i).1
        rw [hc', Action.apply_workTapePos] at hi; dsimp only at hi
        cases hm : (act.workTapes i).2 <;> simp [hm, SignType.cast, posPos] at hi ⊢ <;> omega
      · rw [hc', Action.apply_workTapePos]; dsimp only
        have hnp : c.workTapePos i + (act.workTapes i).2 =
            nextPos c.workTapePos act.workTapes i := rfl
        rw [hnp, nextPos_eq_posPos_neg, ite_eq_left_iff.mpr fun h => absurd hi.2 h, hi.1]; omega
    have htapes_eq :
        updatedTapes c.workTapePos c.workTapes act.workTapes = (tm.step c).workTapes := by
      funext i z
      rw [hc', Action.apply_workTapes, updatedTapes]; dsimp only
      cases hwa : (act.workTapes i).1 with
      | none => simp [applySymWrite]
      | some s =>
        by_cases hz : z = c.workTapePos i
        · subst hz; simp [applySymWrite]
        · simp [hz]
    have hpos_eq : nextPos c.workTapePos act.workTapes = (tm.step c).workTapePos := by
      funext i; rw [hc', Action.apply_workTapePos]; rfl
    have hinv_tail : L' ≤ R' ∧
        (∀ i, L' ≤ (tm.step c).workTapePos i ∧ (tm.step c).workTapePos i ≤ R') ∧
        (∀ i z, z < L' ∨ R' < z → (tm.step c).workTapes i z = none) := by
      refine ⟨by have := hinv.hLR; omega, fun i => ?_, fun i z hz => ?_⟩
      · have hp := hinv.hpos i
        rw [hc', Action.apply_workTapePos]; dsimp only
        refine ⟨?_, ?_⟩
        · by_cases hlt : c.workTapePos i + (act.workTapes i).2 < L
          · have hex : ∃ j, (tm.step c).workTapePos j < L := ⟨i, by rw [hc']; exact hlt⟩
            simp only [L', hex, ↓reduceIte]
            cases (act.workTapes i).2 <;> simp [SignType.cast] at hlt ⊢ <;> omega
          · omega
        · by_cases hgt : R < c.workTapePos i + (act.workTapes i).2
          · have hex : ∃ j, R < (tm.step c).workTapePos j := ⟨i, by rw [hc']; exact hgt⟩
            simp only [R', hex, ↓reduceIte]
            cases (act.workTapes i).2 <;> simp [SignType.cast] at hgt ⊢ <;> omega
          · omega
      · rw [← htapes_eq, updatedTapes]
        have hp := hinv.hpos i
        have hne : z ≠ c.workTapePos i := by rcases hz with h | h <;> omega
        rw [ite_eq_right_iff.mpr fun h => absurd h hne]
        exact hinv.hblank i z (hz.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    set carryL : Fin k → Bool := fun i =>
      decide (posPos c.workTapePos act.workTapes i = L ∧ (act.workTapes i).2 = .neg)
    have hfin : ∃ t4 : ℤ → Option Bool,
        RunInRange (simTM tm) (3 * (k : ℤ) * L' - 1) (3 * (k : ℤ) * (R' + 1))
          (cfg1 (some (.neg2 q' act.workTapes carryL ⟨k, Nat.lt_succ_self k⟩)) ip' t3
            (3 * (k : ℤ) * L - 1) out')
          (cfg1 (some (.read0 q' (fun _ => none) 0)) ip' t4 (3 * (k : ℤ) * L') out') ∧
        HoldsGrid k L' R' (tm.step c).workTapePos (tm.step c).workTapes t4 := by
      have hnone3 : t3 (3 * (k : ℤ) * L - 1) = none := hgrid3.2 _ (Or.inl (by omega))
      have hLR := hinv.hLR
      by_cases hL' : ∃ i, (tm.step c).workTapePos i < L
      · have hL'eq : L' = L - 1 := by simp [L', hL']
        have hany : anyTrue carryL = true := by
          unfold anyTrue carryL; simp only [decide_eq_true_eq]; exact hL'_iff.mp hL'
        have hs0 : (simTM tm).step
            (cfg1 (some (.neg2 q' act.workTapes carryL ⟨k, Nat.lt_succ_self k⟩)) ip' t3
              (3 * (k : ℤ) * L - 1) out') =
            cfg1 (some (.extL2 q' act.workTapes carryL ⟨k, Nat.lt_succ_self k⟩)) ip' t3
              (3 * (k : ℤ) * L - 1) out' := by
          rw [step_cfg1]
          simp only [simTr, hk, ↓reduceDIte, hnone3, hany, ↓reduceIte, mkAct,
            moveInputPos_zero, Option.toList_none, List.append_nil, SignType.coe_zero, add_zero]
        have hbl : ∀ i, updatedTapes c.workTapePos c.workTapes act.workTapes i (L - 1) = none := by
          intro i
          have hne : L - 1 ≠ c.workTapePos i := by have := (hinv.hpos i).1; omega
          simp [updatedTapes, hne, hinv.hblank i (L - 1) (Or.inl (by omega))]
        obtain ⟨t4, hext, hgrid4⟩ := extL_loop tm L R' (hinv.hLR.trans hR_le) c.workTapePos
          (updatedTapes c.workTapePos c.workTapes act.workTapes) act.workTapes q' ip' out'
          hposPos_bound hbl k le_rfl t3 hgrid3.1 (fun j hj => by omega)
          (fun p hp => hgrid3.2 p (hp.elim (fun h => Or.inl (by linarith)) Or.inr))
        have hpos_eq' : 3 * (k : ℤ) * (L - 1) + 3 * (k : ℤ) - 1 = 3 * (k : ℤ) * L - 1 := by ring
        rw [hpos_eq'] at hext
        have hs1 : (simTM tm).step
            (cfg1 (some (.extL2 q' act.workTapes carryL 0)) ip' t4
              (3 * (k : ℤ) * (L - 1) - 1) out') =
            cfg1 (some (.read0 q' (fun _ => none) 0)) ip' t4 (3 * (k : ℤ) * (L - 1)) out' := by
          rw [step_cfg1]; simp [simTr, mkAct]
        rw [hL'eq, ← htapes_eq, ← hpos_eq]
        exact ⟨t4, runInRange_trans
          (runInRange_step1 hs0 (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith))
          (runInRange_trans (runInRange_mono hext (by nlinarith) (by nlinarith))
            (runInRange_step1 hs1 (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith))),
          hgrid4⟩
      · have hL'eq : L' = L := by simp [L', hL']
        have hany : anyTrue carryL = false := by
          unfold anyTrue carryL
          simp only [decide_eq_false_iff_not, decide_eq_true_eq, ← hL'_iff]
          exact hL'
        have hs0 : (simTM tm).step
            (cfg1 (some (.neg2 q' act.workTapes carryL ⟨k, Nat.lt_succ_self k⟩)) ip' t3
              (3 * (k : ℤ) * L - 1) out') =
            cfg1 (some (.read0 q' (fun _ => none) 0)) ip' t3 (3 * (k : ℤ) * L) out' := by
          rw [step_cfg1]
          simp only [simTr, hk, ↓reduceDIte, hnone3, hany, Bool.false_eq_true, ↓reduceIte, mkAct,
            moveInputPos_zero, Option.toList_none, List.append_nil, SignType.coe_one,
            sub_add_cancel]
        rw [hL'eq, ← htapes_eq, ← hpos_eq]
        exact ⟨t3, runInRange_step1 hs0 (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith),
          hgrid3⟩
    obtain ⟨t4, hstep_extL, hgrid4⟩ := hfin
    have hLR := hinv.hLR
    have hrun_all : RunInRange (simTM tm) (3 * (k : ℤ) * L' - 1) (3 * (k : ℤ) * (R' + 1))
        (cfg1 (some (.read0 q (fun _ => none) 0)) c.inputPos tape (3 * (k : ℤ) * L) c.output)
        (cfg1 (some (.read0 q' (fun _ => none) 0)) ip' t4 (3 * (k : ℤ) * L') out') :=
      runInRange_trans (runInRange_mono hread (by nlinarith) (by nlinarith))
        (runInRange_trans (runInRange_step1 hstep_rew (by nlinarith) (by nlinarith)
            (by nlinarith) (by nlinarith))
          (runInRange_trans (runInRange_mono hrew (by nlinarith) (by nlinarith))
            (runInRange_trans (runInRange_mono hupd (by nlinarith) (by nlinarith))
              (runInRange_trans hstep_extR
                (runInRange_trans (runInRange_mono hneg (by nlinarith) (by nlinarith))
                  hstep_extL)))))
    refine ⟨_, hrun_all, by simp [hc', Action.apply, out'], by simp [hc', Action.apply, ip'], ?_⟩
    have hcs : (tm.step c).state = some q' := by rw [hc', Action.apply_state, hact]
    simp only [hcs]
    exact ⟨t4, by simp [hc', Action.apply, ip', out', L'],
      ⟨hinv_tail.1, hinv_tail.2.1, hinv_tail.2.2, hgrid4⟩⟩

private lemma sim_run_prefix {k : ℕ} (hk : 0 < k) {State : Type} (tm : MultiTapeTM k Bool State)
    {x : List Bool} {s : ℕ} (hs : tm.RunsInSpace x s) :
    ∀ t : ℕ, (∀ u < t, ¬(tm.runFrom (tm.initCfg x) u).Halted) →
      ∃ L R : ℤ, -(s : ℤ) ≤ L ∧ R ≤ s ∧
        let c := tm.runFrom (tm.initCfg x) t
        match c.state with
        | none => ∃ d, RunInRange (simTM tm) (-(3 * (k : ℤ) * s + 1)) (3 * (k : ℤ) * (s + 1))
            ((simTM tm).initCfg x) d ∧ d.Halted ∧ d.output = c.output
        | some q => ∃ tape, RunInRange (simTM tm) (-(3 * (k : ℤ) * s + 1)) (3 * (k : ℤ) * (s + 1))
            ((simTM tm).initCfg x)
            (cfg1 (some (.read0 q (fun _ => none) 0)) c.inputPos tape
              (3 * (k : ℤ) * L) c.output) ∧ Inv k L R c tape := by
  intro t
  induction t with
  | zero =>
    intro _
    obtain ⟨tape, hinit, hgrid⟩ := init_run hk tm x
    refine ⟨0, 0, by omega, by omega, ?_⟩
    exact ⟨tape, runInRange_mono hinit (by nlinarith) (by nlinarith),
      ⟨le_rfl, fun _ => ⟨le_rfl, le_rfl⟩, fun _ _ _ => rfl, hgrid⟩⟩
  | succ t ih =>
    intro hnh
    obtain ⟨L, R, hL, hR, hprev⟩ := ih (fun u hu => hnh u (Nat.lt_succ_of_lt hu))
    have hqt : ¬(tm.runFrom (tm.initCfg x) t).Halted := hnh t (Nat.lt_succ_self t)
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hqt
    simp only [hq] at hprev
    obtain ⟨tape, hrun, hinv⟩ := hprev
    have hstep := sim_step hk tm hq hinv
    dsimp only at hstep
    rw [← MultiTapeTM.runFrom_succ] at hstep
    set c' := tm.runFrom (tm.initCfg x) (t + 1)
    set L' := if ∃ i, c'.workTapePos i < L then L - 1 else L
    set R' := if ∃ i, R < c'.workTapePos i then R + 1 else R
    have hL' : -(s : ℤ) ≤ L' := by
      unfold L'
      split_ifs with h
      · obtain ⟨i, hi⟩ := h
        have hnat : (c'.workTapePos i).natAbs < s := natAbs_workTapePos_lt_spaceUsed hs (t + 1) i
        have hdiff : |(tm.step (tm.runFrom (tm.initCfg x) t)).workTapePos i -
            (tm.runFrom (tm.initCfg x) t).workTapePos i| ≤ 1 := by
          rw [MultiTapeTM.step_of_state hq]; exact workTapePos_apply_le _ _ i
        have hp := (hinv.hpos i).1
        rw [← MultiTapeTM.runFrom_succ] at hdiff
        change |c'.workTapePos i - (tm.runFrom (tm.initCfg x) t).workTapePos i| ≤ 1 at hdiff
        rw [abs_le] at hdiff; omega
      · exact hL
    have hR' : R' ≤ s := by
      unfold R'
      split_ifs with h
      · obtain ⟨i, hi⟩ := h
        have hnat : (c'.workTapePos i).natAbs < s := natAbs_workTapePos_lt_spaceUsed hs (t + 1) i
        have hdiff : |(tm.step (tm.runFrom (tm.initCfg x) t)).workTapePos i -
            (tm.runFrom (tm.initCfg x) t).workTapePos i| ≤ 1 := by
          rw [MultiTapeTM.step_of_state hq]; exact workTapePos_apply_le _ _ i
        have hp := (hinv.hpos i).2
        rw [← MultiTapeTM.runFrom_succ] at hdiff
        change |c'.workTapePos i - (tm.runFrom (tm.initCfg x) t).workTapePos i| ≤ 1 at hdiff
        rw [abs_le] at hdiff; omega
      · exact hR
    obtain ⟨d, hdrun, hdout, _, hmatch⟩ := hstep
    have hdrun' := runInRange_trans hrun
      (runInRange_mono hdrun (by nlinarith) (by nlinarith))
    refine ⟨L', R', hL', hR', ?_⟩
    dsimp only
    change match c'.state with
      | none => _ | some _ => _
    cases hq' : c'.state with
    | none =>
      simp only [hq'] at hmatch
      exact ⟨d, hdrun', hmatch, hdout⟩
    | some q' =>
      simp only [hq'] at hmatch
      obtain ⟨tape', rfl, hinv'⟩ := hmatch
      exact ⟨tape', hdrun', hinv'⟩

private lemma exists_one_tape_pos {k : ℕ} (hk : 0 < k) {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) {L : Set (List Bool)} {s : ℕ → ℕ}
    (hd : Decides tm L) (hs : SpaceBoundedBy tm s) :
    ∃ (State₁ : Type) (_ : Finite State₁) (tm₁ : MultiTapeTM 1 Bool State₁),
      Decides tm₁ L ∧ SpaceBoundedBy tm₁ (fun n => 6 * k * s n + (3 * k + 2)) ∧
      ∃ t, TimeBoundedBy tm₁ t := by
  let tm₁ := simTM tm
  have hrun_all : ∀ x : List Bool,
      tm₁.Computes x [MultiTapeTM.indicator L x] ∧
      tm₁.RunsInSpace x (6 * k * s x.length + (3 * k + 2)) := by
    intro x
    obtain ⟨u, hu, ho⟩ := hd x
    obtain ⟨T, _, hT⟩ := MultiTapeTM.exists_haltsAt hu
    have hpre := sim_run_prefix hk tm (hs x) T (fun j hj => hT.not_halted hj)
    obtain ⟨_, _, _, _, hres⟩ := hpre
    have hTh : (tm.runFrom (tm.initCfg x) T).state = none := hT.halted
    simp only [hTh] at hres
    obtain ⟨d, ⟨v, hv, hpos⟩, hdH, hdO⟩ := hres
    have hcomp : tm₁.Computes x [MultiTapeTM.indicator L x] := by
      refine ⟨v, hv ▸ hdH, ?_⟩
      rw [hv, hdO]
      have hTeq : tm.runFrom (tm.initCfg x) u = tm.runFrom (tm.initCfg x) T :=
        hT.runFrom_eq (hT.le_of_halted hu)
      exact hTeq ▸ ho
    have hsp : tm₁.RunsInSpace x (6 * k * s x.length + (3 * k + 2)) := by
      rw [runsInSpace_iff_forall_spaceUsed_le]
      intro w
      change ∑ i : Fin 1, (tm₁.visitedByTapeHead (tm₁.initCfg x) w i).card ≤ _
      rw [Fin.sum_univ_one]
      let win : Finset ℤ := Finset.Icc (-(3 * (k : ℤ) * s x.length + 1))
        (3 * (k : ℤ) * (s x.length + 1))
      have hsub : tm₁.visitedByTapeHead (tm₁.initCfg x) w 0 ⊆ win := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
        rw [Finset.mem_Icc]
        rcases le_or_gt (j : ℕ) v with hjv | hjv
        · exact hpos j hjv
        · have heq := MultiTapeTM.runFrom_eq_of_halt tm₁ (tm₁.initCfg x) hjv.le (hv ▸ hdH)
          rw [heq]
          exact hpos v le_rfl
      have hcard : win.card = 6 * k * s x.length + (3 * k + 2) := by
        simp only [win, Int.card_Icc]
        have hlen : 3 * (k : ℤ) * ((s x.length : ℤ) + 1) + 1 -
            -(3 * (k : ℤ) * (s x.length : ℤ) + 1) =
            ((6 * k * s x.length + (3 * k + 2) : ℕ) : ℤ) := by
          push_cast; ring
        rw [hlen, Int.toNat_natCast]
      exact (Finset.card_le_card hsub).trans hcard.le
    exact ⟨hcomp, hsp⟩
  obtain ⟨a, c, hexp⟩ := exists_exponential_time_bound tm₁
  refine ⟨Phase k State, inferInstance, tm₁, fun x => (hrun_all x).1, fun x => (hrun_all x).2,
    fun n => (n + 2) * a * 2 ^ (c * (6 * k * s n + (3 * k + 2))), fun x => ?_⟩
  obtain ⟨u, hu, _⟩ := (hrun_all x).1
  exact hexp x _ (hrun_all x).2 ⟨u, hu⟩

-- ---------------------------------------------------------------------------
-- 7. Relabel to Fin (2 ^ b) with initial state 0
-- ---------------------------------------------------------------------------

private lemma relabel_to_fin_pow {State : Type} [Finite State]
    (tm : MultiTapeTM 1 Bool State) :
    ∃ (b : ℕ) (_ : 0 < b) (tm' : MultiTapeTM 1 Bool (Fin (2 ^ b))) (f : State → Fin (2 ^ b)),
      tm'.q₀ = ⟨0, Nat.two_pow_pos b⟩ ∧ IsRelabelling f tm tm' := by
  classical
  obtain ⟨N, ⟨σ⟩⟩ := Finite.exists_equiv_fin State
  let b := max 1 (Nat.log 2 N + 1)
  have hb : 0 < b := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hNb : N < 2 ^ b := by
    have h1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide) N
    exact h1.trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  let swap0 : Equiv.Perm (Fin N) :=
    Equiv.swap (σ tm.q₀) ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) (σ tm.q₀).isLt⟩
  let f : State → Fin (2 ^ b) := fun q => ⟨(swap0 (σ q)).val, (swap0 (σ q)).isLt.trans hNb⟩
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ h
    have hv : (f q₁).val = (f q₂).val := congrArg Fin.val h
    exact σ.injective (swap0.injective (Fin.ext hv))
  have hf0 : f tm.q₀ = ⟨0, Nat.two_pow_pos b⟩ := by
    apply Fin.ext; simp [f, swap0]
  let tr' : Fin (2 ^ b) → Option Bool → (Fin 1 → Option Bool) → Action 1 Bool (Fin (2 ^ b)) :=
    fun j a w =>
      if h : ∃ q, f q = j then relabelAction f (tm.tr h.choose a w)
      else ⟨0, fun _ => (none, 0), none, none⟩
  let tm' : MultiTapeTM 1 Bool (Fin (2 ^ b)) := MultiTapeTM.ofTr ⟨0, Nat.two_pow_pos b⟩ tr'
  refine ⟨b, hb, tm', f, rfl, ?_⟩
  refine ⟨hf0.symm, fun q a w => ?_⟩
  rw [MultiTapeTM.tr_ofTr]
  simp only [tr']
  have hex : ∃ q', f q' = f q := ⟨q, rfl⟩
  simp only [hex, ↓reduceDIte]
  rw [hf_inj hex.choose_spec]

-- ---------------------------------------------------------------------------
-- 8. Public internal entry point
-- ---------------------------------------------------------------------------

theorem exists_one_tape_of_mem_DSPACE {s : ℕ → ℕ} {L : Set (List Bool)}
    (hL : L ∈ DSPACE s) :
    ∃ (c₁ c₂ b : ℕ) (_ : 0 < b) (tm : MultiTapeTM 1 Bool (Fin (2 ^ b))),
      tm.q₀ = ⟨0, Nat.two_pow_pos b⟩ ∧
      Decides tm L ∧
      SpaceBoundedBy tm (fun n => c₁ * s n + c₂) ∧
      ∃ t, TimeBoundedBy tm t := by
  obtain ⟨c₁, c₂, k, State, hFin, tm, hd, hs, t, ht⟩ := mem_DSPACE_iff.mp hL
  cases k with
  | zero =>
    obtain ⟨tm₁, hd₁, hs₁, ht₁⟩ := exists_one_tape_zero (s := s) tm hd ht
    obtain ⟨b, hb, tm', f, hq0, hrel⟩ := relabel_to_fin_pow tm₁
    exact ⟨0, 1, b, hb, tm', hq0, hrel.decides_iff.mpr hd₁, hrel.spaceBoundedBy_iff.mpr hs₁,
      t, hrel.timeBoundedBy_iff.mpr ht₁⟩
  | succ k =>
    obtain ⟨State₁, hFin₁, tm₁, hd₁, hs₁, t₁, ht₁⟩ :=
      exists_one_tape_pos (Nat.succ_pos k) tm hd hs
    obtain ⟨b, hb, tm', f, hq0, hrel⟩ := relabel_to_fin_pow tm₁
    refine ⟨6 * (k + 1) * c₁, 6 * (k + 1) * c₂ + (3 * (k + 1) + 2), b, hb, tm', hq0,
      hrel.decides_iff.mpr hd₁, ?_, t₁, hrel.timeBoundedBy_iff.mpr ht₁⟩
    rw [hrel.spaceBoundedBy_iff]
    exact hs₁.mono fun n => le_of_eq (by simp only [Nat.succ_eq_add_one]; ring)

end Cslib.Complexity.PSPACEL.Internal.OneTape
