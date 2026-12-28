/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.RandomizedLogSpace
public import CSLibExt.Complexity.KeyTheorems.FOTC.Internal.LogSpaceLib
import Mathlib.Tactic

/-! # Fair-bit transitions for fixed-width register programs

The nondeterministic register compiler permits either bit when filling a guess register.
Select precisely the bit supplied to the transition on that step. A halt without output is
converted to a rejecting bit; it must not be mistaken for the singleton word containing false.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine

open _root_.Turing Cslib.Complexity.FOTC.Internal Cslib.Complexity.Classes

variable {R : ℕ} {L : Type}

/-- **Register transition driven by one fair bit.** During a register guess the current coin
is written to the scanned bit cell. On all other steps the register compiler supplies the
transition, including the rewind at the end of the guessed word. -/
def rawTable (hR : 0 < R) (P : RegProg R L) (b : Bool) (q : CompState R L)
    (i : Option Bool) (w : Fin R → Option Bool) : Action R Bool (CompState R L) :=
  match q with
  | .guessRun r dst =>
    if (w r).isSome then ⟨0, workOne r (some (some b), .pos), none, some (.guessRun r dst)⟩
    else ⟨0, workOne r (none, .neg), none, some (.rew1 r dst)⟩
  | _ => compileDet hR P q i w

private theorem raw_allowed (hR : 0 < R) (P : RegProg R L) (b : Bool) (q : CompState R L)
    (i : Option Bool) (w : Fin R → Option Bool) :
    (compile hR P).Tr q i w (rawTable hR P b q i w) := by
  cases q <;> try rfl
  case guessRun r dst => cases h : w r <;> cases b <;> simp [compile, rawTable, h]

/-- **Boolean halting convention.** Emit nothing on running steps. On a halting transition
emit the supplied bit, or false for a silent halt. State and tape operations are unchanged. -/
def boolHalt {Q : Type} (a : Action R Bool Q) : Action R Bool Q :=
  {a with output := if a.state.isNone then some (a.output.getD false) else none}

/-- **Coin-driven register table with Boolean output.** Use the supplied coin at guess steps
and turn a silent halt into an explicit rejection. -/
def table (hR : 0 < R) (P : RegProg R L) (b : Bool) (q : CompState R L)
    (i : Option Bool) (w : Fin R → Option Bool) : Action R Bool (CompState R L) :=
  boolHalt (rawTable hR P b q i w)

/-- **A coin-selected transition is a valid compiler step.** At every configuration the raw
successor chosen by either coin is a permitted transition of the nondeterministic table. -/
theorem raw_step (hR : 0 < R) (P : RegProg R L) (b : Bool) {x : List Bool}
    (c : Cfg R Bool (CompState R L) x) :
    (compile hR P).Step c (Cslib.Turing.MultiTapeTM.stepWith (rawTable hR P b) c) := by
  cases h : c.state with
  | none => simp [MultiTapeNTM.Step, Cslib.Turing.MultiTapeTM.stepWith, h]
  | some q =>
    simp only [MultiTapeNTM.Step, Cslib.Turing.MultiTapeTM.stepWith, h]
    exact ⟨_, raw_allowed hR P b q _ _, rfl⟩

private def eraseOutput {Q : Type} {x : List Bool} (c : Cfg R Bool Q x) : Cfg R Bool Q x :=
  {c with output := []}

private theorem erase_step (hR : 0 < R) (P : RegProg R L) (b : Bool) {x : List Bool}
    {c d : Cfg R Bool (CompState R L) x} (h : eraseOutput c = eraseOutput d) :
    eraseOutput (Cslib.Turing.MultiTapeTM.stepWith (table hR P b) c) =
      eraseOutput (Cslib.Turing.MultiTapeTM.stepWith (rawTable hR P b) d) := by
  cases c with | mk q p w pos out =>
    cases d with | mk q' p' w' pos' out' =>
      simp only [eraseOutput, Cfg.mk.injEq, and_true] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      cases q <;> rfl

private theorem erase_run (hR : 0 < R) (P : RegProg R L) (x : List Bool) (r : ℕ → Bool) (t : ℕ) :
    eraseOutput (coinRun .initScan (table hR P) x r t) =
      eraseOutput (coinRun .initScan (rawTable hR P) x r t) := by
  induction t with
  | zero => rfl
  | succ t ih => exact erase_step hR P (r t) ih

private def rawPath (hR : 0 < R) (P : RegProg R L) (x : List Bool) (r : ℕ → Bool) (t : ℕ) :
    (compile hR P).ComputationPath x where
  length := t
  toFun i := coinRun .initScan (rawTable hR P) x r i.val
  step i := raw_step hR P (r i.val) _
  head_eq := rfl

/-- **Space for every randomized register branch.** With $R>0$ register tapes, all cells that
were nonblank by any finite horizon number at most $3R(1+\lfloor\log_2(|x|+2)\rfloor)$,
independently of the coins, the program and whether the computation has halted. -/
theorem table_space (hR : 0 < R) (P : RegProg R L) (x : List Bool) (r : ℕ → Bool) (T : ℕ) :
    ({ij : Fin R × ℤ | ∃ t ≤ T, (coinRun .initScan (table hR P) x r t).workTapes ij.1 ij.2 ≠ none}
      : Set (Fin R × ℤ)).encard ≤ (3 * R * (Nat.log 2 (x.length + 2) + 1) : ℕ) := by
  classical
  let p := rawPath hR P x r T
  let positions (i : Fin R) := MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath i
  let visited := Finset.univ.biUnion fun i : Fin R => (positions i).image fun z => (i, z)
  have sub : {ij : Fin R × ℤ | ∃ t ≤ T,
      (coinRun .initScan (table hR P) x r t).workTapes ij.1 ij.2 ≠ none} ⊆ (visited : Set _) := by
    rintro ⟨i, z⟩ ⟨t, ht, h⟩
    let j : Fin (p.length + 1) := ⟨t, by change t < T + 1; omega⟩
    have hh := congrArg (fun c => c.workTapes i z) (erase_run hR P x r t)
    have hp : z ∈ positions i := MultiTapeNTM.RunPath.visitedByTapeHead_take_subset p.toRunPath j i
      (MultiTapeNTM.RunPath.mem_visitedByTapeHead_of_workTapes_ne (p.toRunPath.take j) (by
        rw [RelSeries.last_take, RelSeries.head_take, p.head_eq]
        exact hh ▸ h))
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨z, hp, rfl⟩⟩
  have hcnt : visited.card ≤ p.space := Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
  have hsp := compile_runsInSpace hR P x p
  have hlog : Nat.log 2 (x.length + 1) ≤ Nat.log 2 (x.length + 2) := Nat.log_mono_right (by omega)
  calc _ ≤ (visited : Set _).encard := Set.encard_le_encard sub
       _ = (visited.card : ℕ∞) := by simp
       _ ≤ _ := by exact_mod_cast (hcnt.trans hsp).trans (by nlinarith [Nat.mul_le_mul_left R hlog])

private def verdictShape {Q : Type} {x : List Bool} (c : Cfg R Bool Q x) : Prop :=
  match c.state with
  | none => ∃ b : Bool, c.output = [b]
  | some _ => c.output = []

private theorem run_shape (hR : 0 < R) (P : RegProg R L) (x : List Bool) (r : ℕ → Bool) (t : ℕ) :
    verdictShape (coinRun .initScan (table hR P) x r t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let c := coinRun .initScan (table hR P) x r t
    change verdictShape (Cslib.Turing.MultiTapeTM.stepWith (table hR P (r t)) c)
    change verdictShape c at ih
    cases hs : c.state with
    | none => simpa only [Cslib.Turing.MultiTapeTM.stepWith, hs] using ih
    | some q =>
      have ho : c.output = [] := by simpa only [verdictShape, hs] using ih
      let a := rawTable hR P (r t) q c.inputSymbol c.workTapeSymbols
      change verdictShape (Cslib.Turing.MultiTapeTM.stepWith (table hR P (r t)) c)
      rw [Cslib.Turing.MultiTapeTM.stepWith, hs]
      change verdictShape ((boolHalt a).apply c)
      cases ha : a.state <;> simp [verdictShape, boolHalt, Action.apply, ha, ho]

/-- **Output certifies halting.** On every finite prefix of the Boolean-output register machine,
being halted is equivalent to having emitted a singleton word. A running machine has emitted
nothing. -/
theorem halted_iff_singleton {hR : 0 < R} {P : RegProg R L} {x : List Bool} {r : ℕ → Bool}
    {t : ℕ} : (coinRun .initScan (table hR P) x r t).Halted ↔
      ∃ b : Bool, (coinRun .initScan (table hR P) x r t).output = [b] := by
  have h := run_shape hR P x r t
  unfold verdictShape at h
  split at h
  · rename_i hs
    exact ⟨fun _ => h, fun _ => hs⟩
  · rename_i q hs
    simp [Cfg.Halted, hs, h]

/-- **Following a deterministic compiler segment.** From any time at which the raw coin run
enters a specified deterministic segment of length $k$, it reaches the segment's given end
after exactly $k$ further steps, independently of the intervening coins. -/
theorem follow_detPath (hR : 0 < R) (P : RegProg R L) {x : List Bool} (r : ℕ → Bool)
    {k : ℕ} {u v : Cfg R Bool (CompState R L) x} (path : DetPath (compile hR P) x k u v)
    (start : ℕ) (hu : coinRun .initScan (rawTable hR P) x r start = u) :
    coinRun .initScan (rawTable hR P) x r (start + k) = v := by
  induction path generalizing start with
  | zero => exact hu
  | @succ k u u' v det _ _ _ ih =>
    have step := raw_step hR P (r start) u
    have hu' : coinRun .initScan (rawTable hR P) x r (start + 1) = u' := by
      rw [coinRun, hu]
      exact (det _).mp step
    simpa only [Nat.succ_eq_add_one, Nat.add_right_comm, Nat.add_assoc, Nat.add_comm 1 k]
      using ih (start + 1) hu'

/-- **Initialization of nonempty inputs.** The Boolean-output coin machine reaches its program
entry with input head on the first bit and every register holding zero at the input's binary
width. All coin strings reach the identical ready configuration at the same positive time. -/
theorem table_init_nonempty (hR : 0 < R) (P : RegProg R L) {x : List Bool} (hx : x ≠ []) :
    ∃ k > 0, ∃ c : Cfg R Bool (CompState R L) x, c.state = some (.exec P.start) ∧
      c.inputPos = 1 ∧ ReadyCfg (fun _ => 0) c ∧
      ∀ r, coinRun .initScan (table hR P) x r k = c := by
  obtain ⟨k, c, hk, path, hq, hin, hr⟩ := detPath_init_nonempty hR P hx
  refine ⟨k, hk, c, hq, hin, hr, fun r => ?_⟩
  have he := erase_run hR P x r k
  have hraw := follow_detPath hR P r path 0 rfl
  rw [Nat.zero_add] at hraw
  rw [hraw] at he
  let d := coinRun .initScan (table hR P) x r k
  have hd : d.state = some (.exec P.start) := (congrArg Cfg.state he).trans hq
  have ho : d.output = [] := by
    have hv := run_shape hR P x r k
    change verdictShape d at hv
    simpa only [verdictShape, hd] using hv
  apply Cfg.ext
  · exact hd.trans hq.symm
  · simpa only [eraseOutput] using congrArg Cfg.inputPos he
  · simpa only [eraseOutput] using congrArg Cfg.workTapes he
  · simpa only [eraseOutput] using congrArg Cfg.workTapePos he
  · exact ho.trans hr.2.symm

end Cslib.Complexity.USTCON.Machine
