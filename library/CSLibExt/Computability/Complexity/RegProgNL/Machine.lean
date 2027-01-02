/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.RegProgNL.Run
public import CSLibExt.Computability.Complexity.RegProgNL.Tape
public import CSLibExt.Complexity.InteractiveProofs.IPSubsetPSPACE.Interp
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.DeriveFintype

/-!
# A log-space machine interpreting register programs

The nondeterministic multi-tape machine `Cslib.Complexity.RegProgNL.nlMachine pr K` interprets the
register program `pr` over the oracles `NLOracle`. Every work tape holds a bit list in the sense
of `Cslib.Complexity.RegProgNL.tapeOf`:

* register `r` is a stack on tape `reg r`, bottom bit in cell `1`, with the head on the top bit;
  tape `regM r` holds a ruler of `B` marks and its head stays one cell to the right of the head
  of `reg r`, so that it reads a mark exactly when register `r` has fewer than `B` bits;
* the stack of pending continuations of `seq` and `whl` commands is written one-hot on the tapes
  `kap c`, one for each subcommand `c`, with the ruler tape `kapM`;
* `cnt` is a scratch counter for `read` calls and `dig` holds `n + 1` in binary, `n` the input
  length.

The machine first counts the input on `dig` and lays the rulers of length
`B = K * (⌊log₂ (n + 1)⌋ + 1)`, then interprets the program with the current command in its
finite control. A push that would make a register or the continuation stack longer than `B` has
no transition, so every computation path keeps every head within `B + ⌊log₂ (n + 1)⌋ + 3` cells
of the origin (`Cslib.Complexity.RegProgNL.nlMachine_inWin`).

## Main definitions

- `Cslib.Complexity.RegProgNL.NLTape`: the work tapes.
- `Cslib.Complexity.RegProgNL.NLState`: the control states.
- `Cslib.Complexity.RegProgNL.nlTrans`: the transitions.
- `Cslib.Complexity.RegProgNL.nlMachine`: the machine.
- `Cslib.Complexity.RegProgNL.cfgOf`: configurations whose tapes hold bit lists.
-/

@[expose] public section

namespace Cslib.Complexity.RegProgNL

open _root_.Turing Function Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE

noncomputable section

/-! ### Subcommands -/

section Subs

variable {R P : Type} [DecidableEq R] [DecidableEq P] [Fintype P]

/-- **Subcommands of a program.** The subcommands of the main command and of the procedure
bodies. -/
def allSubs (pr : Prog R NLOracle P) : Finset (Cmd R NLOracle P) :=
  (pr.main.subs ++ (Finset.univ : Finset P).toList.flatMap fun p => (pr.body p).subs).toFinset

/-- The main command is a subcommand of the program. -/
theorem main_mem (pr : Prog R NLOracle P) : pr.main ∈ allSubs pr := by
  simp [allSubs, Cmd.mem_subs_self]

/-- Every procedure body is a subcommand of the program. -/
theorem body_mem (pr : Prog R NLOracle P) (p : P) : pr.body p ∈ allSubs pr := by
  simp only [allSubs, List.mem_toFinset, List.mem_append, List.mem_flatMap, Finset.mem_toList,
    Finset.mem_univ, true_and]
  exact Or.inr ⟨p, Cmd.mem_subs_self _⟩

/-- A subcommand of a subcommand of the program is a subcommand of the program. -/
theorem sub_mem (pr : Prog R NLOracle P) {c d : Cmd R NLOracle P} (hc : c ∈ allSubs pr)
    (hd : d ∈ c.subs) : d ∈ allSubs pr := by
  simp only [allSubs, List.mem_toFinset, List.mem_append, List.mem_flatMap] at hc ⊢
  rcases hc with hc | ⟨p, hp, hc⟩
  · exact Or.inl (Cmd.subs_trans hc hd)
  · exact Or.inr ⟨p, hp, Cmd.subs_trans hc hd⟩

/-- **The subcommand type of a program.** -/
abbrev SubCmd (pr : Prog R NLOracle P) := {c // c ∈ allSubs pr}

/-- **Commands as subcommands.** A subcommand of `pr` as an element of `SubCmd pr`, and the main
command otherwise. -/
def toSubCmd (pr : Prog R NLOracle P) (c : Cmd R NLOracle P) : SubCmd pr :=
  if h : c ∈ allSubs pr then ⟨c, h⟩ else ⟨pr.main, main_mem pr⟩

/-- `toSubCmd` sends a subcommand of the program to itself. -/
theorem toSubCmd_val (pr : Prog R NLOracle P) {c : Cmd R NLOracle P} (h : c ∈ allSubs pr) :
    toSubCmd pr c = ⟨c, h⟩ := by
  simp [toSubCmd, h]

end Subs

/-! ### Tapes, states and actions -/

/-- **The work tapes.** `reg r` holds register `r` and `regM r` its ruler, `kap c` holds the
one-hot column of the continuation stack for `c` and `kapM` its ruler, `cnt` is the scratch
counter of `read` calls and `dig` holds the input length plus one in binary. -/
inductive NLTape (R C : Type) where
  | reg (r : R)
  | regM (r : R)
  | kap (c : C)
  | kapM
  | cnt
  | dig
  deriving DecidableEq, Fintype

/-- **The ruler tapes.** -/
def NLTape.isRuler {R C : Type} : NLTape R C → Bool
  | .regM _ => true
  | .kapM => true
  | _ => false

/-- **The tapes of the continuation stack**, its ruler included. -/
def NLTape.isKap {R C : Type} : NLTape R C → Bool
  | .kap _ => true
  | .kapM => true
  | _ => false

/-- **The control states.** The states `iStart`, `iCount`, `iInc`, `iRet`, `iRul` and `iRw`
count the input and lay the rulers; `exec c` starts the command `c`; `ret` resumes the top
continuation or halts; `pushB r b more` writes the bit `b` on register `r` (then pushes `more`,
if any); `kpush c d` writes the continuation `c` and starts `d`; `rA`, `rB1`, `rB3`, `rD0`,
`rD1` and `rE1` run a `read` call. -/
inductive NLState (R C : Type) (K : ℕ) where
  | iStart
  | iCount
  | iInc (last : Bool)
  | iRet (last : Bool)
  | iRul (t : Fin (K + 1))
  | iRw
  | exec (c : C)
  | ret
  | pushB (r : R) (b : Bool) (more : Option Bool)
  | kpush (c d : C)
  | rA (i o : R)
  | rB1 (i o : R)
  | rB3 (i o : R)
  | rD0 (i o : R)
  | rD1 (i o : R)
  | rE1 (i o : R)
  deriving DecidableEq, Fintype

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] {K : ℕ}

/-- **The number of work tapes.** -/
abbrev nlTapes (R C : Type) [Fintype R] [Fintype C] : ℕ := Fintype.card (NLTape R C)

/-- **Numbering of the work tapes.** -/
def nlTapeIdx : NLTape R C ≃ Fin (nlTapes R C) := Fintype.equivFin _

/-- **What one transition does to a tape**: an optional symbol to write and a head move. -/
abbrev TapeOp := Option (Option Bool) × SignType

/-- **Actions indexed by tapes.** An input head move, the operation on each work tape, an optional
output symbol and the next state (`none` halts). -/
structure NLAct (R C : Type) (K : ℕ) where
  /-- The input head move. -/
  inp : SignType
  /-- The operations on the work tapes. -/
  work : NLTape R C → TapeOp
  /-- The output symbol. -/
  out : Option Bool
  /-- The next state. -/
  nxt : Option (NLState R C K)

/-- **The machine action of a tape-indexed action.** -/
def NLAct.toAction (a : NLAct R C K) : Action (nlTapes R C) Bool (NLState R C K) :=
  ⟨a.inp, fun i => a.work (nlTapeIdx.symm i), a.out, a.nxt⟩

/-- **No operation on any tape.** -/
def noTapeOps : NLTape R C → TapeOp := fun _ => (none, 0)

/-- **Moving a group of tapes.** -/
def moveGroup (g : NLTape R C → Bool) (d : SignType) : NLTape R C → TapeOp :=
  fun T => (none, if g T then d else 0)

/-- **Operating on one tape.** -/
def opOn (T₀ : NLTape R C) (o : TapeOp) : NLTape R C → TapeOp :=
  fun T => (if T = T₀ then o.1 else none, if T = T₀ then o.2 else 0)

/-- **Moving a register and its ruler.** -/
def moveReg (r : R) (d : SignType) : NLTape R C → TapeOp :=
  fun T => (none, if T = .reg r ∨ T = .regM r then d else 0)

/-- **The top continuation.** The continuation `c` whose column reads `true`, if there is one. -/
def decodeTop (rd : NLTape R C → Option Bool) : Option C := by
  classical
  exact if h : ∃ c, rd (.kap c) = some true then some h.choose else none

/-! ### The transitions -/

section Trans

variable {P : Type} [DecidableEq P] [Fintype P] (pr : Prog R NLOracle P) (K : ℕ)

/-- **Transitions of a command start.** In state `exec c`, reading `rd` on the work tapes. -/
def nlExecTrans (c : SubCmd pr) (rd : NLTape R (SubCmd pr) → Option Bool) : List (NLAct R
    (SubCmd pr) K) :=
  match c.val with
  | .skip => [⟨0, noTapeOps, none, some .ret⟩]
  | .push r b =>
    if (rd (.regM r)).isSome then [⟨0, moveReg r 1, none, some (.pushB r b none)⟩] else []
  | .pop r =>
    match rd (.reg r) with
    | some _ => [⟨0, fun T => (if T = .reg r then some none else none,
        if T = .reg r ∨ T = .regM r then -1 else 0), none, some .ret⟩]
    | none => [⟨0, noTapeOps, none, some .ret⟩]
  | .seq c₁ c₂ =>
    if (rd .kapM).isSome then
      [⟨0, moveGroup NLTape.isKap 1, none, some (.kpush (toSubCmd pr c₂) (toSubCmd pr c₁))⟩]
    else []
  | .ifh r cn cf ct => [⟨0, noTapeOps, none, some (.exec (toSubCmd pr (pick cn cf ct (rd
      (.reg r)))))⟩]
  | .whl r onF onT b =>
    if loopOn onF onT (rd (.reg r)) then
      if (rd .kapM).isSome then
        [⟨0, moveGroup NLTape.isKap 1, none, some (.kpush c (toSubCmd pr b))⟩]
      else []
    else [⟨0, noTapeOps, none, some .ret⟩]
  | .proc p => [⟨0, noTapeOps, none, some (.exec (toSubCmd pr (pr.body p)))⟩]
  | .call .guess _ o =>
    if (rd (.regM o)).isSome then
      [⟨0, moveReg o 1, none, some (.pushB o false none)⟩,
        ⟨0, moveReg o 1, none, some (.pushB o true none)⟩]
    else []
  | .call .read i o => [⟨-1, noTapeOps, none, some (.rA i o)⟩]

/-- **The transitions.** In state `q`, reading `a` on the input tape and `rd` on the work tapes.
-/
def nlTrans (q : NLState R (SubCmd pr) K) (a : Option Bool) (rd : NLTape R
    (SubCmd pr) → Option Bool) :
    List (NLAct R (SubCmd pr) K) :=
  match q with
  | .iStart => [⟨0, moveGroup (fun T => T.isRuler || T == .dig) 1, none, some .iCount⟩]
  | .iCount =>
    match a with
    | some _ => [⟨1, noTapeOps, none, some (.iInc false)⟩]
    | none => [⟨0, noTapeOps, none, some (.iInc true)⟩]
  | .iInc last =>
    match rd .dig with
    | some true => [⟨0, opOn .dig (some (some false), 1), none, some (.iInc last)⟩]
    | _ => [⟨0, opOn .dig (some (some true), -1), none, some (.iRet last)⟩]
  | .iRet last =>
    match rd .dig with
    | some _ => [⟨0, opOn .dig (none, -1), none, some (.iRet last)⟩]
    | none => [⟨0, opOn .dig (none, 1), none, some (if last then .iRul 0 else .iCount)⟩]
  | .iRul t =>
    match rd .dig with
    | some _ =>
      if h : t.val < K then
        [⟨0, fun T => (if T.isRuler then some (some true) else none, if T.isRuler then 1 else 0),
            none,
          some (.iRul ⟨t.val + 1, by omega⟩)⟩]
      else [⟨0, opOn .dig (none, 1), none, some (.iRul 0)⟩]
    | none => [⟨0, moveGroup NLTape.isRuler (-1), none, some .iRw⟩]
  | .iRw =>
    match rd .kapM with
    | some _ => [⟨0, moveGroup NLTape.isRuler (-1), none, some .iRw⟩]
    | none => [⟨0, moveGroup NLTape.isRuler 1, none, some (.exec (toSubCmd pr pr.main))⟩]
  | .exec c => nlExecTrans pr K c rd
  | .ret =>
    match decodeTop rd with
    | some c => [⟨0, fun T => match T with
        | .kap _ => (some none, -1)
        | .kapM => (none, -1)
        | _ => (none, 0), none, some (.exec c)⟩]
    | none => [⟨0, noTapeOps, some (rd (.reg pr.res) == some true), none⟩]
  | .pushB r b more =>
    match more with
    | none => [⟨0, opOn (.reg r) (some (some b), 0), none, some .ret⟩]
    | some b' =>
      if (rd (.regM r)).isSome then
        [⟨0, fun T => (if T = .reg r then some (some b) else none,
          if T = .reg r ∨ T = .regM r then 1 else 0), none, some (.pushB r b' none)⟩]
      else []
  | .kpush c d =>
    [⟨0, fun T => match T with
      | .kap e => (some (some (decide (c = e))), 0)
      | _ => (none, 0), none, some (.exec d)⟩]
  | .rA i o =>
    match a with
    | some _ => [⟨-1, noTapeOps, none, some (.rA i o)⟩]
    | none => [⟨0, opOn .cnt (none, 1), none, some (.rB1 i o)⟩]
  | .rB1 i o =>
    match rd (.reg i) with
    | some b => [⟨0, fun T => (if T = .cnt then some (some b) else none,
        if T = .cnt then 1 else if T = .reg i ∨ T = .regM i then -1 else 0), none,
        some (.rB1 i o)⟩]
    | none => [⟨0, moveReg i 1, none, some (.rB3 i o)⟩]
  | .rB3 i o =>
    match rd (.reg i) with
    | some _ => [⟨0, moveReg i 1, none, some (.rB3 i o)⟩]
    | none => [⟨0, fun T => (none, if T = .reg i ∨ T = .regM i ∨ T = .cnt then -1 else 0), none,
        some (.rD0 i o)⟩]
  | .rD0 i o =>
    match rd .cnt with
    | some _ => [⟨0, opOn .cnt (none, -1), none, some (.rD0 i o)⟩]
    | none => [⟨0, opOn .cnt (none, 1), none, some (.rD1 i o)⟩]
  | .rD1 i o =>
    match rd .cnt with
    | some true => [⟨1, opOn .cnt (some (some false), -1), none, some (.rD0 i o)⟩]
    | some false => [⟨0, opOn .cnt (some (some true), 1), none, some (.rD1 i o)⟩]
    | none => [⟨0, opOn .cnt (none, -1), none, some (.rE1 i o)⟩]
  | .rE1 i o =>
    match rd .cnt with
    | some _ => [⟨0, opOn .cnt (some none, -1), none, some (.rE1 i o)⟩]
    | none =>
      if (rd (.regM o)).isSome then
        [⟨0, moveReg o 1, none, some (.pushB o (a.getD false) (some a.isSome))⟩]
      else []

/-- **The interpreter.** The nondeterministic multi-tape machine over the work tapes `NLTape` and
the
control states `NLState` whose transitions are `nlTrans pr K`. -/
def nlMachine : MultiTapeNTM (nlTapes R (SubCmd pr)) Bool (NLState R (SubCmd pr) K) where
  q₀ := .iStart
  Tr q a w act := ∃ t ∈ nlTrans pr K q a (fun T => w (nlTapeIdx T)), act = t.toAction

end Trans

/-! ### Configurations holding bit lists -/

section Cfgs

variable (x : List Bool)

/-- **The input symbol at a head position.** -/
def inputAtPos (ip : Fin (x.length + 2)) : Option Bool :=
  if ip.val = 0 then none else x[ip.val - 1]?

/-- **Configurations whose tapes hold bit lists.** State `q`, input head `ip`, tape `T` holding
`tapeOf (L T)` with its head on cell `H T`, output `out`. -/
def cfgOf (q : Option (NLState R C K)) (ip : Fin (x.length + 2)) (L : NLTape R C → List Bool)
    (H : NLTape R C → ℤ) (out : List Bool) : Cfg (nlTapes R C) Bool (NLState R C K) x :=
  ⟨q, ip, fun i => tapeOf (L (nlTapeIdx.symm i)), fun i => H (nlTapeIdx.symm i), out⟩

variable {x}

/-- Moving the input head right from a cell before the right boundary advances it by one. -/
theorem moveInputPos_one {n : ℕ} (j : ℕ) (h : j + 1 < n + 2) :
    moveInputPos (⟨j, by omega⟩ : Fin (n + 2)) 1 = ⟨j + 1, h⟩ := by
  apply Fin.ext
  have := val_moveInputPos_eq (⟨j, by omega⟩ : Fin (n + 2)) 1
  simp only [SignType.coe_one] at this ⊢
  omega

/-- Moving the input head left from a cell after the left boundary moves it back by one. -/
theorem moveInputPos_negOne {n : ℕ} (j : ℕ) (h : j + 1 < n + 2) :
    moveInputPos (⟨j + 1, h⟩ : Fin (n + 2)) (-1) = ⟨j, by omega⟩ := by
  apply Fin.ext
  have := val_moveInputPos_eq (⟨j + 1, h⟩ : Fin (n + 2)) (-1)
  simp only [SignType.coe_neg, SignType.coe_one] at this ⊢
  omega

/-- Input cell `j + 1` holds `x[j]` for $j < |x|$. -/
theorem inputAtPos_of_lt {j : ℕ} (h : j < x.length) :
    inputAtPos x ⟨j + 1, by omega⟩ = some (x[j]'h) := by
  simp [inputAtPos, List.getElem?_eq_getElem h]

/-- The right boundary cell `|x| + 1` of the input holds the blank. -/
theorem inputAtPos_last : inputAtPos x ⟨x.length + 1, by omega⟩ = none := by
  simp [inputAtPos]

private theorem inputAtPos_zero : inputAtPos x ⟨0, by omega⟩ = none := by
  simp [inputAtPos]

private theorem inputSymbol_eq {k : ℕ} {S : Type} (c : Cfg k Bool S x) :
    c.inputSymbol = inputAtPos x c.inputPos := by
  have hb := c.inputPos.isLt
  by_cases h0 : c.inputPos.val = 0
  · rw [inputSymbol_eq_none_of_boundary (Or.inl h0)]
    simp [inputAtPos, h0]
  by_cases h1 : c.inputPos.val = x.length + 1
  · rw [inputSymbol_eq_none_of_boundary (Or.inr h1)]
    simp [inputAtPos, h1]
  · rw [inputSymbolInner (c.inputPos.val - 1) (by omega) (by omega)]
    simp only [inputAtPos, h0, ↓reduceIte]
    rw [List.getElem?_eq_getElem (by omega)]

/-- **Writing on a tape.** -/
def writeCell (o : Option (Option Bool)) (f : ℤ → Option Bool) (z : ℤ) : ℤ → Option Bool :=
  match o with
  | none => f
  | some v => update f z v

omit [DecidableEq R] [DecidableEq C] in
/-- Applying an action to a configuration whose tapes hold bit lists gives the configuration whose
tapes hold the bit lists that the written cells and moved heads describe. -/
theorem apply_cfgOf (t : NLAct R C K) (q : NLState R C K) (ip : Fin (x.length + 2))
    {L L' : NLTape R C → List Bool} {H H' : NLTape R C → ℤ} (out : List Bool)
    (hL : ∀ T, writeCell (t.work T).1 (tapeOf (L T)) (H T) = tapeOf (L' T))
    (hH : ∀ T, H T + ((t.work T).2 : ℤ) = H' T) :
    t.toAction.apply (cfgOf x (some q) ip L H out) =
      cfgOf x t.nxt (moveInputPos ip t.inp) L' H' (out ++ t.out.toList) := by
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i
    have h := hL (nlTapeIdx.symm i)
    simp only [Action.apply_workTapes, NLAct.toAction, cfgOf]
    cases ho : (t.work (nlTapeIdx.symm i)).1 <;> simp_all [writeCell]
  · funext i
    simpa [Action.apply_workTapePos, NLAct.toAction, cfgOf] using hH (nlTapeIdx.symm i)

variable {P : Type} [DecidableEq P] [Fintype P] {pr : Prog R NLOracle P}

/-- The interpreter steps from a running configuration whose tapes hold bit lists exactly by one of
the transitions `nlTrans` lists for its state and the symbols it reads. -/
theorem step_cfgOf (q : NLState R (SubCmd pr) K) (ip : Fin (x.length + 2)) (L : NLTape R
    (SubCmd pr) → List Bool)
    (H : NLTape R (SubCmd pr) → ℤ) (out : List Bool) (c' : Cfg (nlTapes R (SubCmd pr)) Bool
        (NLState R (SubCmd pr) K) x) :
    (nlMachine pr K).Step (cfgOf x (some q) ip L H out) c' ↔
      ∃ t ∈ nlTrans pr K q (inputAtPos x ip) (fun T => tapeOf (L T) (H T)),
        c' = t.toAction.apply (cfgOf x (some q) ip L H out) := by
  have hw : (fun T => (cfgOf x (some q) ip L H out).workTapeSymbols (nlTapeIdx T)) =
      fun T => tapeOf (L T) (H T) := by
    funext T
    simp [Cfg.workTapeSymbols, cfgOf]
  have hi : (cfgOf x (some q) ip L H out).inputSymbol = inputAtPos x ip := inputSymbol_eq _
  simp only [MultiTapeNTM.Step, cfgOf, nlMachine]
  constructor
  · rintro ⟨act, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨t, ?_, rfl⟩
    rw [← hi, ← hw]
    exact ht
  · rintro ⟨t, ht, rfl⟩
    refine ⟨_, ⟨t, ?_, rfl⟩, rfl⟩
    rw [← hi, ← hw] at ht
    exact ht

/-! ### Windows and deterministic stretches -/

/-- **Heads in a window.** Every work-tape head of `c` lies in `[-s, s]`. -/
def InWin {k : ℕ} {S : Type} (s : ℕ) (c : Cfg k Bool S x) : Prop :=
  ∀ i, c.workTapePos i ∈ window s

omit [DecidableEq R] [DecidableEq C] in
/-- A configuration whose head positions lie in `[0, s]` lies in the window `[-s, s]`. -/
theorem inWin_cfgOf {s : ℕ} {q : Option (NLState R C K)} {ip : Fin (x.length + 2)}
    {L : NLTape R C → List Bool} {H : NLTape R C → ℤ} {out : List Bool}
    (h : ∀ T, 0 ≤ H T ∧ H T ≤ s) : InWin s (cfgOf x q ip L H out) := by
  intro i
  have := h (nlTapeIdx.symm i)
  simp only [cfgOf, mem_window]
  omega

/-- **Deterministic stretches of the interpreter** in the window `[-s, s]`. -/
abbrev DetRun (pr : Prog R NLOracle P) (K s : ℕ) (n : ℕ)
    (a b : Cfg (nlTapes R (SubCmd pr)) Bool (NLState R (SubCmd pr) K) x) : Prop :=
  DetPath (nlMachine pr K).Step (InWin s) Cfg.Halted n a b

/-- **One deterministic step.** A configuration in state `q` with exactly one transition `t`
takes one deterministic step to the configuration `t` produces. -/
theorem detStep {s : ℕ} {q : NLState R (SubCmd pr) K} {ip ip' : Fin (x.length + 2)}
    {L L' : NLTape R (SubCmd pr) → List Bool} {H H' : NLTape R
        (SubCmd pr) → ℤ} {out out' : List Bool}
    {q' : Option (NLState R (SubCmd pr) K)} {t : NLAct R (SubCmd pr) K} (hw : ∀ T,
        0 ≤ H T ∧ H T ≤ s)
    (ht : nlTrans pr K q (inputAtPos x ip) (fun T => tapeOf (L T) (H T)) = [t])
    (hL : ∀ T, writeCell (t.work T).1 (tapeOf (L T)) (H T) = tapeOf (L' T))
    (hH : ∀ T, H T + ((t.work T).2 : ℤ) = H' T) (hq : t.nxt = q')
    (hip : moveInputPos ip t.inp = ip') (ho : out ++ t.out.toList = out') :
    DetRun pr K s 1 (cfgOf x (some q) ip L H out) (cfgOf x q' ip' L' H' out') := by
  refine DetPath.single (by simp [cfgOf]) (inWin_cfgOf hw) fun c' => ?_
  rw [step_cfgOf, ht, ← hq, ← hip, ← ho, ← apply_cfgOf t q ip out hL hH]
  simp

/-- **No transition.** A configuration in state `q` with no transition has no successor. -/
theorem not_step_of_nlTrans_eq_nil {q : NLState R (SubCmd pr) K} {ip : Fin (x.length + 2)}
    {L : NLTape R (SubCmd pr) → List Bool} {H : NLTape R (SubCmd pr) → ℤ} {out : List Bool}
    (ht : nlTrans pr K q (inputAtPos x ip) (fun T => tapeOf (L T) (H T)) = [])
    (c' : Cfg (nlTapes R (SubCmd pr)) Bool (NLState R (SubCmd pr) K) x) :
    ¬ (nlMachine pr K).Step (cfgOf x (some q) ip L H out) c' := by
  rw [step_cfgOf, ht]
  simp

end Cfgs

end

end Cslib.Complexity.RegProgNL
