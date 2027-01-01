/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.RegProgNL.Machine

/-!
# The command steps of the log-space interpreter

After its start phase the interpreter `Cslib.Complexity.RegProgNL.nlMachine` holds a register state
`s` and a continuation stack `κ` on its tapes (`Cslib.Complexity.RegProgNL.stdTapes`,
`Cslib.Complexity.RegProgNL.stdHeads`). At a command boundary (`Cslib.Complexity.RegProgNL.bndCfg`)
it
is either about to start a command (`exec c`) or to resume the top continuation (`ret`). This file
shows what the interpreter does from a command boundary for every command except `read` calls:
each command is a deterministic stretch to the next boundary, a `guess` call branches on the
guessed bit, and a push beyond the bound `B` has no transition.

## Main definitions

- `Cslib.Complexity.RegProgNL.stdTapes`, `Cslib.Complexity.RegProgNL.stdHeads`: tape contents and
head
  positions holding a register state and a continuation stack.
- `Cslib.Complexity.RegProgNL.bndCfg`: command boundaries.
-/

@[expose] public section

namespace Cslib.Complexity.RegProgNL

open _root_.Turing Function Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE

noncomputable section

variable {R C : Type} [DecidableEq C]

/-- **Tape contents of the interpreter.** Register `r` holds `s r` reversed (top bit last), the
column `kap c` holds the continuation stack `κ` marked one-hot for `c`, the rulers hold `B` marks,
`cnt` holds `cl` and `dig` holds `Dl`. -/
def stdTapes (B : ℕ) (Dl : List Bool) (s : Regs R) (κ : List C)
    (cl : List Bool) : NLTape R C → List Bool
  | .reg r => (s r).reverse
  | .regM _ => List.replicate B true
  | .kap c => (κ.map fun e => decide (e = c)).reverse
  | .kapM => List.replicate B true
  | .cnt => cl
  | .dig => Dl

/-- **Head positions of the interpreter.** The head of register `r` on `hr r` and that of its
ruler one cell to the right, the heads of the continuation columns on `kh` and that of their
ruler one cell to the right, the `cnt` head on `ch` and the `dig` head just after `Dl`. -/
def stdHeads (Dl : List Bool) (hr : R → ℕ) (kh ch : ℕ) : NLTape R C → ℤ
  | .reg r => (hr r : ℤ)
  | .regM r => ((hr r + 1 : ℕ) : ℤ)
  | .kap _ => (kh : ℤ)
  | .kapM => ((kh + 1 : ℕ) : ℤ)
  | .cnt => (ch : ℤ)
  | .dig => ((Dl.length + 1 : ℕ) : ℤ)

/-- **Register lengths.** -/
def regLens (s : Regs R) : R → ℕ := fun r => (s r).length

omit [DecidableEq C] in
/-- The head positions `stdHeads` lie in `[0, w]` when the register heads are at most `B + 1`, the
continuation heads at most `B`, the scratch head at most `w`, `B + 2 ≤ w` and `|Dl| + 1 ≤ w`. -/
theorem stdHeads_bound {B w : ℕ} {Dl : List Bool} {hr : R → ℕ} {kh ch : ℕ} (h₁ : ∀ r, hr r ≤ B + 1)
    (h₂ : kh ≤ B) (h₃ : ch ≤ w) (hw : B + 2 ≤ w) (hD : Dl.length + 1 ≤ w) :
    ∀ T, 0 ≤ stdHeads (C := C) Dl hr kh ch T ∧ stdHeads (C := C) Dl hr kh ch T ≤ w := by
  intro T
  cases T with
  | reg r => have := h₁ r; simp only [stdHeads]; omega
  | regM r => have := h₁ r; simp only [stdHeads]; omega
  | kap c => simp only [stdHeads]; omega
  | kapM => simp only [stdHeads]; omega
  | cnt => simp only [stdHeads]; omega
  | dig => simp only [stdHeads]; omega

private theorem reg_top (l : List Bool) : tapeOf l.reverse (l.length : ℤ) = l.head? := by
  have := tapeOf_length l.reverse
  rw [List.length_reverse, List.getLast?_reverse] at this
  exact this

private theorem reg_push (l : List Bool) (b : Bool) :
    update (tapeOf l.reverse) ((l.length : ℤ) + 1) (some b) = tapeOf (b :: l).reverse := by
  have := update_tapeOf_append l.reverse b
  rw [List.length_reverse] at this
  rw [this, List.reverse_cons]

private theorem reg_pop (l : List Bool) :
    update (tapeOf l.reverse) (l.length : ℤ) none = tapeOf l.tail.reverse := by
  have := update_tapeOf_dropLast l.reverse
  rw [List.length_reverse] at this
  rw [this]
  cases l with
  | nil => rfl
  | cons b l => simp

private theorem ruler_some {B n : ℕ} (h : n < B) :
    tapeOf (List.replicate B true) ((n : ℤ) + 1) = some true := by
  simp only [tapeOf_replicate, ite_eq_left_iff, reduceCtorEq, imp_false, not_not]
  omega

private theorem ruler_none {B n : ℕ} (h : B ≤ n) :
    tapeOf (List.replicate B true) ((n : ℤ) + 1) = none := by
  simp only [tapeOf_replicate, ite_eq_right_iff, reduceCtorEq, imp_false, not_and, not_le]
  omega

variable [Fintype R] [DecidableEq R] [Fintype C] {P : Type} [DecidableEq P] [Fintype P]
  {pr : Prog R NLOracle P} {K : ℕ} {x : List Bool}

omit [Fintype R] [DecidableEq R] in
private theorem decodeTop_eq {rd : NLTape R C → Option Bool} {c : C}
    (h : ∀ e, rd (.kap e) = some (decide (c = e))) : decodeTop rd = some c := by
  have hex : ∃ e, rd (.kap e) = some true := ⟨c, by simp [h]⟩
  unfold decodeTop
  split
  next h' =>
    have hc := h'.choose_spec
    rw [h] at hc
    have h2 : c = h'.choose := by simpa using hc
    rw [← h2]
  next h' => exact absurd hex h'

omit [DecidableEq C] [Fintype R] [DecidableEq R] in
private theorem decodeTop_none {rd : NLTape R C → Option Bool} (h : ∀ e, rd (.kap e) = none) :
    decodeTop rd = none := by
  unfold decodeTop
  split
  next h' =>
    obtain ⟨e, he⟩ := h'
    simp [h] at he
  next => rfl

/-- **Configurations of the interpreter.** State `q`, input head `ip`, registers `s` with heads
`hr`, continuation stack `κ` with heads `kh`, `cl` on `cnt` with head `ch`, and output `out`. -/
abbrev nlCfg (x : List Bool) (B : ℕ) (Dl : List Bool) (q : Option (NLState R (SubCmd pr) K))
    (ip : Fin (x.length + 2)) (s : Regs R) (κ : List (SubCmd pr)) (hr : R → ℕ) (kh : ℕ)
    (cl : List Bool) (ch : ℕ) (out : List Bool) : Cfg (nlTapes R (SubCmd pr)) Bool (NLState R
        (SubCmd pr) K) x :=
  cfgOf x q ip (stdTapes B Dl s κ cl) (stdHeads (C := SubCmd pr) Dl hr kh ch) out

/-- **Command boundaries.** The interpreter in state `q` with registers `s` and continuation
stack `κ`, every register head on its top bit, the scratch counter empty. -/
abbrev bndCfg (x : List Bool) (B : ℕ) (Dl : List Bool) (q : NLState R (SubCmd pr) K) (s : Regs R)
    (κ : List (SubCmd pr)) (ip : Fin (x.length + 2)) : Cfg (nlTapes R (SubCmd pr)) Bool (NLState R
        (SubCmd pr) K) x :=
  nlCfg x B Dl (some q) ip s κ (regLens s) κ.length [] 0 []

variable {B w : ℕ} {Dl : List Bool} {s : Regs R} {κ : List (SubCmd pr)} {ip : Fin (x.length + 2)}

omit [Fintype R] in
private theorem hstd_len_update (hr : R → ℕ) (r : R) (v : List Bool) (h : hr = regLens s) :
    update hr r v.length = regLens (update s r v) := by
  subst h
  funext r'
  by_cases hr' : r' = r
  · subst hr'; simp [regLens]
  · simp [regLens, update_of_ne hr']

omit [Fintype R] in
/-- The ruler of register `r` reads a mark when its head is before cell `B + 1`. -/
theorem regM_read {hr : R → ℕ} {kh ch : ℕ} {cl : List Bool} (r : R) (h : hr r < B) :
    tapeOf (stdTapes B Dl s κ cl (.regM r)) (stdHeads (C := SubCmd pr) Dl hr kh ch
        (.regM r)) = some true := by
  simp only [stdTapes, stdHeads]; push_cast; exact ruler_some h

omit [Fintype R] in
/-- The ruler of register `r` reads the blank when its head is at or after cell `B + 1`. -/
theorem regM_read_none {hr : R → ℕ} {kh ch : ℕ} {cl : List Bool} (r : R) (h : B ≤ hr r) :
    tapeOf (stdTapes B Dl s κ cl (.regM r)) (stdHeads (C := SubCmd pr) Dl hr kh ch
        (.regM r)) = none := by
  simp only [stdTapes, stdHeads]; push_cast; exact ruler_none h

omit [Fintype R] in
private theorem kapM_read {hr : R → ℕ} {kh ch : ℕ} {cl : List Bool} (h : kh < B) :
    tapeOf (stdTapes B Dl s κ cl .kapM) (stdHeads
        (C := SubCmd pr) Dl hr kh ch .kapM) = some true := by
  simp only [stdTapes, stdHeads]; push_cast; exact ruler_some h

omit [Fintype R] in
/-- The ruler of the continuation stack reads the blank when its head is at or after cell `B + 1`.
-/
theorem kapM_read_none {hr : R → ℕ} {kh ch : ℕ} {cl : List Bool} (h : B ≤ kh) :
    tapeOf (stdTapes B Dl s κ cl .kapM) (stdHeads (C := SubCmd pr) Dl hr kh ch .kapM) = none := by
  simp only [stdTapes, stdHeads]; push_cast; exact ruler_none h

omit [Fintype R] in
/-- With every register head on the top bit, the tape of register `r` reads the top bit of `s r`
(the blank when `s r` is empty). -/
theorem reg_read {kh ch : ℕ} {cl : List Bool} (r : R) :
    tapeOf (stdTapes B Dl s κ cl (.reg r)) (stdHeads (C := SubCmd pr) Dl (regLens s) kh ch
        (.reg r)) =
      (s r).head? := by
  simp only [stdTapes, stdHeads, regLens]; exact reg_top _

/-! ### Pushes -/

/-- The second step of a push writes the bit. -/
theorem step_pushB_none (hw : B + 2 ≤ w) (hD : Dl.length + 1 ≤ w) (hF : ∀ r', (s r').length ≤ B)
    (hk : κ.length ≤ B) (r : R) (b : Bool) (hr : (s r).length < B) :
    DetRun pr K w 1 (nlCfg x B Dl (some (.pushB r b none)) ip s κ (update (regLens s) r
        ((s r).length + 1))
        κ.length [] 0 [])
      (bndCfg x B Dl .ret (update s r (b :: s r)) κ ip) := by
  refine detStep (t := ⟨0, opOn (.reg r) (some (some b), 0), none, some .ret⟩)
    (stdHeads_bound (fun r' => ?_) hk (by omega) hw hD) rfl (fun T => ?_) (fun T => ?_) rfl
    (by simp) (by simp)
  · by_cases h : r' = r
    · subst h; simp; omega
    · simp [update_of_ne h, regLens]; have := hF r'; omega
  · cases T with
    | reg r' =>
      by_cases h : r' = r
      · subst h; simp [opOn, writeCell, stdTapes, stdHeads, reg_push]
      · simp [opOn, writeCell, stdTapes, h]
    | _ => simp [opOn, writeCell, stdTapes]
  · cases T with
    | reg r' =>
      by_cases h : r' = r
      · subst h; simp [opOn, stdHeads, regLens]
      · simp [opOn, stdHeads, regLens, h]
    | regM r' =>
      by_cases h : r' = r
      · subst h; simp [opOn, stdHeads, regLens]
      · simp [opOn, stdHeads, regLens, update_of_ne h]
    | _ => simp [opOn, stdHeads]

/-- The first step of a push moves the register heads. -/
private theorem step_push_move (hw : B + 2 ≤ w) (hD : Dl.length + 1 ≤ w) (hF : ∀ r',
    (s r').length ≤ B)
    (hk : κ.length ≤ B) {q : NLState R (SubCmd pr) K} {q' : NLState R (SubCmd pr) K} (r : R)
    (hr : (s r).length < B)
    (ht : nlTrans pr K q (inputAtPos x ip)
      (fun T => tapeOf (stdTapes B Dl s κ [] T) (stdHeads (C := SubCmd pr) Dl
          (regLens s) κ.length 0 T)) =
        [⟨0, moveReg r 1, none, some q'⟩]) :
    DetRun pr K w 1 (bndCfg x B Dl q s κ ip)
      (nlCfg x B Dl (some q') ip s κ (update (regLens s) r
          ((s r).length + 1)) κ.length [] 0 []) := by
  refine detStep (stdHeads_bound (fun r' => by have := hF r'; simp [regLens]; omega) hk
      (by omega) hw hD)
    ht (fun T => rfl) (fun T => ?_) rfl (by simp) (by simp)
  cases T with
  | reg r' =>
    by_cases h : r' = r
    · subst h; simp [moveReg, stdHeads, regLens]
    · simp [moveReg, stdHeads, regLens, h]
  | regM r' =>
    by_cases h : r' = r
    · subst h; simp [moveReg, stdHeads, regLens]
    · simp [moveReg, stdHeads, regLens, h]
  | _ => simp [moveReg, stdHeads]

/-- The middle step of a two-bit push writes the first bit and moves on. -/
theorem step_pushB_some (hw : B + 2 ≤ w) (hD : Dl.length + 1 ≤ w)
    (hF : ∀ r', (s r').length ≤ B) (hk : κ.length ≤ B) (r : R) (b b' : Bool)
    (hr : (s r).length + 1 < B) :
    DetRun pr K w 1 (nlCfg x B Dl (some (.pushB r b (some b'))) ip s κ
        (update (regLens s) r ((s r).length + 1)) κ.length [] 0 [])
      (nlCfg x B Dl (some (.pushB r b' none)) ip (update s r (b :: s r)) κ
        (update (regLens (update s r (b :: s r))) r ((s r).length + 1 + 1)) κ.length [] 0 []) := by
  refine detStep (t := ⟨0, fun T => (if T = .reg r then some (some b) else none,
      if T = .reg r ∨ T = .regM r then 1 else 0), none, some (.pushB r b' none)⟩)
    (stdHeads_bound (fun r' => ?_) hk (by omega) hw hD) ?_ (fun T => ?_) (fun T => ?_) rfl
    (by simp) (by simp)
  · by_cases h : r' = r
    · subst h; simp; omega
    · simp [update_of_ne h, regLens]; have := hF r'; omega
  · have hm : tapeOf (List.replicate B true) (((s r).length + 1 : ℕ) + 1 : ℤ) = some true :=
      ruler_some hr
    simp only [nlTrans, stdTapes, stdHeads, update_self] at hm ⊢
    push_cast at hm ⊢
    simp [hm]
  · cases T with
    | reg r' =>
      by_cases h : r' = r
      · subst h; simp [writeCell, stdTapes, stdHeads, reg_push]
      · simp [writeCell, stdTapes, h]
    | _ => simp [writeCell, stdTapes]
  · cases T with
    | reg r' =>
      by_cases h : r' = r
      · subst h; simp [stdHeads]
      · simp [stdHeads, regLens, h]
    | regM r' =>
      by_cases h : r' = r
      · subst h; simp [stdHeads]
      · simp [stdHeads, regLens, h]
    | _ => simp [stdHeads]

/-- The middle step of a two-bit push onto a register with one free cell has no transition. -/
theorem no_pushB_some (r : R) (b b' : Bool) (hr : B ≤ (s r).length + 1)
    (c' : Cfg (nlTapes R (SubCmd pr)) Bool (NLState R (SubCmd pr) K) x) :
    ¬ (nlMachine pr K).Step (nlCfg x B Dl (some (.pushB r b (some b'))) ip s κ
        (update (regLens s) r ((s r).length + 1)) κ.length [] 0 []) c' := by
  refine not_step_of_nlTrans_eq_nil ?_ c'
  have hm : tapeOf (List.replicate B true) (((s r).length + 1 : ℕ) + 1 : ℤ) = none :=
    ruler_none hr
  simp only [nlTrans, stdTapes, stdHeads, update_self] at hm ⊢
  push_cast at hm ⊢
  simp [hm]

/-! ### The continuation stack -/

/-- Writing a continuation. -/
private theorem step_kpush (hw : B + 2 ≤ w) (hD : Dl.length + 1 ≤ w) (hF : ∀ r', (s r').length ≤ B)
    (hk : κ.length < B) (c d : SubCmd pr) :
    DetRun pr K w 1 (nlCfg x B Dl (some (.kpush c d)) ip s κ (regLens s) (κ.length + 1) [] 0 [])
      (bndCfg x B Dl (.exec d) s (c :: κ) ip) := by
  refine detStep (t := ⟨0, fun T => match T with
      | .kap e => (some (some (decide (c = e))), 0)
      | _ => (none, 0), none, some (.exec d)⟩)
    (stdHeads_bound (fun r' => by have := hF r'; simp [regLens]; omega) (by omega) (by omega) hw hD)
    rfl (fun T => ?_) (fun T => ?_) rfl (by simp) (by simp)
  · cases T with
    | kap e =>
      have := reg_push (κ.map fun e' => decide (e' = e)) (decide (c = e))
      simp only [List.length_map] at this
      simp only [writeCell, stdTapes, stdHeads]
      push_cast
      rw [this, List.map_cons]
    | _ => rfl
  · cases T <;> simp [stdHeads]

/-- Moving the continuation heads for a push. -/
private theorem step_kmove (hw : B + 2 ≤ w) (hD : Dl.length + 1 ≤ w) (hF : ∀ r', (s r').length ≤ B)
    (hk : κ.length < B) {q q' : NLState R (SubCmd pr) K}
    (ht : nlTrans pr K q (inputAtPos x ip)
      (fun T => tapeOf (stdTapes B Dl s κ [] T) (stdHeads (C := SubCmd pr) Dl
          (regLens s) κ.length 0 T)) =
        [⟨0, moveGroup NLTape.isKap 1, none, some q'⟩]) :
    DetRun pr K w 1 (bndCfg x B Dl q s κ ip) (nlCfg x B Dl (some q') ip s κ (regLens s)
        (κ.length + 1) [] 0 []) := by
  refine detStep (stdHeads_bound (fun r' => by have := hF r'; simp [regLens]; omega) (by omega)
      (by omega)
    hw hD) ht (fun T => rfl) (fun T => ?_) rfl (by simp) (by simp)
  cases T <;> simp [moveGroup, NLTape.isKap, stdHeads]

/-- Resuming the top continuation pops it. -/
theorem step_ret_cons (hw : B + 2 ≤ w) (hD : Dl.length + 1 ≤ w) (hF : ∀ r', (s r').length ≤ B)
    (c : SubCmd pr) (hk : (c :: κ).length ≤ B) :
    DetRun pr K w 1 (bndCfg x B Dl .ret s (c :: κ) ip) (bndCfg x B Dl (.exec c) s κ ip) := by
  have htop : ∀ e, tapeOf (stdTapes B Dl s (c :: κ) [] (.kap e)) (stdHeads (C := SubCmd pr) Dl
      (regLens s)
      (c :: κ).length 0
      (.kap e)) = some (decide (c = e)) := by
    intro e
    have := reg_top ((c :: κ).map fun e' => decide (e' = e))
    simp only [List.length_map] at this
    simp only [stdTapes, stdHeads, this]
    simp
  have hd : decodeTop (fun T => tapeOf (stdTapes B Dl s (c :: κ) [] T)
      (stdHeads (C := SubCmd pr) Dl (regLens s) (c :: κ).length 0 T)) = some c := decodeTop_eq htop
  refine detStep (t := ⟨0, fun T => match T with
      | .kap _ => (some none, -1)
      | .kapM => (none, -1)
      | _ => (none, 0), none, some (.exec c)⟩)
    (stdHeads_bound (fun r' => by have := hF r'; simp [regLens]; omega) hk (by omega) hw hD)
    (by simp only [nlTrans, hd]; rfl) (fun T => ?_) (fun T => ?_) rfl (by simp) (by simp)
  · cases T with
    | kap e =>
      have := reg_pop ((c :: κ).map fun e' => decide (e' = e))
      simp only [List.length_map] at this
      simp only [writeCell, stdTapes, stdHeads, this]
      simp
    | _ => rfl
  · cases T <;> simp [stdHeads]

/-- **The final configuration.** Halted, with output `[b]` where `b` says whether the result
register has top bit `true`. -/
abbrev haltCfg (x : List Bool) (B : ℕ) (Dl : List Bool) (res : R) (s : Regs R)
    (ip : Fin (x.length + 2)) : Cfg (nlTapes R (SubCmd pr)) Bool (NLState R (SubCmd pr) K) x :=
  nlCfg x B Dl none ip s [] (regLens s) 0 [] 0 [(s res).head? == some true]

/-- With an empty continuation stack the interpreter halts and outputs the result bit. -/
theorem step_ret_nil (hw : B + 2 ≤ w) (hD : Dl.length + 1 ≤ w) (hF : ∀ r', (s r').length ≤ B) :
    DetRun pr K w 1 (bndCfg x B Dl .ret s ([] : List (SubCmd pr)) ip)
        (haltCfg x B Dl pr.res s ip) := by
  have hnone : ∀ e, tapeOf (stdTapes B Dl s ([] : List (SubCmd pr)) [] (.kap e))
      (stdHeads (C := SubCmd pr) Dl (regLens s) ([] : List (SubCmd pr)).length 0
          (.kap e)) = none := by
    intro e
    simp [stdTapes, stdHeads, tapeOf_nil]
  have hres : tapeOf (stdTapes B Dl s ([] : List (SubCmd pr)) [] (.reg pr.res))
      (stdHeads (C := SubCmd pr) Dl (regLens s) ([] : List (SubCmd pr)).length 0 (.reg pr.res)) =
          (s pr.res).head? := by
    simp only [stdTapes, stdHeads, regLens]; exact reg_top _
  have hd : decodeTop (fun T => tapeOf (stdTapes B Dl s ([] : List (SubCmd pr)) [] T)
      (stdHeads (C := SubCmd pr) Dl (regLens s) ([] : List (SubCmd pr)).length 0 T)) = none :=
    decodeTop_none hnone
  refine detStep (t := ⟨0, noTapeOps, some ((s pr.res).head? == some true), none⟩)
    (stdHeads_bound (fun r' => by have := hF r'; simp [regLens]; omega) (by simp)
    (by omega) hw hD) (by simp only [nlTrans, hd, hres]) (fun T => rfl)
    (fun T => by simp [noTapeOps]) rfl (by simp) (by simp)

/-! ### Commands -/

variable (hw : B + 2 ≤ w) (hD : Dl.length + 1 ≤ w) (hF : ∀ r', (s r').length ≤ B)
  (hk : κ.length ≤ B) (c : SubCmd pr)

include hw hD hF hk

/-- From the start of `skip` the interpreter runs deterministically to the next command boundary in
one step. -/
theorem step_skip (hc : c.val = .skip) :
    DetRun pr K w 1 (bndCfg x B Dl (.exec c) s κ ip) (bndCfg x B Dl .ret s κ ip) :=
  detStep (t := ⟨0, noTapeOps, none, some .ret⟩) (stdHeads_bound
      (fun r' => by have := hF r'; simp [regLens]; omega) hk (by omega) hw hD)
    (by simp only [nlTrans, nlExecTrans, hc]) (fun T => rfl) (fun T => by simp [noTapeOps]) rfl
    (by simp) (by simp)

/-- From the start of `push r b`, when register `r` has fewer than `B` bits, the interpreter runs
deterministically in two steps to the command boundary with `b` pushed onto `r`. -/
theorem step_push {r : R} {b : Bool} (hc : c.val = .push r b) (hr : (s r).length < B) :
    DetRun pr K w 2 (bndCfg x B Dl (.exec c) s κ ip) (bndCfg x B Dl .ret (update s r
        (b :: s r)) κ ip) :=
  (step_push_move hw hD hF hk r hr (by simp [nlTrans, nlExecTrans, hc, regM_read
      (hr := regLens s) r hr])).trans
    (step_pushB_none hw hD hF hk r b hr)

omit hw hD hF hk in
/-- At the start of `push r b`, when register `r` already has `B` bits, the interpreter has no step.
-/
theorem no_step_push {r : R} {b : Bool} (hc : c.val = .push r b) (hr : B ≤ (s r).length)
    (c' : Cfg (nlTapes R (SubCmd pr)) Bool (NLState R (SubCmd pr) K) x) :
    ¬ (nlMachine pr K).Step (bndCfg x B Dl (.exec c) s κ ip) c' :=
  not_step_of_nlTrans_eq_nil (by simp [nlTrans, nlExecTrans, hc, regM_read_none
      (hr := regLens s) r hr]) c'

/-- From the start of `pop r` the interpreter runs deterministically in one step to the command
boundary with the top bit of `r` removed. -/
theorem step_pop {r : R} (hc : c.val = .pop r) :
    DetRun pr K w 1 (bndCfg x B Dl (.exec c) s κ ip) (bndCfg x B Dl .ret (update s r
        (s r).tail) κ ip) := by
  have hb := stdHeads_bound (C := SubCmd pr) (Dl := Dl) (hr := regLens s) (kh := κ.length) (ch := 0)
    (fun r' => by have := hF r'; simp [regLens]; omega) hk (by omega) hw hD
  have htop := reg_read (B := B) (Dl := Dl) (s := s) (κ := κ) (kh := κ.length) (ch := 0)
    (cl := []) r
  cases hsr : s r with
  | nil =>
    have he : update s r ([] : List Bool).tail = s := by rw [List.tail_nil, ← hsr, update_eq_self]
    rw [hsr, List.head?_nil] at htop
    rw [he]
    exact detStep (t := ⟨0, noTapeOps, none, some .ret⟩) hb (by simp only [nlTrans, nlExecTrans,
        hc, htop])
      (fun T => rfl) (fun T => by simp [noTapeOps]) rfl (by simp) (by simp)
  | cons b l =>
    rw [hsr, List.head?_cons] at htop
    refine detStep (t := ⟨0, fun T => (if T = .reg r then some none else none,
        if T = .reg r ∨ T = .regM r then -1 else 0), none, some .ret⟩) hb
      (by simp only [nlTrans, nlExecTrans, hc, htop]) (fun T => ?_) (fun T => ?_) rfl (by simp)
      (by simp)
    · cases T with
      | reg r' =>
        by_cases h : r' = r
        · subst h
          have := reg_pop (s r')
          rw [hsr] at this
          simpa [writeCell, stdTapes, stdHeads, regLens, hsr] using this
        · simp [writeCell, stdTapes, h]
      | _ => simp [writeCell, stdTapes]
    · cases T with
      | reg r' =>
        by_cases h : r' = r
        · subst h; simp [stdHeads, regLens, hsr]
        · simp [stdHeads, regLens, h]
      | regM r' =>
        by_cases h : r' = r
        · subst h; simp [stdHeads, regLens, hsr]
        · simp [stdHeads, regLens, h]
      | _ => simp [stdHeads]

omit hk in
/-- From the start of `seq c₁ c₂`, when fewer than `B` continuations are pending, the interpreter
runs deterministically in two steps to the start of `c₁` with `c₂` pushed onto the continuation
stack. -/
theorem step_seq {c₁ c₂ : Cmd R NLOracle P} (hc : c.val = .seq c₁ c₂) (hκ : κ.length < B) :
    DetRun pr K w 2 (bndCfg x B Dl (.exec c) s κ ip)
      (bndCfg x B Dl (.exec (toSubCmd pr c₁)) s (toSubCmd pr c₂ :: κ) ip) :=
  (step_kmove hw hD hF hκ (by simp [nlTrans, nlExecTrans, hc, kapM_read hκ])).trans
    (step_kpush hw hD hF hκ _ _)

omit hw hD hF hk in
/-- At the start of `seq c₁ c₂`, when `B` continuations are already pending, the interpreter has no
step. -/
theorem no_step_seq {c₁ c₂ : Cmd R NLOracle P} (hc : c.val = .seq c₁ c₂) (hκ : B ≤ κ.length)
    (c' : Cfg (nlTapes R (SubCmd pr)) Bool (NLState R (SubCmd pr) K) x) :
    ¬ (nlMachine pr K).Step (bndCfg x B Dl (.exec c) s κ ip) c' :=
  not_step_of_nlTrans_eq_nil (by simp [nlTrans, nlExecTrans, hc, kapM_read_none hκ]) c'

/-- From the start of `ifh r cn cf ct` the interpreter runs deterministically in one step to the
start of the branch that the top bit of register `r` selects. -/
theorem step_ifh {r : R} {cn cf ct : Cmd R NLOracle P} (hc : c.val = .ifh r cn cf ct) :
    DetRun pr K w 1 (bndCfg x B Dl (.exec c) s κ ip)
      (bndCfg x B Dl (.exec (toSubCmd pr (pick cn cf ct (s r).head?))) s κ ip) := by
  have htop : tapeOf (stdTapes B Dl s κ [] (.reg r)) (stdHeads (C := SubCmd pr) Dl
      (regLens s) κ.length 0
      (.reg r)) =
      (s r).head? := by simp only [stdTapes, stdHeads, regLens]; exact reg_top _
  exact detStep (t := ⟨0, noTapeOps, none, some (.exec (toSubCmd pr (pick cn cf ct (s r).head?)))⟩)
    (stdHeads_bound (fun r' => by have := hF r'; simp [regLens]; omega) hk (by omega) hw hD)
    (by simp only [nlTrans, nlExecTrans, hc, htop]) (fun T => rfl)
        (fun T => by simp [noTapeOps]) rfl
    (by simp) (by simp)

omit hk in
/-- From the start of a `whl` loop whose condition holds, when fewer than `B` continuations are
pending, the interpreter runs deterministically in two steps to the start of the loop body with the
loop pushed onto the continuation stack. -/
theorem step_whl_true {r : R} {onF onT : Bool} {b : Cmd R NLOracle P}
    (hc : c.val = .whl r onF onT b) (hcond : loopOn onF onT (s r).head? = true)
    (hκ : κ.length < B) :
    DetRun pr K w 2 (bndCfg x B Dl (.exec c) s κ ip) (bndCfg x B Dl (.exec (toSubCmd pr b)) s
        (c :: κ) ip) :=
  (step_kmove hw hD hF hκ (by simp [nlTrans, nlExecTrans, hc, reg_read, hcond, kapM_read hκ])).trans
    (step_kpush hw hD hF hκ _ _)

/-- From the start of a `whl` loop whose condition fails, the interpreter runs deterministically in
one step to the next command boundary. -/
theorem step_whl_false {r : R} {onF onT : Bool} {b : Cmd R NLOracle P}
    (hc : c.val = .whl r onF onT b) (hcond : loopOn onF onT (s r).head? = false) :
    DetRun pr K w 1 (bndCfg x B Dl (.exec c) s κ ip) (bndCfg x B Dl .ret s κ ip) := by
  have htop : tapeOf (stdTapes B Dl s κ [] (.reg r)) (stdHeads (C := SubCmd pr) Dl
      (regLens s) κ.length 0
      (.reg r)) =
      (s r).head? := by simp only [stdTapes, stdHeads, regLens]; exact reg_top _
  exact detStep (t := ⟨0, noTapeOps, none, some .ret⟩)
    (stdHeads_bound (fun r' => by have := hF r'; simp [regLens]; omega) hk (by omega) hw hD)
    (by simp only [nlTrans, nlExecTrans, hc, htop, hcond]; rfl) (fun T => rfl)
    (fun T => by simp [noTapeOps]) rfl (by simp) (by simp)

omit hw hD hF hk in
/-- At the start of `call guess i o`, when register `o` has fewer than `B` bits, the steps of the
interpreter are exactly the steps to writing either bit onto `o`. -/
theorem step_guess {i o : R} (hc : c.val = .call .guess i o) (ho : (s o).length < B)
    (c' : Cfg (nlTapes R (SubCmd pr)) Bool (NLState R (SubCmd pr) K) x) :
    (nlMachine pr K).Step (bndCfg x B Dl (.exec c) s κ ip) c' ↔ ∃ b : Bool,
      c' = nlCfg x B Dl (some (.pushB o b none)) ip s κ (update (regLens s) o ((s o).length + 1))
        κ.length [] 0 [] := by
  have key : ∀ b : Bool, (⟨0, moveReg o 1, none, some (.pushB o b none)⟩ :
      NLAct R (SubCmd pr) K).toAction.apply (bndCfg x B Dl (.exec c) s κ ip) =
      nlCfg x B Dl (some (.pushB o b none)) ip s κ (update (regLens s) o ((s o).length + 1))
        κ.length [] 0 [] := by
    intro b
    rw [apply_cfgOf _ _ _ _ (L' := stdTapes B Dl s κ [])
      (H' := stdHeads (C := SubCmd pr) Dl (update (regLens s) o ((s o).length + 1)) κ.length 0)
      (fun T => rfl) (fun T => ?_)]
    · simp
    · cases T with
      | reg r' =>
        by_cases h : r' = o
        · subst h; simp [moveReg, stdHeads, regLens]
        · simp [moveReg, stdHeads, regLens, h]
      | regM r' =>
        by_cases h : r' = o
        · subst h; simp [moveReg, stdHeads, regLens]
        · simp [moveReg, stdHeads, regLens, h]
      | _ => simp [moveReg, stdHeads]
  rw [step_cfgOf]
  have ht : nlTrans pr K (.exec c) (inputAtPos x ip)
      (fun T => tapeOf (stdTapes B Dl s κ [] T) (stdHeads (C := SubCmd pr) Dl
          (regLens s) κ.length 0 T)) =
      [⟨0, moveReg o 1, none, some (.pushB o false none)⟩,
        ⟨0, moveReg o 1, none, some (.pushB o true none)⟩] := by
    simp [nlTrans, nlExecTrans, hc, regM_read (hr := regLens s) o ho]
  rw [ht]
  constructor
  · rintro ⟨t, htm, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at htm
    rcases htm with rfl | rfl
    · exact ⟨false, key false⟩
    · exact ⟨true, key true⟩
  · rintro ⟨b, rfl⟩
    cases b
    · exact ⟨_, by simp, (key false).symm⟩
    · exact ⟨_, by simp, (key true).symm⟩

omit hw hD hF hk in
/-- At the start of `call guess i o`, when register `o` already has `B` bits, the interpreter has no
step. -/
theorem no_step_guess {i o : R} (hc : c.val = .call .guess i o) (ho : B ≤ (s o).length)
    (c' : Cfg (nlTapes R (SubCmd pr)) Bool (NLState R (SubCmd pr) K) x) :
    ¬ (nlMachine pr K).Step (bndCfg x B Dl (.exec c) s κ ip) c' :=
  not_step_of_nlTrans_eq_nil (by simp [nlTrans, nlExecTrans, hc, regM_read_none
      (hr := regLens s) o ho]) c'

/-- From the start of `proc p` the interpreter runs deterministically in one step to the start of
the body of `p`. -/
theorem step_proc {p : P} (hc : c.val = .proc p) :
    DetRun pr K w 1 (bndCfg x B Dl (.exec c) s κ ip) (bndCfg x B Dl (.exec (toSubCmd pr
        (pr.body p))) s κ ip) :=
  detStep (t := ⟨0, noTapeOps, none, some (.exec (toSubCmd pr (pr.body p)))⟩) (stdHeads_bound
      (fun r' => by have := hF r'; simp [regLens]; omega) hk (by omega) hw hD)
    (by simp only [nlTrans, nlExecTrans, hc]) (fun T => rfl) (fun T => by simp [noTapeOps]) rfl
    (by simp) (by simp)

end

end Cslib.Complexity.RegProgNL
