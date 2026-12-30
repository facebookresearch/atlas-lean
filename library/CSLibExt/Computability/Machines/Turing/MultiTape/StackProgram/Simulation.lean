/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.StackProgram.Moves
public import Cslib.Computability.Machines.Turing.MultiTape.ConfigBound

/-!
# Running a machine inside a stack program

A stack program that runs a given deterministic multi-tape machine on a virtual input word and
pushes the output of the machine on a stack. Every work tape of the machine is held by the cells
to the left and to the right of its head, each cell by a pair of bits. The virtual input word is
given by a family of stores, one for each position of the input head of the machine, together with
a program that moves from one position to the next.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Turing.MultiTapeTM.StackProgram

open _root_.Turing

/-! ### Tapes cut at their head -/

/- A tape cut at its head: `R` lists the cells from the head to the right and `L` the cells left
of the head, from right to left; all other cells are blank. -/
private def Zip (T : ℤ → Option Bool) (p : ℤ) (L R : List (Option Bool)) : Prop :=
  (∀ i : ℕ, T (p + i) = (R[i]?).getD none) ∧ ∀ i : ℕ, T (p - 1 - i) = (L[i]?).getD none

/- The cells right of the head after a write. -/
private def zipWrite (s : Option (Option Bool)) (R : List (Option Bool)) : List (Option Bool) :=
  s.elim R fun a => a :: R.tail

/- The two halves of a tape after a move. -/
private def zipMove (d : SignType) (L R : List (Option Bool)) :
    List (Option Bool) × List (Option Bool) :=
  match d with
  | .zero => (L, R)
  | .pos => (R.head?.getD none :: L, R.tail)
  | .neg => (L.tail, L.head?.getD none :: R)

private lemma Zip.write {T : ℤ → Option Bool} {p : ℤ} {L R : List (Option Bool)} (h : Zip T p L R)
    (s : Option (Option Bool)) :
    Zip (match s with
      | none => T
      | some a => Function.update T p a) p L (zipWrite s R) := by
  cases s with
  | none => exact h
  | some a =>
    refine ⟨fun i => ?_, fun i => ?_⟩
    · cases i with
      | zero => simp [zipWrite]
      | succ i =>
        have := h.1 (i + 1)
        change Function.update T p a (p + ((i + 1 : ℕ) : ℤ)) = _
        rw [Function.update_of_ne (by push_cast; omega), this]
        cases R <;> simp [zipWrite]
    · change Function.update T p a (p - 1 - (i : ℤ)) = _
      rw [Function.update_of_ne (by omega), h.2 i]

private lemma Zip.move {T : ℤ → Option Bool} {p : ℤ} {L R : List (Option Bool)} (h : Zip T p L R)
    (d : SignType) : Zip T (p + (d : ℤ)) (zipMove d L R).1 (zipMove d L R).2 := by
  have h0 := h.1 0
  have h0' := h.2 0
  match d with
  | .zero =>
    have : p + ((SignType.zero : SignType) : ℤ) = p := by simp [SignType.cast]
    rw [this]
    exact h
  | .pos =>
    have : p + ((SignType.pos : SignType) : ℤ) = p + 1 := by simp [SignType.cast]
    rw [this]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := h.1 (i + 1)
      rw [show p + 1 + (i : ℤ) = p + ((i + 1 : ℕ) : ℤ) by push_cast; ring, this]
      cases R <;> simp [zipMove]
    · cases i with
      | zero =>
        rw [show p + 1 - 1 - ((0 : ℕ) : ℤ) = p + ((0 : ℕ) : ℤ) by simp, h0]
        cases R <;> simp [zipMove]
      | succ i =>
        rw [show p + 1 - 1 - ((i + 1 : ℕ) : ℤ) = p - 1 - (i : ℤ) by push_cast; ring, h.2 i]
        simp [zipMove]
  | .neg =>
    have : p + ((SignType.neg : SignType) : ℤ) = p - 1 := by simp [SignType.cast, sub_eq_add_neg]
    rw [this]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · cases i with
      | zero =>
        rw [show p - 1 + ((0 : ℕ) : ℤ) = p - 1 - ((0 : ℕ) : ℤ) by simp, h0']
        cases L <;> simp [zipMove]
      | succ i =>
        rw [show p - 1 + ((i + 1 : ℕ) : ℤ) = p + (i : ℤ) by push_cast; ring, h.1 i]
        simp [zipMove]
    · have := h.2 (i + 1)
      rw [show p - 1 - 1 - (i : ℤ) = p - 1 - ((i + 1 : ℕ) : ℤ) by push_cast; ring, this]
      cases L <;> simp [zipMove]

private lemma Zip.read {T : ℤ → Option Bool} {p : ℤ} {L R : List (Option Bool)} (h : Zip T p L R) :
    T p = R.head?.getD none := by
  have := h.1 0
  simp only [Nat.cast_zero, add_zero] at this
  rw [this, List.head?_eq_getElem?]

/- The lengths of the two halves of a tape whose head has stayed within `[-s, s]`. -/
private def ZipLen (s : ℕ) (p : ℤ) (L R : List (Option Bool)) : Prop :=
  (L.length : ℤ) ≤ p + s ∧ (R.length : ℤ) ≤ s + 1 - p

private lemma ZipLen.write {s : ℕ} {p : ℤ} {L R : List (Option Bool)} (h : ZipLen s p L R)
    (hp : p ≤ s) (a : Option (Option Bool)) : ZipLen s p L (zipWrite a R) := by
  cases a with
  | none => exact h
  | some a =>
    refine ⟨h.1, ?_⟩
    have := h.2
    cases R with
    | nil => simp [zipWrite]; omega
    | cons b R => simpa [zipWrite] using this

private lemma ZipLen.move {s : ℕ} {p : ℤ} {L R : List (Option Bool)} (h : ZipLen s p L R)
    (d : SignType) (hp : -(s : ℤ) ≤ p + (d : ℤ)) (hp' : p + (d : ℤ) ≤ s) :
    ZipLen s (p + (d : ℤ)) (zipMove d L R).1 (zipMove d L R).2 := by
  obtain ⟨h1, h2⟩ := h
  match d with
  | .zero =>
    have : p + ((SignType.zero : SignType) : ℤ) = p := by simp [SignType.cast]
    rw [this]
    exact ⟨h1, h2⟩
  | .pos =>
    have : p + ((SignType.pos : SignType) : ℤ) = p + 1 := by simp [SignType.cast]
    rw [this] at hp hp' ⊢
    refine ⟨by simp [zipMove]; omega, ?_⟩
    cases R with
    | nil => simp [zipMove]; omega
    | cons b R => simp [zipMove] at h2 ⊢; omega
  | .neg =>
    have : p + ((SignType.neg : SignType) : ℤ) = p - 1 := by simp [SignType.cast, sub_eq_add_neg]
    rw [this] at hp hp' ⊢
    refine ⟨?_, by simp [zipMove]; omega⟩
    cases L with
    | nil => simp [zipMove]; omega
    | cons b R => simp [zipMove] at h1 ⊢; omega

/-! ### Holding a machine in a store -/

/-- The part of a register that holds a simulated machine with `k` work tapes and the states `Q`:
its state, which is `none` when the machine has halted or does not run, the moves that the heads of
its work tapes still have to make, and the move that its input head still has to make. -/
abbrev SimReg (k : ℕ) (Q : Type) := Option Q × (Fin k → SignType) × SignType

/-- Access to the part of a register in `σ` that holds a simulated machine with `k` work tapes and
the states `Q`: a function that reads the part and one that replaces it, such that a replaced part
reads as the new one and a second replacement overrides the first one. -/
structure SimLens (σ : Type) (k : ℕ) (Q : Type) where
  /-- The part of a register. -/
  get : σ → SimReg k Q
  /-- A register with the part replaced. -/
  put : σ → SimReg k Q → σ
  /-- A part that has been replaced reads as the new one. -/
  get_put : ∀ r m, get (put r m) = m
  /-- A second replacement overrides the first one. -/
  put_put : ∀ r m m', put (put r m) m' = put r m'

/-- The names of the stacks that hold the `k` work tapes of a simulated machine: the tape, the side
of its head (`true` for the cells from the head to the right, `false` for the cells left of the
head) and the component of the cells (`false` for the bits that tell the non-blank cells, `true` for
the bits written in the cells). -/
abbrev SimKey (k : ℕ) := Fin k × Bool × Bool

/-- One of the two bits that represent a cell of a work tape, which is blank or holds a bit: for the
component `false`, whether the cell is not blank, and for the component `true`, the bit in the cell,
read as `false` if the cell is blank. -/
def cellBit (comp : Bool) (a : Option Bool) : Bool := if comp then a.getD false else a.isSome

/- The cell with given bits. -/
private def cellOf (f b : Option Bool) : Option Bool := if f = some true then b else none

/- The stacks holding the tapes. -/
private def cellStacks {k : ℕ} (L R : Fin k → List (Option Bool)) (a : SimKey k) : List Bool :=
  (if a.2.1 then R a.1 else L a.1).map (cellBit a.2.2)

variable {K σ Q : Type} [DecidableEq K] {k : ℕ} {x v : List Bool} {B : ℕ}

/-- **The store that holds a simulated machine.** The store `b` with the part of the register that
`ℓ` gives access to replaced by `m`, the contents of the stacks `w a`, for all names `a` of
work-tape stacks, replaced by `W a`, and the contents of the stack `cap`, which collects the output
of the machine, replaced by `o`. Here `w` is meant to be injective with values other than `cap`. -/
noncomputable def simStore (ℓ : SimLens σ k Q) (w : SimKey k → K) (cap : K) (b : Store K σ x)
    (m : SimReg k Q) (W : SimKey k → List Bool) (o : List Bool) : Store K σ x :=
  ⟨ℓ.put b.reg m, Function.extend w W (Function.update b.stk cap o), b.pos, b.out⟩

/- The first action of a simulated step: the machine reads, writes, emits and changes state. -/
private noncomputable def simWrite (tm : MultiTapeTM k Bool Q) (ℓ : SimLens σ k Q)
    (w : SimKey k → K) (cap : K) (vs : σ → Option Bool → (K → Option Bool) → Option Bool) :
    Prog K σ :=
  .act fun r i t =>
    match (ℓ.get r).1 with
    | none => ⟨r, fun _ => .keep, 0, none⟩
    | some q =>
      let a := tm.tr q (vs r i t) fun j => cellOf (t (w (j, true, false))) (t (w (j, true, true)))
      ⟨ℓ.put r (a.state, fun j => (a.workTapes j).2, a.inputTape),
        Function.extend w (fun c => if c.2.1 then (a.workTapes c.1).1.elim .keep
          fun s => .repl (cellBit c.2.2 s) else .keep)
          fun j => if j = cap then a.output.elim .keep .push else .keep, 0, none⟩

/- The second action of a simulated step: the work-tape heads move. -/
private noncomputable def simMove (ℓ : SimLens σ k Q) (w : SimKey k → K) : Prog K σ :=
  .act fun r _ t =>
    ⟨r, Function.extend w (fun c => match (ℓ.get r).2.1 c.1 with
      | .zero => .keep
      | .pos => if c.2.1 then .pop else .push ((t (w (c.1, true, c.2.2))).getD false)
      | .neg => if c.2.1 then .push ((t (w (c.1, false, c.2.2))).getD false) else .pop)
      fun _ => .keep, 0, none⟩

private lemma cellOf_map (R : List (Option Bool)) :
    cellOf (R.map (cellBit false)).head? (R.map (cellBit true)).head? = R.head?.getD none := by
  cases R with
  | nil => rfl
  | cons a R => cases a <;> simp [cellOf, cellBit]

private lemma head_map_cellBit (comp : Bool) (R : List (Option Bool)) :
    (Option.map (cellBit comp) R.head?).getD false = cellBit comp (R.head?.getD none) := by
  cases R with
  | nil => cases comp <;> rfl
  | cons a R => rfl

section SimStore

variable {ℓ : SimLens σ k Q} {w : SimKey k → K} {cap : K} {b : Store K σ x}

omit [DecidableEq K] in
private lemma extend_w {α : Type} (hw : Function.Injective w) (f : SimKey k → α) (g : K → α)
    (a : SimKey k) : Function.extend w f g (w a) = f a := hw.extend_apply f g a

/-- In the store `simStore ℓ w cap b m W o` that holds a simulated machine, the part of the register
that `ℓ` reads is `m`. -/
lemma simStore_get (m : SimReg k Q) (W : SimKey k → List Bool) (o : List Bool) :
    ℓ.get (simStore ℓ w cap b m W o).reg = m := ℓ.get_put _ _

/-- If `w` is injective, the stack `w a` of the store `simStore ℓ w cap b m W o` that holds a
simulated machine has the contents `W a`. -/
lemma simStore_w (hw : Function.Injective w) (m : SimReg k Q) (W : SimKey k → List Bool)
    (o : List Bool) (a : SimKey k) : (simStore ℓ w cap b m W o).stk (w a) = W a :=
  hw.extend_apply _ _ a

/-- If `cap` is none of the stacks `w a`, it has the contents `o` in the store
`simStore ℓ w cap b m W o` that holds a simulated machine. -/
lemma simStore_cap (hcap : ∀ a, w a ≠ cap) (m : SimReg k Q) (W : SimKey k → List Bool)
    (o : List Bool) : (simStore ℓ w cap b m W o).stk cap = o := by
  change Function.extend w W _ cap = o
  rw [Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => hcap a ha), Function.update_self]

/-- A stack that is neither `cap` nor one of the stacks `w a` has the same contents in the store
`simStore ℓ w cap b m W o` that holds a simulated machine as in the store `b`. -/
lemma simStore_other {j : K} (hj : ∀ a, w a ≠ j) (hjc : j ≠ cap) (m : SimReg k Q)
    (W : SimKey k → List Bool) (o : List Bool) :
    (simStore ℓ w cap b m W o).stk j = b.stk j := by
  change Function.extend w W _ j = _
  rw [Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => hj a ha), Function.update_of_ne hjc]

private lemma simStore_fits (hw : Function.Injective w) (hcap : ∀ a, w a ≠ cap) (hb : b.Fits B)
    {m : SimReg k Q} {W : SimKey k → List Bool} {o : List Bool} (hW : ∀ a, (W a).length ≤ B)
    (ho : o.length ≤ B) : (simStore ℓ w cap b m W o).Fits B := by
  intro j
  by_cases hj : ∃ a, w a = j
  · obtain ⟨a, rfl⟩ := hj
    rw [simStore_w hw]
    exact hW a
  · by_cases hjc : j = cap
    · subst hjc
      rw [simStore_cap hcap]
      exact ho
    · rw [simStore_other (fun a ha => hj ⟨a, ha⟩) hjc]
      exact hb j

/- The first action of a simulated step on the store holding the machine. -/
private lemma run_simWrite (tm : MultiTapeTM k Bool Q) (hw : Function.Injective w)
    (hcap : ∀ a, w a ≠ cap) {vs : σ → Option Bool → (K → Option Bool) → Option Bool}
    {i : Option Bool} {q : Q} {m : (Fin k → SignType) × SignType}
    {L R : Fin k → List (Option Bool)} {o : List Bool}
    (hvs : (simStore ℓ w cap b (some q, m) (cellStacks L R) o).eval vs = i)
    {a : Action k Bool Q} (ha : tm.tr q i (fun j => (R j).head?.getD none) = a)
    (h : (simStore ℓ w cap b (some q, m) (cellStacks L R) o).Fits B)
    (h' : (simStore ℓ w cap b (a.state, fun j => (a.workTapes j).2, a.inputTape)
      (cellStacks L fun j => zipWrite (a.workTapes j).1 (R j)) (a.output.toList ++ o)).Fits B) :
    Exec x B (simWrite tm ℓ w cap vs) (simStore ℓ w cap b (some q, m) (cellStacks L R) o)
      (simStore ℓ w cap b (a.state, fun j => (a.workTapes j).2, a.inputTape)
        (cellStacks L fun j => zipWrite (a.workTapes j).1 (R j)) (a.output.toList ++ o)) := by
  refine exec_act h h' ?_
  set S := simStore ℓ w cap b (some q, m) (cellStacks L R) o with hS
  have hcells : (fun j => cellOf ((S.stk (w (j, true, false))).head?)
      ((S.stk (w (j, true, true))).head?)) = fun j => (R j).head?.getD none := by
    funext j
    rw [hS, simStore_w hw, simStore_w hw]
    exact cellOf_map (R j)
  have heval : S.eval (fun r i t =>
      match (ℓ.get r).1 with
      | none => (⟨r, fun _ => .keep, 0, none⟩ : Act K σ)
      | some q =>
        let a := tm.tr q (vs r i t) fun j =>
          cellOf (t (w (j, true, false))) (t (w (j, true, true)))
        ⟨ℓ.put r (a.state, fun j => (a.workTapes j).2, a.inputTape),
          Function.extend w (fun c => if c.2.1 then (a.workTapes c.1).1.elim .keep
            fun s => .repl (cellBit c.2.2 s) else .keep)
            fun j => if j = cap then a.output.elim .keep .push else .keep, 0, none⟩) =
      ⟨ℓ.put S.reg (a.state, fun j => (a.workTapes j).2, a.inputTape),
          Function.extend w (fun c => if c.2.1 then (a.workTapes c.1).1.elim .keep
            fun s => .repl (cellBit c.2.2 s) else .keep)
            fun j => if j = cap then a.output.elim .keep .push else .keep, 0, none⟩ := by
    have hg : (ℓ.get S.reg).1 = some q := by rw [hS, simStore_get]
    unfold Store.eval
    dsimp only
    rw [hg]
    dsimp only
    rw [show vs S.reg (inputAt x S.pos) (fun k => (S.stk k).head?) = i from hvs, hcells, ha]
  rw [heval]
  refine Store.ext (ℓ.put_put _ _ _) (funext fun j => ?_) (moveInputPos_zero _)
    (List.append_nil _)
  dsimp only [Act.run]
  by_cases hj : ∃ c, w c = j
  · obtain ⟨⟨t, side, comp⟩, rfl⟩ := hj
    rw [extend_w hw, hS, simStore_w hw, simStore_w hw]
    cases side
    · simp [cellStacks]
    · cases hs : (a.workTapes t).1 with
      | none => simp [cellStacks, hs, zipWrite]
      | some s => simp [cellStacks, hs, zipWrite, List.map_tail]
  · rw [Function.extend_apply' _ _ _ hj]
    by_cases hjc : j = cap
    · subst hjc
      rw [ite_eq_left rfl, hS, simStore_cap hcap, simStore_cap hcap]
      cases a.output <;> simp
    · rw [ite_eq_right hjc, hS, simStore_other (fun a ha => hj ⟨a, ha⟩) hjc,
        simStore_other (fun a ha => hj ⟨a, ha⟩) hjc]
      rfl

/- The second action of a simulated step on the store holding the machine. -/
private lemma run_simMove (hw : Function.Injective w) (hcap : ∀ a, w a ≠ cap) {m : SimReg k Q}
    {L R : Fin k → List (Option Bool)} {o : List Bool}
    (h : (simStore ℓ w cap b m (cellStacks L R) o).Fits B)
    (h' : (simStore ℓ w cap b m (cellStacks (fun j => (zipMove (m.2.1 j) (L j) (R j)).1)
      fun j => (zipMove (m.2.1 j) (L j) (R j)).2) o).Fits B) :
    Exec x B (simMove ℓ w) (simStore ℓ w cap b m (cellStacks L R) o)
      (simStore ℓ w cap b m (cellStacks (fun j => (zipMove (m.2.1 j) (L j) (R j)).1)
        fun j => (zipMove (m.2.1 j) (L j) (R j)).2) o) := by
  refine exec_act h h' ?_
  refine Store.ext rfl (funext fun j => ?_) (moveInputPos_zero _) (List.append_nil _)
  dsimp only [Act.run, Store.eval]
  rw [simStore_get]
  by_cases hj : ∃ c, w c = j
  · obtain ⟨⟨t, side, comp⟩, rfl⟩ := hj
    simp only [extend_w hw, simStore_w hw]
    cases side
    · cases hd : m.2.1 t with
      | zero => simp [cellStacks, zipMove, hd]
      | neg => simp [cellStacks, zipMove, hd, List.map_tail]
      | pos => simp only [cellStacks, zipMove, hd]; simp [head_map_cellBit]
    · cases hd : m.2.1 t with
      | zero => simp [cellStacks, zipMove, hd]
      | neg => simp only [cellStacks, zipMove, hd]; simp [head_map_cellBit]
      | pos => simp [cellStacks, zipMove, hd, List.map_tail]
  · rw [Function.extend_apply' _ _ _ hj]
    by_cases hjc : j = cap
    · subst hjc
      rw [simStore_cap hcap, simStore_cap hcap]
      rfl
    · rw [simStore_other (fun a ha => hj ⟨a, ha⟩) hjc,
        simStore_other (fun a ha => hj ⟨a, ha⟩) hjc]
      rfl

end SimStore

/-! ### Running the machine -/

/- The heads of a run in space `s` stay within `[-s, s]`. -/
private lemma natAbs_pos_le {tm : MultiTapeTM k Bool Q} {s : ℕ} (hs : tm.RunsInSpace v s) (t : ℕ)
    (j : Fin k) : ((tm.runFrom (tm.initCfg v) t).workTapePos j).natAbs ≤ s := by
  have h1 := (MultiTapeNTM.ComputationPath.ofDeterministic tm v t).storage_fitsIn.pos_le j
  have h2 := hs (MultiTapeNTM.ComputationPath.ofDeterministic tm v t)
  exact h1.trans ((Finset.single_le_sum (f := fun j =>
    (MultiTapeNTM.ComputationPath.ofDeterministic tm v t).spaceUsedByTape j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans h2)

private lemma output_mono (tm : MultiTapeTM k Bool Q) {t T : ℕ} (h : t ≤ T) :
    (tm.runFrom (tm.initCfg v) t).output.length ≤ (tm.runFrom (tm.initCfg v) T).output.length := by
  induction T, h using Nat.le_induction with
  | base => exact le_rfl
  | succ T _ ih =>
    refine ih.trans ?_
    rw [MultiTapeTM.runFrom_succ]
    cases hq : (tm.runFrom (tm.initCfg v) T).state with
    | none => rw [MultiTapeTM.step_of_halt hq]
    | some q => rw [MultiTapeTM.step_of_state hq]; simp [Action.apply]

/-- The work tape `j` of a multi-tape machine after an action: it is unchanged if the action writes
nothing on it, and otherwise the symbol that the action writes, a bit or a blank, replaces the one
under the head of the tape. -/
lemma apply_workTapes_eq (a : Action k Bool Q) (c : Cfg k Bool Q v) (j : Fin k) :
    (a.apply c).workTapes j = (match (a.workTapes j).1 with
      | none => c.workTapes j
      | some s => Function.update (c.workTapes j) (c.workTapePos j) s) := by
  cases h : (a.workTapes j).1 <;> simp [Action.apply, h]

/- The loop of simulated steps. -/
private noncomputable def simLoop (tm : MultiTapeTM k Bool Q) (ℓ : SimLens σ k Q) (w : SimKey k → K)
    (cap : K) (vs : σ → Option Bool → (K → Option Bool) → Option Bool) (vm : Prog K σ) :
    Prog K σ :=
  .loop (fun r _ _ => (ℓ.get r).1.isSome) (simWrite tm ℓ w cap vs ;; simMove ℓ w ;; vm)

private lemma exec_simLoop {tm : MultiTapeTM k Bool Q} {ℓ : SimLens σ k Q} {w : SimKey k → K}
    {cap : K} {vs : σ → Option Bool → (K → Option Bool) → Option Bool} {vm : Prog K σ}
    {b : Fin (v.length + 2) → Store K σ x} (hw : Function.Injective w) (hcap : ∀ a, w a ≠ cap)
    (hb : ∀ p, (b p).Fits B)
    (hvs : ∀ p m W o, (simStore ℓ w cap (b p) m W o).eval vs = inputAt v p)
    (hvm : ∀ p m W o, (simStore ℓ w cap (b p) m W o).Fits B →
      Exec x B vm (simStore ℓ w cap (b p) m W o)
        (simStore ℓ w cap (b (moveInputPos p m.2.2)) m W o))
    {s : ℕ} (hs : tm.RunsInSpace v s) (hB : 2 * s + 1 ≤ B) {T : ℕ}
    (hT : (tm.runFrom (tm.initCfg v) T).Halted) {o : List Bool}
    (ho : (tm.runFrom (tm.initCfg v) T).output.length + o.length ≤ B) (n t : ℕ) (htn : t + n = T)
    (m : SimReg k Q) (L R : Fin k → List (Option Bool))
    (hZ : ∀ j, Zip ((tm.runFrom (tm.initCfg v) t).workTapes j)
      ((tm.runFrom (tm.initCfg v) t).workTapePos j) (L j) (R j))
    (hL : ∀ j, ZipLen s ((tm.runFrom (tm.initCfg v) t).workTapePos j) (L j) (R j))
    (hm : m.1 = (tm.runFrom (tm.initCfg v) t).state) :
    ∃ p' m' W', m'.1 = none ∧ (∀ a, (W' a).length ≤ B) ∧
      Exec x B (simLoop tm ℓ w cap vs vm)
        (simStore ℓ w cap (b (tm.runFrom (tm.initCfg v) t).inputPos) m (cellStacks L R)
          ((tm.runFrom (tm.initCfg v) t).output.reverse ++ o))
        (simStore ℓ w cap (b p') m' W'
          ((tm.runFrom (tm.initCfg v) T).output.reverse ++ o)) := by
  have hfit : ∀ (p : Fin (v.length + 2)) (m : SimReg k Q) (L R : Fin k → List (Option Bool))
      (t t' : ℕ) (_ : t ≤ T)
      (_ : ∀ j, ZipLen s ((tm.runFrom (tm.initCfg v) t').workTapePos j) (L j) (R j)),
      (∀ a, (cellStacks L R a).length ≤ B) ∧ (simStore ℓ w cap (b p) m (cellStacks L R)
        ((tm.runFrom (tm.initCfg v) t).output.reverse ++ o)).Fits B := by
    intro p m L R t t' ht hZ
    have hW : ∀ a, (cellStacks L R a).length ≤ B := by
      rintro ⟨j, side, comp⟩
      have h1 := hZ j
      have h2 := natAbs_pos_le hs t' j
      obtain ⟨h3, h4⟩ := h1
      cases side <;> simp [cellStacks] <;> omega
    refine ⟨hW, simStore_fits hw hcap (hb p) hW ?_⟩
    have := output_mono (v := v) tm ht
    rw [List.length_append, List.length_reverse]
    omega
  induction n generalizing t m L R with
  | zero =>
    obtain rfl : t = T := by omega
    refine ⟨_, m, _, by rw [hm]; exact hT, (hfit 1 m L R t t le_rfl hL).1, .loopF
      (hfit _ m L R t t le_rfl hL).2 ?_⟩
    simp only [Store.eval]
    rw [simStore_get, hm, hT]
    rfl
  | succ n ih =>
    cases hq : (tm.runFrom (tm.initCfg v) t).state with
    | none =>
      have hTt : tm.runFrom (tm.initCfg v) T = tm.runFrom (tm.initCfg v) t :=
        MultiTapeTM.runFrom_eq_of_halt tm _ (by omega) hq
      rw [hTt]
      refine ⟨_, m, _, by rw [hm]; exact hq, (hfit 1 m L R t t (by omega) hL).1, .loopF
        (hfit _ m L R t t (by omega) hL).2 ?_⟩
      simp only [Store.eval]
      rw [simStore_get, hm, hq]
      rfl
    | some q =>
      set c := tm.runFrom (tm.initCfg v) t with hc
      set a := tm.tr q c.inputSymbol c.workTapeSymbols with ha
      have hstep : tm.runFrom (tm.initCfg v) (t + 1) = a.apply c := by
        rw [MultiTapeTM.runFrom_succ, MultiTapeTM.step_of_state hq]
      have hpos : ∀ j, (tm.runFrom (tm.initCfg v) (t + 1)).workTapePos j =
          c.workTapePos j + ((a.workTapes j).2 : ℤ) := fun j => by rw [hstep]; rfl
      set R' := fun j => zipWrite (a.workTapes j).1 (R j) with hR'
      have hread : c.workTapeSymbols = fun j => (R j).head?.getD none :=
        funext fun j => (hZ j).read
      have hZ' : ∀ j, Zip ((tm.runFrom (tm.initCfg v) (t + 1)).workTapes j)
          ((tm.runFrom (tm.initCfg v) (t + 1)).workTapePos j)
          (zipMove (a.workTapes j).2 (L j) (R' j)).1
          (zipMove (a.workTapes j).2 (L j) (R' j)).2 := by
        intro j
        rw [hpos j]
        have h1 := ((hZ j).write (a.workTapes j).1).move (a.workTapes j).2
        have h2 : (tm.runFrom (tm.initCfg v) (t + 1)).workTapes j =
            (match (a.workTapes j).1 with
              | none => c.workTapes j
              | some a => Function.update (c.workTapes j) (c.workTapePos j) a) := by
          rw [hstep]
          exact apply_workTapes_eq a c j
        rw [h2]
        exact h1
      have hL1 : ∀ j, ZipLen s (c.workTapePos j) (L j) (R' j) := fun j =>
        (hL j).write (by have := natAbs_pos_le hs t j; rw [← hc] at this; omega) _
      have hL' : ∀ j, ZipLen s ((tm.runFrom (tm.initCfg v) (t + 1)).workTapePos j)
          (zipMove (a.workTapes j).2 (L j) (R' j)).1
          (zipMove (a.workTapes j).2 (L j) (R' j)).2 := by
        intro j
        have h1 := natAbs_pos_le hs (t + 1) j
        rw [hpos j] at h1 ⊢
        exact (hL1 j).move _ (by omega) (by omega)
      have hout : a.output.toList ++ (c.output.reverse ++ o) =
          (tm.runFrom (tm.initCfg v) (t + 1)).output.reverse ++ o := by
        rw [hstep]
        change _ = (c.output ++ a.output.toList).reverse ++ o
        cases a.output <;> simp
      obtain ⟨p', m', W', h1, h2, h3⟩ := ih (t + 1) (by omega)
        (a.state, fun j => (a.workTapes j).2, a.inputTape)
        (fun j => (zipMove (a.workTapes j).2 (L j) (R' j)).1)
        (fun j => (zipMove (a.workTapes j).2 (L j) (R' j)).2) hZ' hL' (by rw [hstep]; rfl)
      refine ⟨p', m', W', h1, h2, .loopT (hfit _ m L R t t (by omega) hL).2 ?_ ?_ h3⟩
      · simp only [Store.eval]
        rw [simStore_get, hm, hq]
        rfl
      · obtain ⟨m₁, m₂⟩ := m
        obtain rfl : m₁ = some q := hm.trans hq
        have hin : (tm.runFrom (tm.initCfg v) (t + 1)).inputPos =
            moveInputPos c.inputPos a.inputTape := by rw [hstep]; rfl
        rw [hin, ← hout]
        refine .seq (run_simWrite tm hw hcap (i := c.inputSymbol) (a := a) ?_ ?_
          (hfit _ _ L R t t (by omega) hL).2 ?_) (.seq (run_simMove hw hcap ?_ ?_) (hvm _ _ _ _ ?_))
        · rw [hvs, inputSymbol_eq_inputAt]
        · rw [ha, hread]
        · rw [hout]; exact (hfit _ _ L R' (t + 1) t (by omega) hL1).2
        · rw [hout]; exact (hfit _ _ L R' (t + 1) t (by omega) hL1).2
        · rw [hout]; exact (hfit _ _ _ _ (t + 1) (t + 1) (by omega) hL').2
        · rw [hout]; exact (hfit _ _ _ _ (t + 1) (t + 1) (by omega) hL').2

/- The test for the stacks of the work tapes. -/
private noncomputable def isTape (w : SimKey k → K) (j : K) : Bool :=
  open Classical in decide (∃ a, w a = j)

/-- **Running a machine.** The program over finitely many stacks that runs the machine `tm` on a
virtual input word, pushes its output on the stack `cap`, and then empties the stacks `w a` of the
work tapes and moves the virtual input head to position `1`. The part of the register that holds the
machine is given by `ℓ`, the symbol under the virtual input head by the function `vs` of the
register, the input symbol and the stack tops, a move of the virtual input head by the program `vm`,
and its way back to position `1` by the program `vr`. -/
@[no_expose] noncomputable def simP [Fintype K] (tm : MultiTapeTM k Bool Q) (ℓ : SimLens σ k Q)
    (w : SimKey k → K) (cap : K) (vs : σ → Option Bool → (K → Option Bool) → Option Bool)
    (vm vr : Prog K σ) : Prog K σ :=
  regP (fun r _ _ => ℓ.put r (some tm.q₀, fun _ => 0, 0)) ;; simLoop tm ℓ w cap vs vm ;;
    clearAll (isTape w) ;;
    regP (fun r _ _ => ℓ.put r (none, fun _ => 0, 0)) ;; vr

omit [DecidableEq K] in
private lemma simStore_setReg [DecidableEq K] {ℓ : SimLens σ k Q} {w : SimKey k → K} {cap : K}
    {b : Store K σ x} (m m' : SimReg k Q) (W : SimKey k → List Bool) (o : List Bool) :
    (simStore ℓ w cap b m W o).setReg (ℓ.put (simStore ℓ w cap b m W o).reg m') =
      simStore ℓ w cap b m' W o :=
  Store.ext (ℓ.put_put _ _ _) rfl rfl rfl

/-- **Running a machine inside a stack program.** Let there be finitely many stacks, let a store
`b p` with stacks of length at most `B` be given for every position `p` of an input head on a
virtual input word `v`, let `w` be injective and `cap` none of the stacks `w a`. For all `p`, `m`,
`W` and `o` consider the store `simStore ℓ w cap (b p) m W o` that holds a simulated machine over
`b p`. Suppose that on this store the function `vs` gives the symbol of `v` at `p` and that, if its
stacks have length at most `B`, the program `vm` takes it to the same store over `b p'`, where `p'`
is the position after the move of the input head that is pending in `m`, and the program `vr` takes
it to the same store over `b 1`, every stack staying of length at most `B`. If the machine `tm`
computes `out` on `v` in space `s`, `2 * s + 1 ≤ B`, and the lengths of `out` and `o` add up to at
most `B`, then `simP tm ℓ w cap vs vm vr` takes the store over `b 1` with any machine part `m` of
the register, empty work-tape stacks and `o` on `cap` to the store over `b 1` with empty work-tape
stacks, the reversal of `out` on top of `o` on `cap`, and no machine in the register, that is, no
state and no pending moves, every stack staying of length at most `B`. -/
theorem exec_simP [Fintype K] {tm : MultiTapeTM k Bool Q} {ℓ : SimLens σ k Q} {w : SimKey k → K}
    {cap : K} {vs : σ → Option Bool → (K → Option Bool) → Option Bool} {vm vr : Prog K σ}
    {b : Fin (v.length + 2) → Store K σ x} (hw : Function.Injective w) (hcap : ∀ a, w a ≠ cap)
    (hb : ∀ p, (b p).Fits B)
    (hvs : ∀ p m W o, (simStore ℓ w cap (b p) m W o).eval vs = inputAt v p)
    (hvm : ∀ p m W o, (simStore ℓ w cap (b p) m W o).Fits B →
      Exec x B vm (simStore ℓ w cap (b p) m W o)
        (simStore ℓ w cap (b (moveInputPos p m.2.2)) m W o))
    (hvr : ∀ p m W o, (simStore ℓ w cap (b p) m W o).Fits B →
      Exec x B vr (simStore ℓ w cap (b p) m W o) (simStore ℓ w cap (b 1) m W o))
    {s : ℕ} (hs : tm.RunsInSpace v s) (hB : 2 * s + 1 ≤ B) {out : List Bool}
    (hT : tm.Computes v out) {o : List Bool} (ho : out.length + o.length ≤ B) (m : SimReg k Q) :
    Exec x B (simP tm ℓ w cap vs vm vr) (simStore ℓ w cap (b 1) m (fun _ => []) o)
      (simStore ℓ w cap (b 1) (none, fun _ => 0, 0) (fun _ => []) (out.reverse ++ o)) := by
  obtain ⟨T, hT, rfl⟩ := hT
  have hnil : ∀ m p o, o.length ≤ B →
      (simStore ℓ w cap (b p) m (fun _ => []) o).Fits B := fun m p o ho =>
    simStore_fits hw hcap (hb p) (fun _ => by simp) ho
  have h1 := exec_regP (f := fun r _ _ => ℓ.put r (some tm.q₀, fun _ => 0, 0))
    (hnil m 1 o (by omega))
  refine .seq h1 ?_
  rw [show (simStore ℓ w cap (b 1) m (fun _ => []) o).eval
    (fun r _ _ => ℓ.put r (some tm.q₀, fun _ => 0, 0)) = ℓ.put (simStore ℓ w cap (b 1) m
      (fun _ => []) o).reg (some tm.q₀, fun _ => 0, 0) from rfl, simStore_setReg]
  obtain ⟨p', m', W', -, hW', h2⟩ := exec_simLoop hw hcap hb hvs hvm hs hB hT ho T 0 (by omega)
    (some tm.q₀, fun _ => 0, 0) (fun _ => []) (fun _ => [])
    (fun j => ⟨fun i => by simp [MultiTapeTM.runFrom], fun i => by simp [MultiTapeTM.runFrom]⟩)
    (fun j => ⟨by simp [MultiTapeTM.runFrom], by simp [MultiTapeTM.runFrom]; omega⟩) rfl
  have hnil' : (cellStacks (fun _ => []) fun _ => [] : SimKey k → List Bool) = fun _ => [] := by
    funext a
    simp [cellStacks]
  rw [hnil'] at h2
  refine .seq h2 ?_
  have h3 := exec_clearAll (P := isTape w) h2.fits.2
  have hT3 : ({ simStore ℓ w cap (b p') m' W' ((tm.runFrom (tm.initCfg v) T).output.reverse ++ o)
      with stk := fun j => if isTape w j then [] else (simStore ℓ w cap (b p') m' W'
        ((tm.runFrom (tm.initCfg v) T).output.reverse ++ o)).stk j } : Store K σ x) =
      simStore ℓ w cap (b p') m' (fun _ => [])
        ((tm.runFrom (tm.initCfg v) T).output.reverse ++ o) := by
    refine Store.ext rfl (funext fun j => ?_) rfl rfl
    by_cases hj : ∃ a, w a = j
    · obtain ⟨a, rfl⟩ := hj
      rw [simStore_w hw]
      simp [isTape]
    · dsimp only
      rw [ite_eq_right (by simpa [isTape] using hj)]
      by_cases hjc : j = cap
      · subst hjc; rw [simStore_cap hcap, simStore_cap hcap]
      · rw [simStore_other (fun a ha => hj ⟨a, ha⟩) hjc,
          simStore_other (fun a ha => hj ⟨a, ha⟩) hjc]
  rw [hT3] at h3
  refine .seq h3 ?_
  have h4 := exec_regP (f := fun r _ _ => ℓ.put r (none, fun _ => 0, 0)) h3.fits.2
  refine .seq h4 ?_
  rw [show (simStore ℓ w cap (b p') m' (fun _ => [])
      ((tm.runFrom (tm.initCfg v) T).output.reverse ++ o)).eval
    (fun r _ _ => ℓ.put r (none, fun _ => 0, 0)) = ℓ.put (simStore ℓ w cap (b p') m'
      (fun _ => []) ((tm.runFrom (tm.initCfg v) T).output.reverse ++ o)).reg
        (none, fun _ => 0, 0) from rfl, simStore_setReg] at h4 ⊢
  exact hvr _ _ _ _ h4.fits.2

end Cslib.Turing.MultiTapeTM.StackProgram
