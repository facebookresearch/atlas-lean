/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Borodin.Internal.ColumnAutomata
public import CSLibExt.Computability.Complexity.Borodin.Internal.ReachabilityCircuit
public import CSLibExt.Computability.Machines.Turing.MultiTape.StackProgram.Simulation
public import Mathlib.Basic.Finite.Sigma

/-!
# Configurations of a space-bounded machine as words

A configuration of a nondeterministic multi-tape machine that has used few work-tape cells is
written as a word of fixed length: a header for the state, the boundary flag of the input head and
the output so far, a track for the position of the input head in binary, and four tracks for each
work tape, which list the cells on both sides of its head. For each symbol under the input head, a
finite automaton that reads the columns of two such words decides whether the machine steps from
one to the other (`recog_stepOk`), and the machine accepts exactly when the word of ones is
reached from the word of zeros (`accepts_iff`).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.ConfigurationWords

open _root_.Turing Cslib.Complexity.Classes Cslib.Turing.MultiTapeTM.StackProgram
open Cslib.Complexity.ColumnAutomata Cslib.Complexity.ReachabilityCircuit

/-! ### Headers and columns -/

/-- **Headers.** What the header of the word of a configuration holds, for a machine with the states
`Q`: `none` marks acceptance, and otherwise it holds the state, which is `none` for a halted
machine, whether the input head is at its left boundary position, and the class of the output
written so far: `0` for the empty word, `1` for `[true]` and `2` for all other words. -/
abbrev Hdr (Q : Type) := Option (Option Q × Bool × Fin 3)

/- The class of an output word: empty, `[true]`, or another word. -/
private def outClass : List Bool → Fin 3
  | [] => 0
  | [true] => 1
  | _ => 2

/- The class of an output word after one more optional letter. -/
private def outNext : Fin 3 → Option Bool → Fin 3
  | c, none => c
  | 0, some true => 1
  | _, some _ => 2

private lemma outClass_append (l : List Bool) (o : Option Bool) :
    outClass (l ++ o.toList) = outNext (outClass l) o := by
  cases o with
  | none => simp [outNext]
  | some b =>
    match l with
    | [] => cases b <;> rfl
    | [true] => cases b <;> rfl
    | [false] => cases b <;> rfl
    | c :: _ :: _ => cases c <;> cases b <;> rfl

private lemma outClass_eq_one {l : List Bool} : outClass l = 1 ↔ l = [true] := by
  match l with
  | [] => simp [outClass]
  | [true] => simp [outClass]
  | [false] => simp [outClass]
  | _ :: _ :: _ => simp [outClass]

/-- The tracks of the word of a configuration, for a machine with `k` work tapes: `none` stands for
the position of the input head in binary, and `some (t, side, comp)` for the cells of the work tape
`t` on one side of its head (`true` for the cells from the head to the right, `false` for the cells
left of it), namely the bits that tell the non-blank cells if `comp` is `false`, and the bits
written in the cells if `comp` is `true`. -/
abbrev Track (k : ℕ) := Option (SimKey k)

/-- A column of two words of configurations and of the binary form of the input length: the letters
of the first word in all tracks at one place, those of the second word, and a bit of the input
length. -/
abbrev Col (k : ℕ) := (Track k → Bool) × (Track k → Bool) × Bool

/- The cell with given bits. -/
private def cellB (f b : Bool) : Option Bool := if f then some b else none

/- A cell of the first word in a column. -/
private def cellU {k : ℕ} (t : Fin k) (side : Bool) (a : Col k) : Option Bool :=
  cellB (a.1 (some (t, side, false))) (a.1 (some (t, side, true)))

/- A cell of the second word in a column. -/
private def cellV {k : ℕ} (t : Fin k) (side : Bool) (a : Col k) : Option Bool :=
  cellB (a.2.1 (some (t, side, false))) (a.2.1 (some (t, side, true)))

/- The cell under the head after a write. -/
private def wrote {k : ℕ} (t : Fin k) (wr : Option (Option Bool)) (a : Col k) : Option Bool :=
  wr.getD (cellU t true a)

/- The rule on the columns for one work tape: the second word holds the tape of the first one
after a write and a move. -/
private def tapeRule {k : ℕ} (t : Fin k) (wr : Option (Option Bool)) (mv : SignType) (c : Fin 3)
    (prev : Option (Col k)) (cur : Col k) (next : Option (Col k)) : Prop :=
  match mv with
  | .zero => cellV t false cur = cellU t false cur ∧
      cellV t true cur = if c = 0 then wrote t wr cur else cellU t true cur
  | .pos => cellV t false cur =
        (if c = 0 then wrote t wr cur else prev.elim none (cellU t false)) ∧
      cellV t true cur = next.elim none (cellU t true)
  | .neg => cellV t true cur =
        (if c = 0 then cellU t false cur
          else if c = 1 then prev.elim none (wrote t wr) else prev.elim none (cellU t true)) ∧
      cellV t false cur = next.elim none (cellU t false)

/- The rule for a work tape on all columns. -/
private def TapeOk {k : ℕ} (t : Fin k) (wr : Option (Option Bool)) (mv : SignType)
    (l : List (Col k)) : Prop :=
  ∀ z (hz : z < l.length),
    tapeRule t wr mv (cap2 z) (if z = 0 then none else l[z - 1]?) l[z] l[z + 1]?

/-- The number that the position track of the first word writes in binary in the list `l` of
columns, least significant bit first. -/
def numU {k : ℕ} (l : List (Col k)) : ℕ := natOf (l.map fun a => a.1 none)

/- The number written in the position track of the second word. -/
private def numV {k : ℕ} (l : List (Col k)) : ℕ := natOf (l.map fun a => a.2.1 none)

/-- The input length that the last track of the list `l` of columns writes in binary, least
significant bit first. -/
def numN {k : ℕ} (l : List (Col k)) : ℕ := natOf (l.map fun a => a.2.2)

/- The rule for the input head: its boundary flag and its position after a move. -/
private def InputOk {k : ℕ} (lf lf' : Bool) (d : SignType) (l : List (Col k)) : Prop :=
  match d with
  | .zero => lf' = lf ∧ numV l = numU l
  | .pos => lf' = false ∧ if lf = true then numV l = numU l
      else (numU l < numN l → numV l = numU l + 1) ∧ (¬ numU l < numN l → numV l = numU l)
  | .neg => if lf = true then lf' = true ∧ numV l = numU l
      else (numU l = 0 → lf' = true ∧ numV l = numU l) ∧
        (¬ numU l = 0 → lf' = false ∧ numU l = numV l + 1)

variable {k : ℕ} {Q : Type}

/-- **The rule for one step.** Let `hu` and `hv` be the headers of two words of configurations and
`l` the list of their columns. If neither of them is the accepting header, the rule says that the
machine can go in one step from the first configuration to the second one when it reads the input
symbol `i`: the first configuration is not halted, and some action that the machine allows in its
state for `i` and for the symbols under the heads of the work tapes, which are in the first column,
leads to the state, the class of the output, the boundary flag and the position of the input head,
and the cells of the work tapes that the second word holds. In addition a halted configuration with
the output `[true]` steps to the accepting header, and the accepting header steps to itself and to
no other header. -/
@[no_expose] def StepOk (ntm : MultiTapeNTM k Bool Q) (hu hv : Hdr Q) (i : Option Bool)
    (l : List (Col k)) : Prop :=
  match hv, hu with
  | none, none => True
  | none, some (s, _, o) => s = none ∧ o = 1
  | some _, none => False
  | some (s', lf', o'), some (s, lf, o) =>
    ∃ (q : Q) (a : Action k Bool Q), s = some q ∧
      ntm.Tr q i (fun t => l[0]?.elim none (cellU t true)) a ∧ s' = a.state ∧
      o' = outNext o a.output ∧ (∀ t, TapeOk t (a.workTapes t).1 (a.workTapes t).2 l) ∧
      InputOk lf lf' a.inputTape l

/- A machine over a finite alphabet with finitely many states has finitely many actions. -/
private lemma finite_action [Finite Q] : Finite (Action k Bool Q) :=
  Finite.of_injective (fun a : Action k Bool Q => (a.inputTape, a.workTapes, a.output, a.state))
    fun a b h => by
      cases a
      cases b
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl

private lemma recog_first [Finite (Col k)] (F : Option (Col k) → Prop) :
    Recog₁ fun l : List (Col k) => F l[0]? := by
  refine ⟨Option (Col k), inferInstance, none, fun d a => some (d.getD a), fun _ d => F d,
    fun _ l => ?_⟩
  have key : ∀ (l : List (Col k)) (a : Col k),
      l.foldl (fun d a => some (d.getD a)) (some a) = some a := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons b l ih => intro a; exact ih a
  cases l with
  | nil => rfl
  | cons a l =>
    change F (l.foldl (fun d a => some (d.getD a)) (some a)) ↔ F (some a)
    rw [key]

private lemma recog_numU_zero : Recog₁ fun l : List (Col k) => numU l = 0 := by
  refine (Recog₁.natOf_eq (fun a : Col k => a.1 none) fun _ => false).congr fun l => ?_
  have : natOf (l.map fun _ => false) = 0 := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, natOf_cons, ih]; rfl
  rw [this]
  rfl

private lemma recog_inputOk (lf lf' : Bool) (d : SignType) :
    Recog₁ fun l : List (Col k) => InputOk lf lf' d l := by
  have h1 : Recog₁ fun l : List (Col k) => numV l = numU l := Recog₁.natOf_eq _ _
  have h2 : Recog₁ fun l : List (Col k) => numU l < numN l := Recog₁.natOf_lt _ _
  have h3 : Recog₁ fun l : List (Col k) => numV l = numU l + 1 := Recog₁.natOf_succ _ _
  have h4 : Recog₁ fun l : List (Col k) => numU l = numV l + 1 := Recog₁.natOf_succ _ _
  have h5 : Recog₁ fun l : List (Col k) => numU l = 0 := recog_numU_zero
  cases d with
  | zero => exact (Recog₁.const (lf' = lf)).and h1
  | pos =>
    cases lf with
    | true => exact ((Recog₁.const (lf' = false)).and h1).congr fun l => by simp [InputOk]
    | false =>
      exact ((Recog₁.const (lf' = false)).and ((h2.imp h3).and (h2.not.imp h1))).congr
        fun l => by simp [InputOk]
  | neg =>
    cases lf with
    | true => exact ((Recog₁.const (lf' = true)).and h1).congr fun l => by simp [InputOk]
    | false =>
      exact ((h5.imp ((Recog₁.const (lf' = true)).and h1)).and
        (h5.not.imp ((Recog₁.const (lf' = false)).and h4))).congr fun l => by simp [InputOk]

/-- **Steps are decided by a finite automaton.** For a nondeterministic machine with finitely many
states, one finite automaton that reads the columns of two words decides the rule `StepOk` for one
step, for all pairs of headers and all input symbols, and also (index `none`) whether the number in
the position track of the first word is smaller than the input length. -/
theorem recog_stepOk [Finite Q] (ntm : MultiTapeNTM k Bool Q) :
    Recog fun (p : Option (Hdr Q × Hdr Q × Option Bool)) (l : List (Col k)) =>
      p.elim (numU l < numN l) fun p => StepOk ntm p.1 p.2.1 p.2.2 l := by
  have hfin : Finite (Action k Bool Q) := finite_action
  refine Recog.family fun p => ?_
  rcases p with _ | ⟨hu, hv, i⟩
  · exact Recog₁.natOf_lt _ _
  · rcases hv with _ | ⟨s', lf', o'⟩ <;> rcases hu with _ | ⟨s, lf, o⟩
    · exact Recog₁.const _
    · exact Recog₁.const _
    · exact Recog₁.const _
    · refine Recog₁.exists fun q => Recog₁.exists fun a => ?_
      refine (Recog₁.const _).and ((recog_first fun c => ntm.Tr q i
        (fun t => c.elim none (cellU t true)) a).and ((Recog₁.const _).and
          ((Recog₁.const _).and ((Recog₁.forall fun t => Recog₁.adj _).and
            (recog_inputOk lf lf' a.inputTape)))))

/-! ### Words -/

/-- **Layouts of headers.** A way to read the first letters of a word as a header, for a machine
with the states `Q` and the initial state `q₀`, in which every header can be written, zeros give the
initial header and ones the accepting one. -/
structure Layout (Q : Type) (q₀ : Q) where
  /-- The number of letters of a header. -/
  h₀ : ℕ
  /-- The header read from its letters. -/
  dec : (Fin h₀ → Bool) → Hdr Q
  /-- Every header is read from some letters. -/
  dec_surj : Function.Surjective dec
  /-- Zeros give the initial header: state `q₀`, input head not at the left boundary, no output. -/
  dec_false : dec (fun _ => false) = some (some q₀, false, 0)
  /-- Ones give the accepting header. -/
  dec_true : dec (fun _ => true) = none

/-- For a finite set `Q` of states and an initial state `q₀` there is a layout of headers: a way to
read the first letters of a word as a header in which every header can be written, zeros give the
initial header and ones the accepting one. -/
lemma exists_layout [Finite Q] (q₀ : Q) : Nonempty (Layout Q q₀) := by
  classical
  have : Finite (Hdr Q) := inferInstance
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Hdr Q)
  let one : Hdr Q → Fin (n + 2) → Bool := fun h i => decide (i.val = (e h).val)
  have hone : Function.Injective one := by
    intro a b hab
    have h1 := congrFun hab ⟨(e a).val, by omega⟩
    simp only [one, decide_true] at h1
    exact e.injective (Fin.ext (of_decide_eq_true h1.symm))
  have h0 : ∀ h, one h ≠ fun _ => false := by
    intro h hh
    have h1 := congrFun hh ⟨(e h).val, by omega⟩
    simp [one] at h1
  have h1 : ∀ h, one h ≠ fun _ => true := by
    intro h hh
    have h1 := congrFun hh ⟨n, by omega⟩
    have := (e h).isLt
    simp [one] at h1
    omega
  refine ⟨⟨n + 2, fun b => if b = (fun _ => false) then some (some q₀, false, 0)
    else if h : ∃ a, one a = b then h.choose else none, fun a => ⟨one a, ?_⟩, by simp, ?_⟩⟩
  · dsimp only
    rw [ite_eq_right (h0 a), dite_eq_left ⟨a, rfl⟩]
    exact hone (Exists.choose_spec (⟨a, rfl⟩ : ∃ a', one a' = one a))
  · rw [ite_eq_right (fun h => by simpa using congrFun h 0), dite_eq_right]
    rintro ⟨a, ha⟩
    exact h1 a ha

/-- The number of tracks of the word of a configuration, for a machine with `k` work tapes. -/
def numTracks (k : ℕ) : ℕ := Fintype.card (Track k)

/-- A numbering of the tracks of the word of a configuration, for a machine with `k` work tapes,
which fixes their order in the word. -/
noncomputable def trackEquiv (k : ℕ) : Track k ≃ Fin (numTracks k) := Fintype.equivFin (Track k)

variable {q₀ : Q}

/-- The length of the words of configurations with `ℓ` columns, for a machine with `k` work tapes:
the letters of the header, and `ℓ` letters for every track. -/
def Layout.width (Λ : Layout Q q₀) (k ℓ : ℕ) : ℕ := Λ.h₀ + numTracks k * ℓ

/-- The header that the layout `Λ` reads from the first letters of the word `u`, where letters
beyond the end of `u` read as `false`. -/
def Layout.hdr (Λ : Layout Q q₀) (u : List Bool) : Hdr Q := Λ.dec fun i => u.getD i false

/-- The track `τ` of a word `u` with `ℓ` columns in the layout `Λ`: the `ℓ` letters at the place of
the track, the tracks following the header in the order of `trackEquiv`. Letters beyond the end of
`u` read as `false`. -/
noncomputable def Layout.trk (Λ : Layout Q q₀) (ℓ : ℕ) (u : List Bool) (τ : Track k) : List Bool :=
  field u (Λ.h₀ + (trackEquiv k τ).val * ℓ) ℓ

/- A cell of a word. -/
private noncomputable def Layout.cell (Λ : Layout Q q₀) (ℓ : ℕ) (u : List Bool) (t : Fin k)
    (side : Bool) (z : ℕ) : Option Bool :=
  cellB ((Λ.trk ℓ u (some (t, side, false))).getD z false)
    ((Λ.trk ℓ u (some (t, side, true))).getD z false)

/-- The list of `ℓ` columns made of two families `U` and `V` of tracks and a word `N`: the column
with index `z` holds the letters with index `z` of all tracks of `U` and `V` and of `N`, where
letters beyond the end of a word read as `false`. -/
def columns (ℓ : ℕ) (U V : Track k → List Bool) (N : List Bool) : List (Col k) :=
  List.ofFn fun z : Fin ℓ =>
    (fun τ => (U τ).getD z false, fun τ => (V τ).getD z false, N.getD z false)

@[simp] private lemma length_trk (Λ : Layout Q q₀) (ℓ : ℕ) (u : List Bool) (τ : Track k) :
    (Λ.trk ℓ u τ).length = ℓ := length_field _ _ _

private lemma getD_eq_false_of_le {l : List Bool} {z : ℕ} (h : l.length ≤ z) :
    l.getD z false = false := by
  rw [List.getD, List.getElem?_eq_none h]
  rfl

private lemma Layout.cell_of_le (Λ : Layout Q q₀) {ℓ : ℕ} (u : List Bool) (t : Fin k) (side : Bool)
    {z : ℕ} (h : ℓ ≤ z) : Λ.cell ℓ u t side z = none := by
  unfold Layout.cell
  rw [getD_eq_false_of_le (by simpa using h)]
  rfl

/- The word with given header letters and tracks. -/
private noncomputable def Layout.make (Λ : Layout Q q₀) (hb : Fin Λ.h₀ → Bool)
    (tr : Track k → List Bool) : List Bool :=
  List.ofFn hb ++ (List.ofFn fun i => tr ((trackEquiv k).symm i)).flatten

private lemma length_flatten_of {ℓ : ℕ} {L : List (List Bool)} (h : ∀ l ∈ L, l.length = ℓ) :
    L.flatten.length = L.length * ℓ := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatten_cons, List.length_append, ih fun l hl => h l (List.mem_cons_of_mem _ hl),
      h a List.mem_cons_self, List.length_cons]
    ring

private lemma Layout.length_make (Λ : Layout Q q₀) {ℓ : ℕ} (hb : Fin Λ.h₀ → Bool)
    {tr : Track k → List Bool} (htr : ∀ τ, (tr τ).length = ℓ) :
    (Λ.make hb tr).length = Λ.width k ℓ := by
  rw [Layout.make, List.length_append, length_flatten_of (ℓ := ℓ)]
  · simp [Layout.width]
  · intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact htr _

private lemma Layout.hdr_make (Λ : Layout Q q₀) (hb : Fin Λ.h₀ → Bool) (tr : Track k → List Bool) :
    Λ.hdr (Λ.make hb tr) = Λ.dec hb := by
  unfold Layout.hdr Layout.make
  congr 1
  funext i
  have := i.isLt
  rw [List.getD, List.getElem?_append_left (by simp)]
  simp

private lemma Layout.trk_make (Λ : Layout Q q₀) {ℓ : ℕ} (hb : Fin Λ.h₀ → Bool)
    {tr : Track k → List Bool} (htr : ∀ τ, (tr τ).length = ℓ) (τ : Track k) :
    Λ.trk ℓ (Λ.make hb tr) τ = tr τ := by
  set L := List.ofFn fun i => tr ((trackEquiv k).symm i) with hL
  have hlen : ∀ l ∈ L, l.length = ℓ := by
    intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact htr _
  set i := trackEquiv k τ with hi
  have hiL : i.val < L.length := by simp [hL]
  have hget : L[i.val] = tr τ := by simp [hL, hi]
  have hsplit : L.flatten = (L.take i).flatten ++ tr τ ++ (L.drop (i + 1)).flatten := by
    conv_lhs => rw [← List.take_append_drop i.val L, List.drop_eq_getElem_cons hiL]
    rw [hget]
    simp
  have htake : (L.take i).flatten.length = i.val * ℓ := by
    rw [length_flatten_of fun l hl => hlen l (List.mem_of_mem_take hl), List.length_take,
      min_eq_left hiL.le]
  unfold Layout.trk Layout.make
  rw [← hL, hsplit, ← List.append_assoc, ← List.append_assoc]
  exact field_append (by rw [List.length_append, List.length_ofFn, htake]) (htr τ)

/-! ### Configurations and their words -/

section Enc

variable {ntm : MultiTapeNTM k Bool Q} {x : List Bool} (Λ : Layout Q ntm.q₀) {ℓ : ℕ}

/- The cells of a configuration on one side of a head, from the head outwards; the right side starts
with the cell under the head. -/
private def cellAt (c : Cfg k Bool Q x) (t : Fin k) (side : Bool) (z : ℕ) : Option Bool :=
  if side then c.workTapes t (c.workTapePos t + z) else c.workTapes t (c.workTapePos t - 1 - z)

/- A word that represents a configuration on `ℓ` columns. -/
private structure Enc (ℓ : ℕ) (c : Cfg k Bool Q x) (u : List Bool) : Prop where
  hdr : Λ.hdr u = some (c.state, decide (c.inputPos.val = 0), outClass c.output)
  num : natOf (Λ.trk (k := k) ℓ u none) = c.inputPos.val - 1
  cell : ∀ t side z, z < ℓ → Λ.cell ℓ u t side z = cellAt c t side z

/- All cells at distance at least `ℓ` from the heads are blank. -/
private def Near (ℓ : ℕ) (c : Cfg k Bool Q x) : Prop := ∀ t side z, ℓ ≤ z → cellAt c t side z = none

private lemma cellB_cellBit (a : Option Bool) : cellB (cellBit false a) (cellBit true a) = a := by
  cases a <;> rfl

private lemma field_zero_natOf {J : List Bool} {m : ℕ} (h : J.length ≤ m) :
    natOf (field J 0 m) = natOf J := by
  have h1 : field J 0 m = J ++ List.replicate (m - J.length) false := by
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    simp only [field, List.getElem_ofFn, Nat.zero_add]
    rcases Nat.lt_or_ge i J.length with hi | hi
    · rw [List.getElem_append_left hi, List.getD, List.getElem?_eq_getElem hi]
      rfl
    · rw [List.getElem_append_right hi, getD_eq_false_of_le hi]
      simp
  have h2 : ∀ r, natOf (List.replicate r false) = 0 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih => rw [List.replicate_succ, natOf_cons, ih]; rfl
  rw [h1, natOf_append, h2]
  simp

/- Every configuration whose input position fits in `ℓ` bits is represented by a word. -/
private lemma exists_enc (c : Cfg k Bool Q x) (hc : c.inputPos.val - 1 < 2 ^ ℓ) :
    ∃ u : List Bool, u.length = Λ.width k ℓ ∧ Enc Λ ℓ c u := by
  obtain ⟨hb, hhb⟩ := Λ.dec_surj (some (c.state, decide (c.inputPos.val = 0), outClass c.output))
  let tr : Track k → List Bool := fun τ => τ.elim
    (field (Computability.encodeNat (c.inputPos.val - 1)) 0 ℓ)
    fun a => List.ofFn fun z : Fin ℓ => cellBit a.2.2 (cellAt c a.1 a.2.1 z)
  have htr : ∀ τ, (tr τ).length = ℓ := by
    rintro (_ | a) <;> simp [tr]
  refine ⟨Λ.make hb tr, Λ.length_make hb htr, ⟨by rw [Λ.hdr_make, hhb], ?_, ?_⟩⟩
  · rw [Λ.trk_make hb htr]
    change natOf (field _ 0 ℓ) = _
    rw [field_zero_natOf (length_encodeNat_le_iff.mpr hc), natOf_encodeNat]
  · intro t side z hz
    unfold Layout.cell
    rw [Λ.trk_make hb htr, Λ.trk_make hb htr]
    simp only [tr, Option.elim_some, List.getD, List.getElem?_ofFn, hz, ↓reduceDIte,
      Option.getD_some]
    exact cellB_cellBit _

/- The word of zeros represents the initial configuration. -/
private lemma enc_init : Enc Λ ℓ (ntm.initCfg x) (List.replicate (Λ.width k ℓ) false) := by
  have hget : ∀ i m, (List.replicate m false).getD i false = false := by
    intro i m
    rw [List.getD, List.getElem?_replicate]
    split_ifs <;> rfl
  have htrk : ∀ τ : Track k, Λ.trk ℓ (List.replicate (Λ.width k ℓ) false) τ =
      List.replicate ℓ false := by
    intro τ
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [Layout.trk, field, List.getElem_ofFn, List.getElem_replicate]
    exact hget _ _
  refine ⟨?_, ?_, fun t side z hz => ?_⟩
  · unfold Layout.hdr
    simp only [hget]
    rw [Λ.dec_false]
    simp [outClass]
  · rw [htrk]
    have h2 : ∀ r, natOf (List.replicate r false) = 0 := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih => rw [List.replicate_succ, natOf_cons, ih]; rfl
    rw [h2]
    simp
  · unfold Layout.cell
    rw [htrk, htrk, hget]
    cases side <;> simp [cellAt, cellB]

/- The word of ones carries the accepting header. -/
private lemma hdr_ones {m : ℕ} (hm : Λ.h₀ ≤ m) : Λ.hdr (List.replicate m true) = none := by
  rw [← Λ.dec_true]
  unfold Layout.hdr
  congr 1
  funext i
  have := i.isLt
  rw [List.getD, List.getElem?_replicate, ite_eq_left (by omega)]
  rfl

end Enc

/-! ### Steps on words -/

section Step

/- The cells on both sides of a head after a write and a move, from those before. -/
private def newCell (wr : Option (Option Bool)) (mv : SignType) (L R : ℕ → Option Bool)
    (side : Bool) (z : ℕ) : Option Bool :=
  match mv, side with
  | .zero, false => L z
  | .zero, true => if z = 0 then wr.getD (R 0) else R z
  | .pos, false => if z = 0 then wr.getD (R 0) else L (z - 1)
  | .pos, true => R (z + 1)
  | .neg, false => L (z + 1)
  | .neg, true => if z = 0 then L 0 else if z = 1 then wr.getD (R 0) else R (z - 1)

private lemma cellAt_apply {x : List Bool} (a : Action k Bool Q) (c : Cfg k Bool Q x) (t : Fin k)
    (side : Bool) (z : ℕ) : cellAt (a.apply c) t side z =
      newCell (a.workTapes t).1 (a.workTapes t).2 (cellAt c t false) (cellAt c t true) side z := by
  have hT : ∀ y : ℤ, (a.apply c).workTapes t y =
      if y = c.workTapePos t then (a.workTapes t).1.getD (c.workTapes t y)
        else c.workTapes t y := by
    intro y
    rw [apply_workTapes_eq]
    cases h : (a.workTapes t).1 with
    | none => simp
    | some s => simp [Function.update_apply]
  have hp : (a.apply c).workTapePos t = c.workTapePos t + ((a.workTapes t).2 : ℤ) := rfl
  unfold cellAt newCell
  rw [hp]
  simp only [hT]
  cases hd : (a.workTapes t).2 with
  | zero =>
    have h0 : ((SignType.zero : SignType) : ℤ) = 0 := rfl
    rw [h0]
    cases side with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [ite_eq_right (by omega)]; simp
    | true =>
      simp only [↓reduceIte, add_zero]
      by_cases hz : z = 0
      · subst hz; simp
      · rw [ite_eq_right (by omega), ite_eq_right hz]
  | pos =>
    have h0 : ((SignType.pos : SignType) : ℤ) = 1 := rfl
    rw [h0]
    cases side with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hz : z = 0
      · subst hz; simp
      · rw [ite_eq_right (by omega), ite_eq_right hz]
        congr 1
        omega
    | true =>
      simp only [↓reduceIte]
      rw [ite_eq_right (by omega)]
      congr 1
      push_cast
      ring
  | neg =>
    have h0 : ((SignType.neg : SignType) : ℤ) = -1 := rfl
    rw [h0]
    cases side with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right (by omega)]
      congr 1
      push_cast
      ring
    | true =>
      simp only [↓reduceIte, Bool.false_eq_true]
      by_cases hz : z = 0
      · subst hz
        rw [ite_eq_right (by omega)]
        simp only [↓reduceIte]
        congr 1
      · by_cases hz1 : z = 1
        · subst hz1; simp
        · rw [ite_eq_right (by omega), ite_eq_right hz, ite_eq_right hz1]
          congr 1
          omega

variable {q₀ : Q} (Λ : Layout Q q₀) {ℓ : ℕ} {u v nb : List Bool}

/-- The list of the `ℓ` columns of two words `u` and `v` of configurations in the layout `Λ` and of
the word `nb`, which is meant to be the binary form of the input length. -/
noncomputable def Layout.cols (Λ : Layout Q q₀) (k ℓ : ℕ) (u v nb : List Bool) : List (Col k) :=
  columns ℓ (Λ.trk ℓ u) (Λ.trk ℓ v) nb

@[simp] private lemma length_cols : (Λ.cols k ℓ u v nb).length = ℓ := by simp [Layout.cols, columns]

private lemma getElem_cols {z : ℕ} (hz : z < (Λ.cols k ℓ u v nb).length) : (Λ.cols k ℓ u v nb)[z] =
    (fun τ => (Λ.trk ℓ u τ).getD z false, fun τ => (Λ.trk ℓ v τ).getD z false,
      nb.getD z false) := by
  simp only [Layout.cols, columns, List.getElem_ofFn]

private lemma cellU_cols {z : ℕ} (t : Fin k) (side : Bool) :
    (Λ.cols k ℓ u v nb)[z]?.elim none (cellU t side) = Λ.cell ℓ u t side z := by
  by_cases hz : z < ℓ
  · rw [List.getElem?_eq_getElem (by simpa using hz), getElem_cols]
    rfl
  · rw [List.getElem?_eq_none (by simpa using hz), Λ.cell_of_le _ _ _ (by omega)]
    rfl

private lemma tapeOk_iff (t : Fin k) (wr : Option (Option Bool)) (mv : SignType) :
    TapeOk t wr mv (Λ.cols k ℓ u v nb) ↔ ∀ side z, z < ℓ → Λ.cell ℓ v t side z =
      newCell wr mv (Λ.cell ℓ u t false) (Λ.cell ℓ u t true) side z := by
  have key : ∀ z (hz : z < (Λ.cols k ℓ u v nb).length),
      tapeRule t wr mv (cap2 z) (if z = 0 then none else (Λ.cols k ℓ u v nb)[z - 1]?)
        (Λ.cols k ℓ u v nb)[z] (Λ.cols k ℓ u v nb)[z + 1]? ↔
      Λ.cell ℓ v t false z = newCell wr mv (Λ.cell ℓ u t false) (Λ.cell ℓ u t true) false z ∧
      Λ.cell ℓ v t true z = newCell wr mv (Λ.cell ℓ u t false) (Λ.cell ℓ u t true) true z := by
    intro z hz
    have hU : ∀ side, cellU t side (Λ.cols k ℓ u v nb)[z] = Λ.cell ℓ u t side z := by
      intro side; rw [getElem_cols]; rfl
    have hV : ∀ side, cellV t side (Λ.cols k ℓ u v nb)[z] = Λ.cell ℓ v t side z := by
      intro side; rw [getElem_cols]; rfl
    have hW : wrote t wr (Λ.cols k ℓ u v nb)[z] = wr.getD (Λ.cell ℓ u t true z) := by
      rw [wrote, hU]
    have hc0 : cap2 z = 0 ↔ z = 0 := by
      rw [Fin.ext_iff]; simp [cap2]
    have hc1 : cap2 z = 1 ↔ z = 1 := by
      rw [Fin.ext_iff]; simp [cap2]; omega
    cases mv with
    | zero =>
      simp only [tapeRule, newCell, hU, hV, hW, hc0]
      by_cases h0 : z = 0
      · subst h0; simp
      · simp [h0]
    | pos =>
      simp only [tapeRule, newCell, hV, hc0, cellU_cols]
      by_cases h0 : z = 0
      · subst h0; simp [hW]
      · simp [h0, cellU_cols]
    | neg =>
      simp only [tapeRule, newCell, hU, hV, hc0, hc1, cellU_cols]
      by_cases h0 : z = 0
      · subst h0
        simp [and_comm]
      · by_cases h1 : z = 1
        · subst h1
          have hz' : 0 < (Λ.cols k ℓ u v nb).length := by omega
          have hW' : wrote t wr (Λ.cols k ℓ u v nb)[0] = wr.getD (Λ.cell ℓ u t true 0) := by
            rw [wrote, getElem_cols]; rfl
          simp [List.getElem?_eq_getElem hz', hW', and_comm]
        · simp [h0, h1, cellU_cols, and_comm]
  constructor
  · intro h side z hz
    have := (key z (by simpa using hz)).mp (h z (by simpa using hz))
    cases side
    · exact this.1
    · exact this.2
  · intro h z hz
    exact (key z hz).mpr ⟨h false z (by simpa using hz), h true z (by simpa using hz)⟩

/-- The number that the position track of the first word writes in the columns of `u`, `v` and `nb`
is the number that the position track of `u` writes in binary, least significant bit first. -/
lemma numU_cols : numU (Λ.cols k ℓ u v nb) = natOf (Λ.trk (k := k) ℓ u none) := by
  unfold numU
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map, getElem_cols]
  simp [List.getD, List.getElem?_eq_getElem h2]

private lemma numV_cols : numV (Λ.cols k ℓ u v nb) = natOf (Λ.trk (k := k) ℓ v none) := by
  unfold numV
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map, getElem_cols]
  simp [List.getD, List.getElem?_eq_getElem h2]

private lemma numN_cols (h : nb.length ≤ ℓ) : numN (Λ.cols k ℓ u v nb) = natOf nb := by
  rw [← field_zero_natOf h]
  unfold numN
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map, getElem_cols]
  simp [field]

end Step

section Machine

variable {ntm : MultiTapeNTM k Bool Q} {x : List Bool} {Λ : Layout Q ntm.q₀} {ℓ : ℕ}
  {u v nb : List Bool} {c : Cfg k Bool Q x}

/- The rule for the input head on the columns of two words. -/
private lemma inputOk_iff (hu : Enc Λ ℓ c u) (hnb : nb.length ≤ ℓ) (hn : natOf nb = x.length)
    (d : SignType) (lf' : Bool) : InputOk (decide (c.inputPos.val = 0)) lf' d (Λ.cols k ℓ u v nb) ↔
      lf' = decide ((moveInputPos c.inputPos d).val = 0) ∧
        natOf (Λ.trk (k := k) ℓ v none) = (moveInputPos c.inputPos d).val - 1 := by
  have hU := numU_cols Λ (k := k) (ℓ := ℓ) (u := u) (v := v) (nb := nb)
  have hV := numV_cols Λ (k := k) (ℓ := ℓ) (u := u) (v := v) (nb := nb)
  have hN := numN_cols Λ (k := k) (ℓ := ℓ) (u := u) (v := v) hnb
  rw [hu.num] at hU
  rw [hn] at hN
  have hlt := c.inputPos.isLt
  generalize c.inputPos = p at *
  unfold InputOk
  rw [hU, hV, hN]
  cases d with
  | zero =>
    have : moveInputPos p .zero = p := moveInputPos_zero p
    rw [this]
  | pos =>
    have : (moveInputPos p .pos).val = if p.val = x.length + 1 then x.length + 1 else p.val + 1 :=
      val_move_pos p
    simp only [this]
    by_cases h0 : p.val = 0
    · simp [h0]
    · by_cases h1 : p.val = x.length + 1
      · simp [h1]
      · have h2 : p.val - 1 < x.length := by omega
        have h3 : p.val - 1 + 1 = p.val := by omega
        simp [h0, h1, h2, h3]
  | neg =>
    have : (moveInputPos p .neg).val = p.val - 1 := val_move_neg p
    simp only [this]
    by_cases h0 : p.val = 0
    · simp [h0]
    · by_cases h1 : p.val - 1 = 0
      · simp [h0, h1]
      · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, h1, false_implies,
          not_false_eq_true, forall_const, true_and]
        refine and_congr_right fun _ => ?_
        omega

private lemma cell_eq (hu : Enc Λ ℓ c u) (hc : Near ℓ c) (t : Fin k) (side : Bool) :
    Λ.cell ℓ u t side = cellAt c t side := by
  funext z
  by_cases hz : z < ℓ
  · exact hu.cell t side z hz
  · rw [Λ.cell_of_le _ _ _ (by omega), hc t side z (by omega)]

/- The words reached by an action are the words of the configuration it leads to. -/
private lemma enc_apply_iff (hu : Enc Λ ℓ c u) (hc : Near ℓ c) (hnb : nb.length ≤ ℓ)
    (hn : natOf nb = x.length) (a : Action k Bool Q) :
    Enc Λ ℓ (a.apply c) v ↔ ∃ lf', Λ.hdr v = some (a.state, lf',
        outNext (outClass c.output) a.output) ∧
      (∀ t, TapeOk t (a.workTapes t).1 (a.workTapes t).2 (Λ.cols k ℓ u v nb)) ∧
      InputOk (decide (c.inputPos.val = 0)) lf' a.inputTape (Λ.cols k ℓ u v nb) := by
  have hout : outClass (a.apply c).output = outNext (outClass c.output) a.output :=
    outClass_append _ _
  have hpos : (a.apply c).inputPos = moveInputPos c.inputPos a.inputTape := rfl
  constructor
  · intro h
    refine ⟨decide ((a.apply c).inputPos.val = 0), by rw [h.hdr, hout]; rfl, fun t => ?_, ?_⟩
    · rw [tapeOk_iff]
      intro side z hz
      rw [h.cell t side z hz, cellAt_apply, cell_eq hu hc, cell_eq hu hc]
    · rw [inputOk_iff hu hnb hn, h.num, hpos]
      exact ⟨rfl, rfl⟩
  · rintro ⟨lf', h1, h2, h3⟩
    rw [inputOk_iff hu hnb hn] at h3
    refine ⟨?_, by rw [hpos]; exact h3.2, fun t side z hz => ?_⟩
    · rw [h1, h3.1, hout, hpos]
      rfl
    · have := (tapeOk_iff Λ t _ _).mp (h2 t) side z hz
      rw [this, cellAt_apply, cell_eq hu hc, cell_eq hu hc]

private lemma first_column (hu : Enc Λ ℓ c u) (hℓ : 0 < ℓ) :
    (fun t => (Λ.cols k ℓ u v nb)[0]?.elim none (cellU t true)) = c.workTapeSymbols := by
  funext t
  rw [cellU_cols, hu.cell t true 0 hℓ]
  simp [cellAt, Cfg.workTapeSymbols]

/- **Soundness of the rule for steps.** -/
private theorem exists_step_of_stepOk (hu : Enc Λ ℓ c u) (hc : Near ℓ c) (hℓ : 0 < ℓ)
    (hnb : nb.length ≤ ℓ) (hn : natOf nb = x.length)
    (h : StepOk ntm (Λ.hdr u) (Λ.hdr v) c.inputSymbol (Λ.cols k ℓ u v nb))
    (hv : Λ.hdr v ≠ none) : ∃ c', ntm.Step c c' ∧ Enc Λ ℓ c' v := by
  obtain ⟨⟨s', lf', o'⟩, hv'⟩ := Option.ne_none_iff_exists'.mp hv
  rw [hu.hdr, hv'] at h
  obtain ⟨q, a, hq, hTr, h1, h2, h3, h4⟩ := h
  rw [first_column hu hℓ] at hTr
  refine ⟨a.apply c, ?_, (enc_apply_iff hu hc hnb hn a).mpr ⟨lf', ?_, h3, h4⟩⟩
  · unfold MultiTapeNTM.Step
    rw [hq]
    exact ⟨a, hTr, rfl⟩
  · rw [hv', h1, h2]

/- **Completeness of the rule for steps.** -/
private theorem stepOk_of_step (hu : Enc Λ ℓ c u) (hc : Near ℓ c) (hℓ : 0 < ℓ) (hnb : nb.length ≤ ℓ)
    (hn : natOf nb = x.length) {c' : Cfg k Bool Q x} (hr : ¬ c.Halted) (hs : ntm.Step c c')
    (hv : Enc Λ ℓ c' v) :
    StepOk ntm (Λ.hdr u) (Λ.hdr v) c.inputSymbol (Λ.cols k ℓ u v nb) := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hr
  unfold MultiTapeNTM.Step at hs
  rw [hq] at hs
  obtain ⟨a, hTr, rfl⟩ := hs
  obtain ⟨lf', h1, h2, h3⟩ := (enc_apply_iff hu hc hnb hn a).mp hv
  rw [h1, hu.hdr]
  refine ⟨q, a, hq, ?_, rfl, rfl, h2, h3⟩
  rw [first_column hu hℓ]
  exact hTr

end Machine

/-! ### The gates of the first level -/

/-- The gate that has the value `p₁` when the input letter with index `i` is `true` and the value
`p₀` when it is `false`: a constant if `p₁ = p₀`, and otherwise the disjunction of the single gate
`i` or the negation of gate `i`. -/
def litGate {n : ℕ} (p₁ p₀ : Bool) (i : ℕ) : ACGate n :=
  match p₁, p₀ with
  | true, true => .const true
  | false, false => .const false
  | true, false => .orGate [i]
  | false, true => .notGate i

open Classical in
/-- **The gates of the first level.** The gate for two words `u` and `v` of configurations with `ℓ`
columns that tells whether `v` is reached from `u` in one step, as a function of the letter under
the input head; `n` is the input length and `nb` its binary form. If the header of `u` says that the
input head is not at its left boundary position, and the number `i` in the position track of `u` is
less than the input length, the value of the gate is the truth value of the rule `StepOk` for the
input symbol `b` when the input letter with index `i` is `b`. Otherwise the gate is the constant
with the truth value of `StepOk` for a blank input symbol. -/
noncomputable def baseGate (ntm : MultiTapeNTM k Bool Q) (Λ : Layout Q ntm.q₀) (n ℓ : ℕ)
    (nb u v : List Bool) : ACGate n :=
  if (∃ s o, Λ.hdr u = some (s, false, o)) ∧
      numU (Λ.cols k ℓ u v nb) < numN (Λ.cols k ℓ u v nb) then
    litGate (decide (StepOk ntm (Λ.hdr u) (Λ.hdr v) (some true) (Λ.cols k ℓ u v nb)))
      (decide (StepOk ntm (Λ.hdr u) (Λ.hdr v) (some false) (Λ.cols k ℓ u v nb)))
      (numU (Λ.cols k ℓ u v nb))
  else .const (decide (StepOk ntm (Λ.hdr u) (Λ.hdr v) none (Λ.cols k ℓ u v nb)))

section Accept

variable {ntm : MultiTapeNTM k Bool Q} {x : List Bool} {Λ : Layout Q ntm.q₀} {ℓ : ℕ}
  {nb : List Bool}

/-- If the word `nb` has at most `ℓ` letters and writes the number `n` in binary, least significant
bit first, then every gate `baseGate ntm Λ n ℓ nb u v` is a constant, the disjunction of a single
gate `i < n` or the negation of a gate `i < n`, as the circuits for reachability require of their
first level (`BaseOk`). -/
lemma baseOk_baseGate {n : ℕ} (hnb : nb.length ≤ ℓ) (hn : natOf nb = n) (w : ℕ) :
    BaseOk n w (baseGate ntm Λ n ℓ nb) := by
  intro u v _ _
  unfold baseGate
  split_ifs with h
  · have hi := h.2
    rw [numN_cols Λ hnb, hn] at hi
    unfold litGate
    split
    · exact .inl ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · exact .inr (.inl ⟨_, hi, rfl⟩)
    · exact .inr (.inr ⟨_, hi, rfl⟩)
  · exact .inl ⟨_, rfl⟩

private lemma litVal_litGate {n : ℕ} (a : Fin n → Bool) (p₁ p₀ : Bool) {i : ℕ} (hi : i < n) :
    litVal a (litGate p₁ p₀ i) = if a ⟨i, hi⟩ then p₁ else p₀ := by
  cases p₁ <;> cases p₀ <;> simp [litGate, litVal, hi]

/-- The assignment of the inputs of a circuit by an input word `x`: input `i` gets the letter of `x`
with index `i`. -/
def assign (x : List Bool) : Fin x.length → Bool := fun i => x.getD (i : ℕ) false

/-- The relation on words that the gates of the first level define on the input word `x`: the gate
`baseGate` for `u` and `v`, with the input length `|x|` and the word `nb` as its binary form, has
the value `true` on `x`. -/
def Edge (ntm : MultiTapeNTM k Bool Q) (Λ : Layout Q ntm.q₀) (ℓ : ℕ) (nb x : List Bool)
    (u v : List Bool) : Prop := litVal (assign x) (baseGate ntm Λ x.length ℓ nb u v) = true

private lemma edge_iff_of_enc {c : Cfg k Bool Q x} {u v : List Bool} (hu : Enc Λ ℓ c u)
    (hnb : nb.length ≤ ℓ) (hn : natOf nb = x.length) : Edge ntm Λ ℓ nb x u v ↔
      StepOk ntm (Λ.hdr u) (Λ.hdr v) c.inputSymbol (Λ.cols k ℓ u v nb) := by
  have hU := numU_cols Λ (k := k) (ℓ := ℓ) (u := u) (v := v) (nb := nb)
  have hN := numN_cols Λ (k := k) (ℓ := ℓ) (u := u) (v := v) hnb
  rw [hu.num] at hU
  rw [hn] at hN
  have hlt := c.inputPos.isLt
  have hhdr : (∃ s o, Λ.hdr u = some (s, false, o)) ↔ c.inputPos.val ≠ 0 := by
    rw [hu.hdr]
    simp
  have hsym := inputSymbol_eq_inputAt c
  unfold Edge baseGate
  rw [hhdr, hU, hN]
  by_cases h : c.inputPos.val ≠ 0 ∧ c.inputPos.val - 1 < x.length
  · rw [ite_eq_left h, litVal_litGate _ _ _ h.2]
    have h1 : c.inputSymbol = some (assign x ⟨c.inputPos.val - 1, h.2⟩) := by
      rw [hsym, inputAt_eq (i := c.inputPos.val - 1) (by omega), List.getElem?_eq_getElem h.2]
      simp [assign, List.getD, List.getElem?_eq_getElem h.2]
    rw [h1]
    cases assign x ⟨c.inputPos.val - 1, h.2⟩ <;> simp
  · rw [ite_eq_right h]
    have h1 : c.inputSymbol = none := by
      rw [hsym, inputAt_eq_none]
      omega
    rw [h1]
    simp [litVal]

/-- If `w` is at least the number of letters of a header, the word of `w` letters `true`, which
marks acceptance, is related to itself by the relation `Edge` that the gates of the first level
define on an input word. -/
lemma edge_loop {w : ℕ} (hw : Λ.h₀ ≤ w) :
    Edge ntm Λ ℓ nb x (List.replicate w true) (List.replicate w true) := by
  have h := hdr_ones Λ hw
  unfold Edge baseGate
  rw [h, ite_eq_right (by simp)]
  exact @decide_eq_true _ (Classical.propDecidable _) trivial

/- Configurations reached in space `S` are blank far from the heads. -/
private lemma near_last {S : ℕ} (hS : 2 * S < ℓ) (p : ntm.ComputationPath x) (hp : p.space ≤ S) :
    Near ℓ p.last := by
  have hfit := p.storage_fitsIn
  have hle : ∀ t, p.spaceUsedByTape t ≤ S := fun t =>
    (Finset.single_le_sum (f := fun t => p.spaceUsedByTape t) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ t)).trans hp
  have hpos : ∀ t, (p.last.workTapePos t).natAbs ≤ S := fun t => (hfit.pos_le t).trans (hle t)
  have hcell : ∀ t z, p.last.workTapes t z ≠ none → z.natAbs ≤ S := fun t z h =>
    (hfit.cell_le t z h).trans (hle t)
  intro t side z hz
  by_contra h
  have h1 := hpos t
  cases side with
  | false =>
    have h2 := hcell t _ h
    omega
  | true =>
    have h2 := hcell t _ h
    omega

/-- **Acceptance is reachability of words.** Let all computation paths of the nondeterministic
machine `ntm` on the input word `x` visit at most `S` work-tape cells, let `2 * S < ℓ`, let `nb` be
a word of at most `ℓ` letters that writes the length of `x` in binary, least significant bit first,
and let `w` be the length of the words of configurations with `ℓ` columns in the layout `Λ`. Some
computation path of `ntm` on `x` ends in a halted configuration with the output `[true]` exactly
when the word of `w` letters `true` can be reached from the word of `w` letters `false` in finitely
many steps, through words of `w` bits, of the relation `Edge` that the gates of the first level
define on `x`. -/
theorem accepts_iff {S : ℕ} (hspace : ∀ p : ntm.ComputationPath x, p.space ≤ S) (hS : 2 * S < ℓ)
    (hnb : nb.length ≤ ℓ) (hn : natOf nb = x.length) {w : ℕ} (hw : w = Λ.width k ℓ) :
    (∃ p : ntm.ComputationPath x, p.last.Halted ∧ p.last.output = [true]) ↔
      Relation.ReflTransGen (onWords w (Edge ntm Λ ℓ nb x))
        ⟨List.replicate w false, List.length_replicate⟩
        ⟨List.replicate w true, List.length_replicate⟩ := by
  subst hw
  have hh₀ : Λ.h₀ ≤ Λ.width k ℓ := Nat.le_add_right _ _
  have hidx : ∀ c : Cfg k Bool Q x, c.inputPos.val - 1 < 2 ^ ℓ := by
    intro c
    have h1 := natOf_lt nb
    have h2 : 2 ^ nb.length ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) hnb
    have := c.inputPos.isLt
    omega
  constructor
  · rintro ⟨p, hhalt, hout⟩
    have key : ∀ p : ntm.RunPath x, p.head = ntm.initCfg x →
        ∃ u : List.Vector Bool (Λ.width k ℓ), Enc Λ ℓ p.last u.1 ∧
          Relation.ReflTransGen (onWords _ (Edge ntm Λ ℓ nb x))
            ⟨List.replicate _ false, List.length_replicate⟩ u := by
      intro p
      induction p using RelSeries.inductionOn' with
      | singleton c =>
        intro h
        refine ⟨⟨List.replicate _ false, List.length_replicate⟩, ?_, .refl⟩
        have h' : c = ntm.initCfg x := h
        rw [RelSeries.last_singleton, h']
        exact enc_init Λ
      | snoc p c hc ih =>
        intro h
        rw [RelSeries.head_snoc] at h
        obtain ⟨u, hu, hr⟩ := ih h
        rw [RelSeries.last_snoc]
        by_cases hhalted : p.last.Halted
        · have : c = p.last := (MultiTapeNTM.step_of_halt hhalted).mp hc
          rw [this]
          exact ⟨u, hu, hr⟩
        · obtain ⟨v, hv, hcv⟩ := exists_enc Λ (ℓ := ℓ) c (hidx c)
          refine ⟨⟨v, hv⟩, hcv, hr.tail ?_⟩
          have hnear := near_last hS ⟨p, h⟩ (hspace _)
          exact (edge_iff_of_enc hu hnb hn).mpr
            (stepOk_of_step hu hnear (by omega) hnb hn hhalted hc hcv)
    obtain ⟨u, hu, hr⟩ := key p.toRunPath p.head_eq
    refine hr.tail ((edge_iff_of_enc hu hnb hn).mpr ?_)
    rw [hdr_ones Λ hh₀, hu.hdr]
    exact ⟨hhalt, outClass_eq_one.mpr hout⟩
  · intro h
    have key : ∀ v : List.Vector Bool (Λ.width k ℓ),
        Relation.ReflTransGen (onWords _ (Edge ntm Λ ℓ nb x))
          ⟨List.replicate _ false, List.length_replicate⟩ v →
        (∃ p : ntm.ComputationPath x, p.last.Halted ∧ p.last.output = [true]) ∨
          ∃ p : ntm.ComputationPath x, Enc Λ ℓ p.last v.1 := by
      intro v hv
      induction hv with
      | refl => exact .inr ⟨⟨RelSeries.singleton _ (ntm.initCfg x), rfl⟩, enc_init Λ⟩
      | tail _ he ih =>
        rcases ih with ih | ⟨p, hp⟩
        · exact .inl ih
        · rename_i u v _
          have h1 := (edge_iff_of_enc hp hnb hn).mp he
          by_cases hv : Λ.hdr v.1 = none
          · rw [hv, hp.hdr] at h1
            exact .inl ⟨p, h1.1, outClass_eq_one.mp h1.2⟩
          · obtain ⟨c', hs, hc'⟩ := exists_step_of_stepOk hp (near_last hS p (hspace p)) (by omega)
              hnb hn h1 hv
            refine .inr ⟨⟨p.toRunPath.snoc c' hs, by rw [RelSeries.head_snoc]; exact p.head_eq⟩, ?_⟩
            change Enc Λ ℓ (p.toRunPath.snoc c' hs).last v.1
            rw [RelSeries.last_snoc]
            exact hc'
    rcases key _ h with h | ⟨p, hp⟩
    · exact h
    · have h1 := hp.hdr
      rw [hdr_ones Λ hh₀] at h1
      exact absurd h1 (by simp)

end Accept

end Cslib.Complexity.ConfigurationWords
