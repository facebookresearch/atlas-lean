/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.TQBF.WireCodes

/-!
# The step circuit of a multi-tape code

For a code `c` of CSLib's multi-tape model (`Cslib.Turing.MultiTapeTM.Code`), an input `x`, a
state bound `N` and a window radius `R` (bundled as `Prm`), this file defines a ranked circuit
(`Prm.circ`) with output gates (`Prm.outG`) on blocks of `bitW` bits. A block encodes a
configuration of the code's evaluator whose state is below `N` and whose work tapes are blank
outside the window of offsets `-R, …, R` around their heads (`Prm.enc`, in
`CSLibExt.Complexity.TQBF.StepCircuitCorrect`): one bit per state, one per input-head position,
two per window cell (nonblank, value) and two for the output (written, first bit true).

The internal wires compute the input symbol, which table entries fire (`Nm.sit`: the first entry
whose key matches the state and the symbols read), the signals of the resulting action, the head
cells after writing, and the moved input head and windows.
-/

@[expose] public section

namespace Cslib.Complexity.TQBF.Machine

open Cslib.Turing.MultiTapeTM

/-- **Parameters of the step circuit.** A number $k$ of work tapes, a code $c$ for machines with
$k$ work tapes, an input $x$, a state bound $N$ and a window radius $R$. -/
structure Prm where
  /-- The number of work tapes. -/
  tapes : ℕ
  /-- The code. -/
  code : Code tapes
  /-- The input. -/
  input : List Bool
  /-- The state bound. -/
  states : ℕ
  /-- The window radius. -/
  radius : ℕ

/-- **Signals of an action.** For an action $a$: the input head moves left (coded move $0$) or right
(a coded move other than $0, 1$); work head $i$ moves left or right; work tape $i$ writes $w$;
work tape $i$ writes something; the action outputs the bit $b$. -/
def sigB {k : ℕ} : Sig k → CodeAction k → Bool
  | .inL, a => decide (a.inputMove = 0)
  | .inR, a => decide (a.inputMove ≠ 0 ∧ a.inputMove ≠ 1)
  | .tL i, a => decide ((a.work i).2 = 0)
  | .tR i, a => decide ((a.work i).2 ≠ 0 ∧ (a.work i).2 ≠ 1)
  | .wr i w, a => decide ((a.work i).1 = some w)
  | .wrAny i, a => decide ((a.work i).1 ≠ none)
  | .out b, a => decide (a.out = some b)

theorem sigB_halt {k : ℕ} (s : Sig k) : sigB s CodeAction.halt = false := by
  cases s <;> simp [sigB, CodeAction.halt]

namespace Prm

variable (P : Prm)

/-- The number of table entries, $E = |\mathrm{table}(c)|$. -/
abbrev entries : ℕ := P.code.table.length

/-- The number of input-head positions, $|x| + 2$. -/
abbrev positions : ℕ := P.input.length + 2

/-- The window size, $D = 2R + 1$. -/
abbrev window : ℕ := 2 * P.radius + 1

/-- The bits of a block, $\mathrm{Bit}(N, m, k, D)$. -/
abbrev BlockBit : Type := Bit P.states P.positions P.tapes P.window

/-- The internal wires, $\mathrm{Nm}(E, m, k, D)$. -/
abbrev Nm' : Type := Nm P.entries P.positions P.tapes P.window

/-- The number of bit positions of a block, $W = \mathrm{bitW}(N, m, k, D) = N + m + 2 + 2kD$.
-/
abbrev width : ℕ := bitW P.states P.positions P.tapes P.window

/-- The number of internal wire codes, $G = \mathrm{nmG}(E, m, k, D)$. -/
abbrev codes : ℕ := nmG P.entries P.positions P.tapes P.window

/-- The wires of the step circuit, $\mathrm{Fin}(W) \oplus \mathrm{Nm}(E, m, k, D)$: block
positions and internal wires. -/
abbrev Wire : Type := Fin P.width ⊕ P.Nm'

/-- **The head cell of the window.** Window cell $R$, at offset $0$ from the head. -/
def head : Fin P.window := ⟨P.radius, show P.radius < 2 * P.radius + 1 by omega⟩

/-- **A literal on a block bit.** The literal $(\mathrm{idx}(b), \mathrm{pol})$. -/
def bitL (b : P.BlockBit) (pol : Bool) : P.Wire × Bool := (Sum.inl b.idx, pol)

/-- **A literal on an internal wire.** The literal $(a, \mathrm{pol})$. -/
def nmL (a : P.Nm') (pol : Bool) : P.Wire × Bool := (Sum.inr a, pol)

/-- **Literals reading a head symbol.** For tape $i$: the head cell is blank (no symbol), or is
nonblank with value $b$ (symbol $b$). -/
def readLits (i : Fin P.tapes) : Option Bool → List (P.Wire × Bool)
  | none => [P.bitL (.cell i P.head false) false]
  | some b => [P.bitL (.cell i P.head false) true, P.bitL (.cell i P.head true) b]

/-- **A literal on a cell after writing.** Bit $b$ of window cell $v$ of tape $i$ after the write:
the wire $\mathrm{hc}(i, b)$ for the head cell $v = R$, the block bit $\mathrm{cell}(i, v, b)$
otherwise. -/
def oldL (i : Fin P.tapes) (v : Fin P.window) (b : Bool) : P.Wire × Bool :=
  if (v : ℕ) = P.radius then P.nmL (.hc i b) true else P.bitL (.cell i v b) true

/-- **Effective table entries.** Entry $t$ is effective when no earlier entry has the same key. -/
def Effective (t : Fin P.entries) : Prop := ∀ t' : Fin P.entries, t' < t → (P.code.table[t']).1 ≠
    (P.code.table[t]).1

open Classical in
/-- **Gates of the step circuit.**
* $\mathrm{inS}(a)$: OR of the input-head bits $p$ with input symbol $a$ at $p$.
* $\mathrm{sit}(t)$: if entry $t$ is effective and its key state $q$ is below $N$, the AND of the
  state bit $q$, the input-symbol wire of its key and the literals reading its key's work symbols;
  constant false otherwise.
* $\mathrm{sig}(s)$: OR of the wires $\mathrm{sit}(t)$ of the entries whose action has signal $s$.
* $\mathrm{keep}(i, b)$: AND of "tape $i$ writes nothing" and bit $b$ of the head cell of tape $i$.
* $\mathrm{hc}(i, \mathrm{false})$: OR of "writes $0$", "writes $1$",
  $\mathrm{keep}(i, \mathrm{false})$;
  $\mathrm{hc}(i, \mathrm{true})$: OR of "writes $1$", $\mathrm{keep}(i, \mathrm{true})$.
* $\mathrm{aL}(p)$, $\mathrm{aR}(p)$, $\mathrm{aS}(p)$: AND of the input head being at $p$ with
  "moves left", "moves right", "moves neither".
* $\mathrm{cL}(i, u, b)$: AND of "head $i$ moves left" and bit $b$ of cell $u - 1$ after writing
  (false for $u = 0$); $\mathrm{cR}(i, u, b)$: AND of "moves right" and cell $u + 1$ (false for
  $u = 2R$); $\mathrm{cS}(i, u, b)$: AND of "moves neither" and cell $u$.
* $\mathrm{oK}$: AND of the two output bits; $\mathrm{oN}$: AND of "no output written" and "outputs
  true". -/
noncomputable def gate : P.Nm' → Gate P.Wire
  | .inS a => (false, ((List.finRange P.positions).filter
      fun p : Fin P.positions => Code.Config.inputSym P.input (p : ℕ) = a).map fun p => P.bitL (.ip
          p) true)
  | .sit t =>
    if h : (P.code.table[t]).1.1 < P.states ∧ P.Effective t then
      (true, [P.bitL (.st ⟨_, h.1⟩) true, P.nmL (.inS (P.code.table[t]).1.2.1) true] ++
        (List.finRange P.tapes).flatMap fun i => P.readLits i ((P.code.table[t]).1.2.2 i))
    else (false, [])
  | .sig s => (false, ((List.finRange P.entries).filter fun t => sigB s (P.code.table[t]).2).map
      fun t => P.nmL (.sit t) true)
  | .keep i b => (true, [P.nmL (.sig (.wrAny i)) false, P.bitL (.cell i P.head b) true])
  | .hc i false => (false, [P.nmL (.sig (.wr i (some false))) true,
      P.nmL (.sig (.wr i (some true))) true, P.nmL (.keep i false) true])
  | .hc i true => (false, [P.nmL (.sig (.wr i (some true))) true, P.nmL (.keep i true) true])
  | .aL p => (true, [P.nmL (.sig .inL) true, P.bitL (.ip p) true])
  | .aR p => (true, [P.nmL (.sig .inR) true, P.bitL (.ip p) true])
  | .aS p => (true, [P.nmL (.sig .inL) false, P.nmL (.sig .inR) false, P.bitL (.ip p) true])
  | .cL i u b =>
    if hu : (u : ℕ) = 0 then (false, [])
    else (true, [P.nmL (.sig (.tL i)) true, P.oldL i ⟨u - 1, by have := u.isLt; omega⟩ b])
  | .cR i u b =>
    if hu : (u : ℕ) + 1 = P.window then (false, [])
    else (true, [P.nmL (.sig (.tR i)) true, P.oldL i ⟨u + 1, by have := u.isLt; omega⟩ b])
  | .cS i u b => (true, [P.nmL (.sig (.tL i)) false, P.nmL (.sig (.tR i)) false, P.oldL i u b])
  | .oK => (true, [P.bitL .ow true, P.bitL .ov true])
  | .oN => (true, [P.bitL .ow false, P.nmL (.sig (.out true)) true])

/-- **Ranks of the internal wires.** $\mathrm{inS}, \mathrm{oK} \mapsto 0$, $\mathrm{sit} \mapsto
1$, $\mathrm{sig} \mapsto 2$, $\mathrm{keep}, \mathrm{aL}, \mathrm{aR}, \mathrm{aS}, \mathrm{oN}
\mapsto 3$, $\mathrm{hc} \mapsto 4$, $\mathrm{cL}, \mathrm{cR}, \mathrm{cS} \mapsto 5$. -/
def rank : P.Nm' → ℕ
  | .inS _ => 0
  | .sit _ => 1
  | .sig _ => 2
  | .keep _ _ => 3
  | .hc _ _ => 4
  | .aL _ => 3
  | .aR _ => 3
  | .aS _ => 3
  | .cL _ _ _ => 5
  | .cR _ _ _ => 5
  | .cS _ _ _ => 5
  | .oK => 0
  | .oN => 3

private theorem oldL_inr {i : Fin P.tapes} {v : Fin P.window} {b : Bool} {a : P.Nm'}
    (h : (P.oldL i v b).1 = Sum.inr a) : a = .hc i b := by
  unfold oldL at h
  split at h
  · simpa [nmL] using h.symm
  · simp [bitL] at h

private theorem readLits_inr {i : Fin P.tapes} {w : Option Bool} {l : P.Wire × Bool}
    (hl : l ∈ P.readLits i w) {a : P.Nm'} (h : l.1 = Sum.inr a) : False := by
  cases w with
  | none =>
    simp only [readLits, List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl
    simp [bitL] at h
  | some b =>
    simp only [readLits, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp [bitL] at h

theorem rank_lt (a : P.Nm') (l : P.Wire × Bool) (hl : l ∈ (P.gate a).2) (b : P.Nm')
    (hb : l.1 = Sum.inr b) : P.rank b < P.rank a := by
  rcases l with ⟨w, pol⟩
  simp only at hb
  subst hb
  cases a with
  | inS a' =>
    simp [gate, bitL] at hl
  | sit t =>
    simp only [gate] at hl
    split at hl
    · simp only [List.mem_append, List.mem_flatMap] at hl
      rcases hl with h | ⟨i, -, h⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · simp [bitL] at h
        · simp only [nmL, Prod.mk.injEq, Sum.inr.injEq] at h
          rw [h.1]
          simp [rank]
      · exact (P.readLits_inr h rfl).elim
    · simp at hl
  | sig s =>
    simp only [gate, List.mem_map, List.mem_filter] at hl
    obtain ⟨t, -, h⟩ := hl
    simp only [nmL, Prod.mk.injEq, Sum.inr.injEq] at h
    rw [← h.1]
    simp [rank]
  | keep i b' =>
    simp only [gate, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with h | h <;> simp only [nmL, bitL, Prod.mk.injEq, Sum.inr.injEq,
      reduceCtorEq, false_and] at h
    rw [h.1]
    simp [rank]
  | hc i b' =>
    have key : ∀ a' : P.Nm', P.rank a' < 4 → P.rank a' < P.rank (.hc i b') := fun a' h => by
      simpa [rank] using h
    apply key
    cases b'
    · simp only [gate, List.mem_cons, List.not_mem_nil, or_false, nmL, Prod.mk.injEq,
        Sum.inr.injEq] at hl
      rcases hl with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [rank]
    · simp only [gate, List.mem_cons, List.not_mem_nil, or_false, nmL, Prod.mk.injEq,
        Sum.inr.injEq] at hl
      rcases hl with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [rank]
  | aL p =>
    simp only [gate, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with h | h <;> simp only [nmL, bitL, Prod.mk.injEq, Sum.inr.injEq,
      reduceCtorEq, false_and] at h
    rw [h.1]
    simp [rank]
  | aR p =>
    simp only [gate, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with h | h <;> simp only [nmL, bitL, Prod.mk.injEq, Sum.inr.injEq,
      reduceCtorEq, false_and] at h
    rw [h.1]
    simp [rank]
  | aS p =>
    simp only [gate, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with h | h | h <;> simp only [nmL, bitL, Prod.mk.injEq, Sum.inr.injEq,
      reduceCtorEq, false_and] at h <;> rw [h.1] <;> simp [rank]
  | cL i u b' =>
    simp only [gate] at hl
    split at hl
    · simp at hl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with h | h
      · simp only [nmL, Prod.mk.injEq, Sum.inr.injEq] at h
        rw [h.1]
        simp [rank]
      · rw [P.oldL_inr (congrArg Prod.fst h).symm]
        simp [rank]
  | cR i u b' =>
    simp only [gate] at hl
    split at hl
    · simp at hl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with h | h
      · simp only [nmL, Prod.mk.injEq, Sum.inr.injEq] at h
        rw [h.1]
        simp [rank]
      · rw [P.oldL_inr (congrArg Prod.fst h).symm]
        simp [rank]
  | cS i u b' =>
    simp only [gate, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with h | h | h
    · simp only [nmL, Prod.mk.injEq, Sum.inr.injEq] at h
      rw [h.1]
      simp [rank]
    · simp only [nmL, Prod.mk.injEq, Sum.inr.injEq] at h
      rw [h.1]
      simp [rank]
    · rw [P.oldL_inr (congrArg Prod.fst h).symm]
      simp [rank]
  | oK => simp [gate, bitL] at hl
  | oN =>
    simp only [gate, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with h | h <;> simp only [nmL, bitL, Prod.mk.injEq, Sum.inr.injEq,
      reduceCtorEq, false_and] at h
    rw [h.1]
    simp [rank]

/-- **The step circuit.** The ranked circuit with input wires the block positions, internal wires
`Nm'`, gates `gate` and ranks `rank`. -/
noncomputable def circ : Circuit (Fin P.width) P.Nm' where
  gate := P.gate
  rank := P.rank
  rank_lt := P.rank_lt

/-- **Output gates on bits.**
* State bit $q$: OR of the wires $\mathrm{sit}(t)$ of the entries whose action goes to state $q$.
* Input-head bit $p$: OR of $\mathrm{aL}(q)$, $\mathrm{aR}(q)$, $\mathrm{aS}(q)$ over the positions
  $q$ that a left move, a right move, no move take to $p$.
* Cell bit $(i, u, b)$: OR of $\mathrm{cL}(i, u, b)$, $\mathrm{cR}(i, u, b)$,
  $\mathrm{cS}(i, u, b)$.
* Output written: OR of "written before", "outputs $0$", "outputs $1$"; first output bit true: OR
  of $\mathrm{oK}$ and $\mathrm{oN}$. -/
noncomputable def outGate : P.BlockBit → Gate P.Wire
  | .st q => (false, ((List.finRange P.entries).filter
      fun t => decide ((P.code.table[t]).2.next = some (q : ℕ))).map fun t => P.nmL (.sit t) true)
  | .ip p => (false, (List.finRange P.positions).flatMap fun q : Fin P.positions =>
      (if Code.Config.moveInput P.input.length (q : ℕ) 0 = (p : ℕ) then [P.nmL (.aL q) true]
        else []) ++
      (if Code.Config.moveInput P.input.length (q : ℕ) 2 = (p : ℕ) then [P.nmL (.aR q) true]
        else []) ++
      (if (q : ℕ) = (p : ℕ) then [P.nmL (.aS q) true] else []))
  | .cell i u b => (false, [P.nmL (.cL i u b) true, P.nmL (.cR i u b) true,
      P.nmL (.cS i u b) true])
  | .ow => (false, [P.bitL .ow true, P.nmL (.sig (.out false)) true,
      P.nmL (.sig (.out true)) true])
  | .ov => (false, [P.nmL .oK true, P.nmL .oN true])

open Classical in
/-- **Output gates on block positions.** The output gate of the bit at position $j$, if some bit
sits at $j$, and constant false otherwise. -/
noncomputable def outG (j : Fin P.width) : Gate P.Wire :=
  if h : ∃ b : P.BlockBit, b.idx = j then P.outGate h.choose else (false, [])

end Prm

end Cslib.Complexity.TQBF.Machine
