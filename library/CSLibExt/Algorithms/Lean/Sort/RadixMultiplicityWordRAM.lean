/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Sort.RunLengthMultiplicityEncoding
public import CSLibExt.Computability.Machines.WordRAM
public import Mathlib.Data.Nat.Log
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Radix sorting with multiplicity extraction on the word RAM

For every `κ` one word-RAM program turns a list of `n` natural numbers below `(n + 2) ^ κ` into its
run-length multiplicity encoding in `O(n + 1)` instructions, at every word size at least a constant
times `log₂ (n + 2)` and in every memory of at least a constant times `n + 1` cells. The constants
depend on `κ`.

The program runs `κ` passes of counting sort in base `n + 2`, least significant digit first, and
then scans the sorted keys once. Its passes compute exactly `countingSort`, so that
`radixSort_correct` gives the order of the keys, and `runLengthMultiplicityEncoding_eq_iff`
identifies the pairs that the scan writes. The program is first executed on natural numbers; an
execution without overflow, negative differences and address errors is then transferred to words.

## Main results

* `exists_program_runLengthMultiplicityEncoding`: the program, with its running time.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*, 3rd ed.
  (§§8.2–8.3)][cormen2009clrs3] (not read; unverified), for counting sort and radix sort.
* D. E. Knuth, *The Art of Computer Programming, Volume 3: Sorting and Searching*, 2nd ed.,
  Addison-Wesley, 1998, §5.2.5 (not read; unverified), for radix sort.
-/

public section

namespace Cslib.Algorithms.Lean.WordRAM

open Cslib.Computability.Machines.WordRAM TimeM

/-! ### Execution on natural numbers

A machine whose registers and cells hold natural numbers mirrors the word RAM as long as no
result reaches `M = 2 ^ w`, no difference is negative and no address reaches `S`. -/

/-- A word-RAM state whose registers and cells hold natural numbers. -/
private structure NState where
  pc : ℕ
  reg : ℕ → ℕ
  mem : ℕ → ℕ

/-- The value of an operation on natural numbers; zero for the operations not used here. -/
private def natEval : Op → ℕ → ℕ → ℕ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .eq, a, b => if a = b then 1 else 0
  | .lt, a, b => if a < b then 1 else 0
  | _, _, _ => 0

/-- Conditions under which `natEval` agrees with the operation on words when `M = 2 ^ w`, `1 < M`
and both arguments are below `M`; false for the operations not used here. -/
private def Fits (M : ℕ) : Op → ℕ → ℕ → Prop
  | .add, a, b => a + b < M
  | .sub, a, b => b ≤ a
  | .mul, a, b => a * b < M
  | .div, _, _ | .mod, _, _ | .eq, _, _ | .lt, _, _ => True
  | _, _, _ => False

/-- One instruction on natural numbers. -/
private def exec : Instruction → NState → NState
  | .literal d v, s => ⟨s.pc + 1, Function.update s.reg d v, s.mem⟩
  | .compute d op a b, s =>
    ⟨s.pc + 1, Function.update s.reg d (natEval op (s.reg a) (s.reg b)), s.mem⟩
  | .load d a, s => ⟨s.pc + 1, Function.update s.reg d (s.mem (s.reg a)), s.mem⟩
  | .store a r, s => ⟨s.pc + 1, s.reg, Function.update s.mem (s.reg a) (s.reg r)⟩
  | .branch c z nz, s => ⟨if s.reg c = 0 then z else nz, s.reg, s.mem⟩

/-- The instruction writes no literal and no result outside the numbers below `M`, in the sense of
`Fits`, and accesses only the first `S` cells. -/
private def Safe (M S : ℕ) : Instruction → NState → Prop
  | .literal _ v, _ => v < M
  | .compute _ op a b, s => Fits M op (s.reg a) (s.reg b)
  | .load _ a, s => s.reg a < S
  | .store a _, s => s.reg a < S
  | .branch _ _ _, _ => True

/-- Exactly `t` safe instructions of `P` lead from `s` to a state satisfying `Q`. -/
private def After (P : List Instruction) (M S : ℕ) : ℕ → NState → (NState → Prop) → Prop
  | 0, s, Q => Q s
  | t + 1, s, Q =>
    match P[s.pc]? with
    | none => False
    | some i => Safe M S i s ∧ After P M S t (exec i s) Q

private theorem after_succ {P : List Instruction} {M S t : ℕ} {s : NState} {Q : NState → Prop} :
    After P M S (t + 1) s Q ↔
      ∃ i, P[s.pc]? = some i ∧ Safe M S i s ∧ After P M S t (exec i s) Q := by
  rw [After]
  cases P[s.pc]? <;> simp

/-- Every register and every cell holds a number below `M`. -/
private def Bounded (M : ℕ) (s : NState) : Prop := (∀ r, s.reg r < M) ∧ ∀ a, s.mem a < M

/-- The word-RAM state with the given numbers as words. -/
private def toWords (w S : ℕ) (s : NState) : State w S :=
  ⟨s.pc, fun r => BitVec.ofNat w (s.reg r), fun a => BitVec.ofNat w (s.mem a)⟩

private theorem ofNat_update {w : ℕ} (f : ℕ → ℕ) (d v : ℕ) :
    (fun r => BitVec.ofNat w (Function.update f d v r)) =
      Function.update (fun r => BitVec.ofNat w (f r)) d (BitVec.ofNat w v) :=
  Function.comp_update (BitVec.ofNat w) f d v

private theorem ofNat_update_fin {w S : ℕ} (f : ℕ → ℕ) (d v : ℕ) (hd : d < S) :
    (fun a : Fin S => BitVec.ofNat w (Function.update f d v a)) =
      Function.update (fun a : Fin S => BitVec.ofNat w (f a)) ⟨d, hd⟩ (BitVec.ofNat w v) := by
  funext r
  by_cases h : r.val = d <;> simp [Function.update_apply, h, Fin.ext_iff]

private theorem eval_ofNat {w a b : ℕ} (hw : 1 < 2 ^ w) (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (op : Op) (h : Fits (2 ^ w) op a b) :
    op.eval (BitVec.ofNat w a) (BitVec.ofNat w b) = BitVec.ofNat w (natEval op a b) ∧
      natEval op a b < 2 ^ w := by
  cases op <;> simp only [Fits] at h <;> simp only [natEval, Op.eval_add, Op.eval_sub, Op.eval_mul,
    Op.eval_div, Op.eval_mod, Op.eval_eq, Op.eval_lt]
  · exact ⟨(BitVec.ofNat_add ..).symm, h⟩
  · refine ⟨?_, (Nat.sub_le a b).trans_lt ha⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le] <;>
      simp [BitVec.le_def, Nat.mod_eq_of_lt, ha, hb, h, (Nat.sub_le a b).trans_lt ha]
  · exact ⟨(BitVec.ofNat_mul ..).symm, h⟩
  · exact ⟨by simp [Nat.mod_eq_of_lt, ha, hb], (Nat.div_le_self a b).trans_lt ha⟩
  · exact ⟨by simp [Nat.mod_eq_of_lt, ha, hb], (Nat.mod_le a b).trans_lt ha⟩
  · have hiff : BitVec.ofNat w a = BitVec.ofNat w b ↔ a = b := by
      rw [← BitVec.toNat_inj]
      simp [Nat.mod_eq_of_lt, ha, hb]
    simp only [hiff]
    split
    · exact ⟨rfl, hw⟩
    · exact ⟨rfl, by omega⟩
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    split
    · exact ⟨rfl, hw⟩
    · exact ⟨rfl, by omega⟩

private theorem update_lt {M : ℕ} {f : ℕ → ℕ} (hf : ∀ r, f r < M) {d v : ℕ} (hv : v < M) (r : ℕ) :
    Function.update f d v r < M :=
  (Function.forall_update_iff f fun _ x => x < M).2 ⟨hv, fun r _ => hf r⟩ r

private theorem step_toWords {w S : ℕ} (hw : 1 < 2 ^ w) {i : Instruction} {s : NState}
    (hb : Bounded (2 ^ w) s) (hs : Safe (2 ^ w) S i s) :
    step i (toWords w S s) = some (toWords w S (exec i s)) ∧ Bounded (2 ^ w) (exec i s) := by
  obtain ⟨hr, hm⟩ := hb
  cases i with
  | literal d v =>
    exact ⟨by simp [step_literal, toWords, exec, ofNat_update], update_lt hr hs, hm⟩
  | compute d op a b =>
    obtain ⟨heq, hlt⟩ := eval_ofNat hw (hr a) (hr b) op hs
    exact ⟨by simp [step_compute, toWords, exec, ofNat_update, heq], update_lt hr hlt, hm⟩
  | load d a =>
    have ha : s.reg a < S := hs
    exact ⟨by simp [step_load, toWords, exec, ofNat_update, Nat.mod_eq_of_lt (hr a), ha],
      update_lt hr (hm _), hm⟩
  | store a r =>
    have ha : s.reg a < S := hs
    exact ⟨by simp [step_store, toWords, exec, ofNat_update_fin _ _ _ ha, Nat.mod_eq_of_lt (hr a),
      ha], hr, update_lt hm (hr _)⟩
  | branch c z nz =>
    have h0 : BitVec.ofNat w (s.reg c) = 0 ↔ s.reg c = 0 := by
      rw [← BitVec.toNat_inj]
      simp [Nat.mod_eq_of_lt (hr c)]
    refine ⟨?_, hr, hm⟩
    simp only [step_branch, toWords, exec, h0]

/-- Let `w` be a word width with `1 < 2 ^ w`, let `s` be a state whose values are below `2 ^ w` and
let `Q` be a condition that holds only for states with a position outside the program. Then `t` safe
steps from `s` to `Q` are an exact word-RAM execution. Its final state has values below `2 ^ w` and
satisfies `Q`. -/
private theorem After.runExact {P : List Instruction} {w S : ℕ} (hw : 1 < 2 ^ w)
    {Q : NState → Prop} (hQ : ∀ s, Q s → P.length ≤ s.pc) {t : ℕ} {s : NState}
    (hb : Bounded (2 ^ w) s) (h : After P (2 ^ w) S t s Q) :
    ∃ s', runExact P t (toWords w S s) = some (toWords w S s') ∧ Bounded (2 ^ w) s' ∧ Q s' := by
  induction t generalizing s with
  | zero =>
    have hpc : P.length ≤ (toWords w S s).pc := hQ s h
    exact ⟨s, by simp [runExact_zero, hpc], hb, h⟩
  | succ t ih =>
    obtain ⟨i, hi, hs, hrest⟩ := after_succ.mp h
    obtain ⟨hstep, hb'⟩ := step_toWords hw hb hs
    obtain ⟨s', hrun, hs'⟩ := ih hb' hrest
    refine ⟨s', ?_, hs'⟩
    have hi' : P[(toWords w S s).pc]? = some i := hi
    simp [runExact_succ, hi', hstep, hrun]

/-- At most `T` safe instructions of `P` lead from `s` to a state satisfying `Q`. -/
private def Within (P : List Instruction) (M S T : ℕ) (s : NState) (Q : NState → Prop) : Prop :=
  ∃ t ≤ T, After P M S t s Q

private theorem After.trans {P : List Instruction} {M S : ℕ} {Q R : NState → Prop} {t u : ℕ}
    {s : NState} (h : After P M S t s Q) (hQ : ∀ s', Q s' → ∃ v ≤ u, After P M S v s' R) :
    ∃ v ≤ t + u, After P M S v s R := by
  induction t generalizing s with
  | zero =>
    obtain ⟨v, hv, hR⟩ := hQ s h
    exact ⟨v, by omega, hR⟩
  | succ t ih =>
    obtain ⟨i, hi, hs, hrest⟩ := after_succ.mp h
    obtain ⟨v, hv, hR⟩ := ih hrest
    exact ⟨v + 1, by omega, after_succ.mpr ⟨i, hi, hs, hR⟩⟩

private theorem Within.trans {P : List Instruction} {M S : ℕ} {Q R : NState → Prop} {T U V : ℕ}
    {s : NState} (h : Within P M S T s Q) (hQ : ∀ s', Q s' → Within P M S U s' R)
    (hV : T + U ≤ V) : Within P M S V s R := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨v, hv, hR⟩ := h.trans hQ
  exact ⟨v, by omega, hR⟩

/-- A loop. If at most `a` instructions establish the invariant `I m`, at most `c` instructions take
`I (i + 1)` to `I i` for every `i < m`, and at most `b` instructions lead from `I 0` to `R`, then
`R` is reached within `T` instructions for every `T ≥ a + c * m + b`. -/
private theorem Within.loop {P : List Instruction} {M S a b c m T : ℕ} {I : ℕ → NState → Prop}
    {R : NState → Prop} {s : NState} (entry : Within P M S a s (I m))
    (body : ∀ i < m, ∀ s, I (i + 1) s → Within P M S c s (I i))
    (exit : ∀ s, I 0 s → Within P M S b s R) (hT : a + c * m + b ≤ T) : Within P M S T s R := by
  induction m generalizing a with
  | zero => exact entry.trans exit (by omega)
  | succ m ih =>
    exact ih (entry.trans (body m (by omega)) le_rfl) (fun i hi => body i (by omega))
      (by rw [Nat.mul_succ] at hT; omega)

/-! ### The program -/

/-- Radix sort in base `n + 2` with `κ` passes, then a scan for the runs. The input is
`n, x₀, …, xₙ₋₁` in cells `0, …, n`; the output is `r, k₁, c₁, …, k_r, c_r` in cells `0, …, 2 * r`.

Cells `1, …, n` hold the keys, the `n` cells from `2 * n + 1` on are the buffer and the `n + 2`
cells from `3 * n + 1` on are the counters. Register 0 holds `n`, register 1 the base `n + 2`,
register 2 the power of the base that selects the digit, register 3 the number of passes left,
registers 7 and 8 the two offsets, register 4 the number one and register 9 the number zero; the
others are temporary. -/
private def program (κ : ℕ) : List Instruction :=
  [-- 0: set-up
    .literal 4 1, .load 0 9, .literal 6 2, .compute 1 .add 0 6, .literal 2 1, .literal 3 κ,
    .compute 7 .mul 0 6, .compute 7 .add 7 4, .compute 8 .add 7 0,
    -- 9: copy the keys to the buffer
    .compute 5 .add 0 9, .branch 5 16 11, .load 10 5, .compute 5 .sub 5 4, .compute 11 .add 7 5,
    .store 11 10, .branch 9 10 10,
    -- 16: leave for the scan after the last pass
    .branch 3 66 17, .compute 3 .sub 3 4,
    -- 18: clear the counters
    .compute 5 .add 1 9, .branch 5 24 20, .compute 5 .sub 5 4, .compute 11 .add 8 5, .store 11 9,
    .branch 9 19 19,
    -- 24: count the digits
    .compute 5 .add 9 9, .compute 6 .lt 5 0, .branch 6 37 27, .compute 11 .add 7 5, .load 10 11,
    .compute 10 .div 10 2, .compute 10 .mod 10 1, .compute 11 .add 8 10, .load 10 11,
    .compute 10 .add 10 4, .store 11 10, .compute 5 .add 5 4, .branch 9 25 25,
    -- 37: accumulate the counters
    .compute 5 .add 9 9, .compute 12 .add 9 9, .compute 6 .lt 5 1, .branch 6 47 41,
    .compute 11 .add 8 5, .load 10 11, .compute 12 .add 12 10, .store 11 12, .compute 5 .add 5 4,
    .branch 9 39 39,
    -- 47: place the keys from right to left; the decrement stops at zero and a key is written only
    -- inside the array, exactly as in `countingSort`
    .compute 5 .add 0 9, .branch 5 64 49, .compute 5 .sub 5 4, .compute 11 .add 7 5,
    .load 13 11, .compute 10 .div 13 2, .compute 10 .mod 10 1, .compute 11 .add 8 10,
    .load 10 11, .compute 6 .lt 9 10, .compute 10 .sub 10 6, .store 11 10, .compute 6 .lt 10 0,
    .branch 6 48 61, .compute 10 .add 10 4, .store 10 13, .branch 9 48 48,
    -- 64: next pass
    .compute 2 .mul 2 1, .branch 9 9 9,
    -- 66: scan the sorted buffer; register 12 is twice the number of runs so far
    .compute 5 .add 9 9, .compute 12 .add 9 9, .compute 6 .lt 5 0, .branch 6 87 70,
    .compute 11 .add 7 5, .load 10 11, .compute 5 .add 5 4, .branch 12 82 74,
    -- 74: compare with the key of the last run
    .compute 11 .sub 12 4, .load 13 11, .compute 6 .eq 13 10, .branch 6 82 78,
    -- 78: one more key in the last run
    .load 13 12, .compute 13 .add 13 4, .store 12 13, .branch 9 68 68,
    -- 82: a new run
    .compute 12 .add 12 4, .store 12 10, .compute 12 .add 12 4, .store 12 4, .branch 9 68 68,
    -- 87: store the number of runs
    .literal 6 2, .compute 12 .div 12 6, .store 9 12]

/-- The cells from address `o` on hold the list `l`. -/
private def Holds (mem : ℕ → ℕ) (o : ℕ) (l : List ℕ) : Prop :=
  ∀ j < l.length, some (mem (o + j)) = l[j]?

private theorem Holds.set {mem : ℕ → ℕ} {o : ℕ} {l : List ℕ} (h : Holds mem o l) (i v : ℕ) :
    Holds (Function.update mem (o + i) v) o (l.set i v) := by
  intro j hj
  rw [List.length_set] at hj
  rw [List.getElem?_set]
  by_cases hij : i = j
  · subst hij
    simp [hj]
  · rw [Function.update_of_ne (by omega)]
    simpa [hij] using h j hj

private theorem Holds.update {mem : ℕ → ℕ} {o a : ℕ} {l : List ℕ} (h : Holds mem o l)
    (ha : a < o ∨ o + l.length ≤ a) (v : ℕ) : Holds (Function.update mem a v) o l := by
  intro j hj
  rw [Function.update_of_ne (by omega)]
  exact h j hj

private theorem Holds.get {mem : ℕ → ℕ} {o i : ℕ} {l : List ℕ} (h : Holds mem o l)
    (hi : i < l.length) : mem (o + i) = l[i] := by
  simpa [List.getElem?_eq_getElem hi] using h i hi

private theorem Holds.counter {mem : ℕ → ℕ} {o j m : ℕ} {ds : {a : Array ℕ // a.size = m}}
    (h : Holds mem o ds.val.toList) (hj : j < m) :
    mem (o + j) = ds.val[j]'(by rwa [ds.property]) :=
  (h.get (by simpa [ds.property] using hj)).trans (Array.getElem_toList _)

private theorem Holds.setCounter {mem : ℕ → ℕ} {o j : ℕ} {a : Array ℕ} (h : Holds mem o a.toList)
    (hj : j < a.size) (v : ℕ) : Holds (Function.update mem (o + j) v) o (a.set j v hj).toList := by
  simpa using h.set j v

private theorem update_le {f : ℕ → ℕ} {a b c : ℕ} (h : f b ≤ c) (hab : b ≠ a) (v : ℕ) :
    Function.update f a v b ≤ c := by
  rwa [Function.update_of_ne hab]

/-- The registers that every part of the program keeps: `n`, the base, the current power `p`, the
number `k` of passes left, one, the two offsets and zero. -/
private def Frame (n p k : ℕ) (r : ℕ → ℕ) : Prop :=
  r 0 = n ∧ r 1 = n + 2 ∧ r 2 = p ∧ r 3 = k ∧ r 4 = 1 ∧ r 7 = 2 * n + 1 ∧ r 8 = 3 * n + 1 ∧ r 9 = 0

private theorem Frame.update {n p k d : ℕ} {r : ℕ → ℕ} (h : Frame n p k r) (v : ℕ)
    (hd : d = 5 ∨ d = 6 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 := by simp) :
    Frame n p k (Function.update r d v) := by
  obtain ⟨h0, h1, h2, h3, h4, h7, h8, h9⟩ := h
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Frame, *]

/-- `execute [h₁, …, hₘ]` turns the goal that a run of known length from a known position is safe
and ends in a given condition into its safety conditions and the condition on the final state. The
equations `hᵢ` give the registers and cells that the run reads and decide its branches. -/
local macro "execute" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [After, program, exec, Safe, natEval, Fits, List.length_cons,
    List.length_nil, getElem?_pos, List.getElem_cons_zero, List.getElem_cons_succ,
    Function.update_self, Function.update_of_ne, Function.update_idem, zero_add, add_zero, mul_zero,
    Nat.add_eq_zero_iff, mul_eq_zero, Nat.succ_ne_self, one_ne_zero, zero_ne_one,
    OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, ne_eq,
    not_false_eq_true, add_tsub_cancel_right, le_add_iff_nonneg_left, zero_le, lt_self_iff_false,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte, and_false, or_self, true_and,
    and_self_left, $hs,*])

private theorem copy_within {κ M S n p k : ℕ} (hS : 4 * n + 3 ≤ S) (hM : S ≤ M) {L : List ℕ}
    (hL : L.length = n) {s : NState} (hpc : s.pc = 9) (hf : Frame n p k s.reg)
    (hA : Holds s.mem 1 L) :
    Within (program κ) M S (6 * n + 2) s fun s' =>
      s'.pc = 16 ∧ Frame n p k s'.reg ∧ Holds s'.mem 1 L ∧ Holds s'.mem (2 * n + 1) L := by
  let I (i : ℕ) (s : NState) : Prop := s.pc = 10 ∧ s.reg 5 = i ∧ Frame n p k s.reg ∧
    Holds s.mem 1 L ∧ ∀ j < n, i ≤ j → some (s.mem (2 * n + 1 + j)) = L[j]?
  have entry : Within (program κ) M S 1 s (I n) := by
    obtain ⟨h0, h1, h2, h3, h4, h7, h8, h9⟩ := id hf
    refine ⟨1, le_rfl, ?_⟩
    execute [hpc, h0, h9]
    exact ⟨by omega, rfl, by simp, hf.update _, hA, by omega⟩
  have body : ∀ i < n, ∀ s, I (i + 1) s → Within (program κ) M S 6 s (I i) := by
    rintro i hi s ⟨hpc, h5, hf, hA, hB⟩
    obtain ⟨h0, h1, h2, h3, h4, h7, h8, h9⟩ := id hf
    refine ⟨6, le_rfl, ?_⟩
    execute [hpc, h4, h5, h7, h9]
    refine ⟨by omega, by omega, by omega, rfl, by simp, ((hf.update _).update _).update _,
      hA.update (by omega) _, fun j hj hij => ?_⟩
    by_cases hj' : j = i
    · subst hj'
      simpa [Nat.add_comm] using hA j (by omega)
    · exact (congrArg some (Function.update_of_ne (by omega) _ _)).trans (hB j hj (by omega))
  refine entry.loop (b := 1) body ?_ (by omega)
  rintro s ⟨hpc, h5, hf, hA, hB⟩
  refine ⟨1, le_rfl, ?_⟩
  execute [hpc, h5]
  exact ⟨hf, hA, fun j hj => hB j (by omega) (by omega)⟩

/-- The digit selected by the power `p` in base `n + 2`. -/
private def digit (n p x : ℕ) : Fin (n + 2) := ⟨x / p % (n + 2), Nat.mod_lt _ (by omega)⟩

/-- The registers of `Frame` are in place, and the list `L` fills both the cells from 1 on and the
buffer. -/
private def Arrays (n p k : ℕ) (L : List ℕ) (s : NState) : Prop :=
  Frame n p k s.reg ∧ Holds s.mem 1 L ∧ Holds s.mem (2 * n + 1) L

private theorem clear_within {κ M S n p k : ℕ} (hS : 4 * n + 3 ≤ S) (hM : S ≤ M) {L : List ℕ}
    (hL : L.length = n) {s : NState} (hpc : s.pc = 16) (h : Arrays n p (k + 1) L s) :
    Within (program κ) M S (5 * n + 14) s fun s' =>
      s'.pc = 24 ∧ Arrays n p k L s' ∧
        Holds s'.mem (3 * n + 1) (countingSort.initCounters (n + 2)).ret.val.toList ∧
        ∀ j < n + 2, s'.mem (3 * n + 1 + j) = 0 := by
  let I (i : ℕ) (s : NState) : Prop := s.pc = 19 ∧ s.reg 5 = i ∧ Arrays n p k L s ∧
    ∀ j < n + 2, i ≤ j → s.mem (3 * n + 1 + j) = 0
  have entry : Within (program κ) M S 3 s (I (n + 2)) := by
    obtain ⟨⟨h0, h1, h2, h3, h4, h7, h8, h9⟩, hA, hB⟩ := h
    refine ⟨3, le_rfl, ?_⟩
    execute [hpc, h1, h3, h4, h9]
    exact ⟨by omega, rfl, by simp, ⟨by simp [Frame, *], hA, hB⟩, by omega⟩
  have body : ∀ i < n + 2, ∀ s, I (i + 1) s → Within (program κ) M S 5 s (I i) := by
    rintro i hi s ⟨hpc, h5, ⟨hf, hA, hB⟩, hC⟩
    obtain ⟨h0, h1, h2, h3, h4, h7, h8, h9⟩ := id hf
    refine ⟨5, le_rfl, ?_⟩
    execute [hpc, h4, h5, h8, h9]
    refine ⟨by omega, by omega, rfl, by simp, ⟨(hf.update _).update _,
      hA.update (by omega) _, hB.update (by omega) _⟩, fun j hj hij => ?_⟩
    by_cases hj' : j = i
    · simp [hj']
    · exact (Function.update_of_ne (by omega) _ _).trans (hC j hj (by omega))
  have hinit (m : ℕ) : (countingSort.initCounters m).ret.val.toList = List.replicate m 0 := by
    induction m with
    | zero => simp [countingSort.initCounters]
    | succ m ih => simpa [countingSort.initCounters, List.replicate_succ'] using ih
  refine entry.loop (b := 1) body ?_ (by omega)
  rintro s ⟨hpc, h5, h, hC⟩
  refine ⟨1, le_rfl, ?_⟩
  execute [hpc, h5]
  rw [hinit]
  refine ⟨h, fun j hj => ?_, fun j hj => hC j hj (Nat.zero_le j)⟩
  rw [List.length_replicate] at hj
  simp [hj, hC j hj]

private theorem count_within {κ M S n p k : ℕ} (hS : 4 * n + 3 ≤ S) (hM : S ≤ M) {L : List ℕ}
    (hL : L.length = n) {s : NState} (hpc : s.pc = 24) (h : Arrays n p k L s)
    {cs : {a : Array ℕ // a.size = n + 2}} (hC : Holds s.mem (3 * n + 1) cs.val.toList)
    (hC0 : ∀ j < n + 2, s.mem (3 * n + 1 + j) = 0) :
    Within (program κ) M S (12 * n + 3) s fun s' =>
      s'.pc = 37 ∧ Arrays n p k L s' ∧
        Holds s'.mem (3 * n + 1) (countingSort.countKeys (digit n p) L cs).ret.val.toList ∧
        ∀ j < n + 2, s'.mem (3 * n + 1 + j) ≤ n := by
  let I (i : ℕ) (s : NState) : Prop := s.pc = 25 ∧ Arrays n p k L s ∧
    ∃ (xs ys : List ℕ) (ds : {a : Array ℕ // a.size = n + 2}), L = xs ++ ys ∧ ys.length = i ∧
      s.reg 5 = xs.length ∧ Holds s.mem (3 * n + 1) ds.val.toList ∧
      (∀ j < n + 2, s.mem (3 * n + 1 + j) ≤ xs.length) ∧
      (countingSort.countKeys (digit n p) ys ds).ret =
        (countingSort.countKeys (digit n p) L cs).ret
  have entry : Within (program κ) M S 1 s (I n) := by
    obtain ⟨hf, hA, hB⟩ := h
    obtain ⟨h0, h1, h2, h3, h4, h7, h8, h9⟩ := id hf
    refine ⟨1, le_rfl, ?_⟩
    execute [hpc, h9]
    exact ⟨by omega, rfl, ⟨hf.update _, hA, hB⟩, [], L, cs, rfl, hL, by simp, hC,
      fun j hj => (hC0 j hj).le, rfl⟩
  have body : ∀ i < n, ∀ s, I (i + 1) s → Within (program κ) M S 12 s (I i) := by
    rintro i hi s ⟨hpc, ⟨hf, hA, hB⟩, xs, ys, ds, hxy, hys, h5, hC, hle, hret⟩
    obtain ⟨h0, h1, h2, h3, h4, h7, h8, h9⟩ := id hf
    obtain ⟨x, ys, rfl⟩ := List.exists_cons_of_length_eq_add_one hys
    have hlen : xs.length < n := by simp [← hL, hxy]
    have hx : s.mem (2 * n + 1 + xs.length) = x := by simp [hB.get (hL ▸ hlen), hxy]
    have hd := (digit n p x).isLt
    have hdv : x / p % (n + 2) = digit n p x := rfl
    have hlt := hle _ hd
    have hget := hC.counter hd
    refine ⟨12, le_rfl, ?_⟩
    execute [hpc, h0, h1, h2, h4, h7, h8, h9, h5, hlen, hx, hdv]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, rfl,
      ⟨((((((hf.update _).update _).update _).update _).update _).update _), hA.update (by omega) _,
        hB.update (by omega) _⟩, xs ++ [x], ys, _, by simp [hxy], by simpa using hys, by simp, ?_,
      fun j hj => ?_, hret⟩
    · simpa only [hget] using hC.setCounter (by rwa [ds.property]) _
    · have := hle j hj
      by_cases hj' : j = digit n p x
      · subst hj'
        simp only [Function.update_self, List.length_append, List.length_singleton]
        omega
      · exact update_le (by rw [List.length_append]; omega) (by omega) _
  refine entry.loop (b := 2) body ?_ (by omega)
  rintro s ⟨hpc, ⟨hf, hA, hB⟩, xs, ys, ds, hxy, hys, h5, hC, hle, hret⟩
  obtain rfl := List.length_eq_zero_iff.mp hys
  obtain ⟨h0, h1, h2, h3, h4, h7, h8, h9⟩ := id hf
  have hlen : xs.length = n := by simp [← hL, hxy]
  refine ⟨2, le_rfl, ?_⟩
  execute [hpc, h0, h5, hlen]
  exact ⟨⟨hf.update _, hA, hB⟩, by rwa [← hret], fun j hj => hlen ▸ hle j hj⟩

private theorem accumulate_within {κ M S n p k : ℕ} (hS : 4 * n + 3 ≤ S) (hM : S ≤ M)
    (hsq : (n + 2) * (n + 2) ≤ M) {L : List ℕ}
    (hL : L.length = n) {s : NState} (hpc : s.pc = 37) (h : Arrays n p k L s)
    {cs : {a : Array ℕ // a.size = n + 2}} (hC : Holds s.mem (3 * n + 1) cs.val.toList)
    (hC0 : ∀ j < n + 2, s.mem (3 * n + 1 + j) ≤ n) :
    Within (program κ) M S (8 * n + 20) s fun s' =>
      s'.pc = 47 ∧ Arrays n p k L s' ∧
        Holds s'.mem (3 * n + 1)
          (countingSort.cumulativeCounts (n + 2) 0 (by omega) cs 0).ret.val.toList := by
  let I (i : ℕ) (s : NState) : Prop := s.pc = 39 ∧ Arrays n p k L s ∧
    ∃ (j total : ℕ) (hj : j + i = n + 2) (ds : {a : Array ℕ // a.size = n + 2}),
      s.reg 5 = j ∧ s.reg 12 = total ∧ total ≤ j * n ∧ Holds s.mem (3 * n + 1) ds.val.toList ∧
      (∀ l < n + 2, j ≤ l → s.mem (3 * n + 1 + l) ≤ n) ∧
      (countingSort.cumulativeCounts i j hj ds total).ret =
        (countingSort.cumulativeCounts (n + 2) 0 (by omega) cs 0).ret
  have entry : Within (program κ) M S 2 s (I (n + 2)) := by
    obtain ⟨hf, hA, hB⟩ := h
    obtain ⟨h0, h1, h2, h3, h4, h7, h8, h9⟩ := id hf
    refine ⟨2, le_rfl, ?_⟩
    execute [hpc, h9]
    exact ⟨by omega, rfl, ⟨(hf.update _).update _, hA, hB⟩, 0, 0, by omega, cs, by simp, by simp,
      by simp, hC, fun j hj _ => hC0 j hj, rfl⟩
  have body : ∀ i < n + 2, ∀ s, I (i + 1) s → Within (program κ) M S 8 s (I i) := by
    rintro i hi s ⟨hpc, ⟨hf, hA, hB⟩, j, total, hj, ds, h5, h12, htot, hC, hle, hret⟩
    obtain ⟨h0, h1, h2, h3, h4, h7, h8, h9⟩ := id hf
    have hjn : j < n + 2 := by omega
    have hjs : j < ds.val.size := by rwa [ds.property]
    have hget := hC.counter hjn
    have hcell := hle j hjn le_rfl
    have hsucc : (j + 1) * n = j * n + n := by ring
    have hmul : (j + 1) * n ≤ (n + 2) * n := Nat.mul_le_mul_right _ (by omega)
    have hsum : total + s.mem (3 * n + 1 + j) < M := by nlinarith
    rw [hget] at hcell hsum
    refine ⟨8, le_rfl, ?_⟩
    execute [hpc, h1, h4, h8, h9, h5, h12, hjn, hget]
    refine ⟨by omega, by omega, by omega, by omega, by omega, rfl,
      ⟨(((((hf.update _).update _).update _).update _).update _), hA.update (by omega) _,
        hB.update (by omega) _⟩, j + 1, total + ds.val[j], by omega,
      ⟨ds.val.set j (total + ds.val[j]), by simp [ds.property]⟩,
      by simp, by simp, by omega, ?_, fun l hl hjl => ?_, hret⟩
    · exact hC.setCounter hjs _
    · exact update_le (hle l hl (by omega)) (by omega) _
  refine entry.loop (b := 2) body ?_ (by omega)
  rintro s ⟨hpc, ⟨hf, hA, hB⟩, j, total, hj, ds, h5, h12, htot, hC, hle, hret⟩
  obtain ⟨h0, h1, h2, h3, h4, h7, h8, h9⟩ := id hf
  obtain rfl : j = n + 2 := hj
  refine ⟨2, le_rfl, ?_⟩
  execute [hpc, h1, h5]
  exact ⟨⟨hf.update _, hA, hB⟩, by rwa [← hret]⟩

private theorem place_within {κ M S n p k : ℕ} (hS : 4 * n + 3 ≤ S) (hM : S ≤ M) {L : List ℕ}
    (hL : L.length = n) {s : NState} (hpc : s.pc = 47) (h : Arrays n p k L s)
    {cs : {a : Array ℕ // a.size = n + 2}} (hC : Holds s.mem (3 * n + 1) cs.val.toList) :
    Within (program κ) M S (16 * n + 2) s fun s' =>
      s'.pc = 64 ∧ Frame n p k s'.reg ∧
        Holds s'.mem 1 (countingSort.placeRecords (digit n p) L (cs, L.toArray)).ret.2.toList := by
  let I (i : ℕ) (s : NState) : Prop := s.pc = 48 ∧ s.reg 5 = i ∧ Frame n p k s.reg ∧
    Holds s.mem (2 * n + 1) L ∧ ∃ st : {a : Array ℕ // a.size = n + 2} × Array ℕ,
      (countingSort.placeRecords (digit n p) (L.drop i) (cs, L.toArray)).ret = st ∧
      Holds s.mem (3 * n + 1) st.1.val.toList ∧ Holds s.mem 1 st.2.toList ∧ st.2.size = n
  have entry : Within (program κ) M S 1 s (I n) := by
    obtain ⟨hf, hA, hB⟩ := h
    obtain ⟨h0, h1, h2, h3, h4, h7, h8, h9⟩ := id hf
    have hdrop : L.drop n = [] := by rw [← hL, List.drop_length]
    refine ⟨1, le_rfl, ?_⟩
    execute [hpc, h9, h0]
    exact ⟨by omega, rfl, by simp, hf.update _, hB, (cs, L.toArray),
      by rw [hdrop]; rfl, hC, hA, by simpa using hL⟩
  have body : ∀ i < n, ∀ s, I (i + 1) s → Within (program κ) M S 16 s (I i) := by
    rintro i hi s ⟨hpc, h5, hf, hB, ⟨ds, out⟩, hst, hC, hA, hsize⟩
    obtain ⟨h0, h1, h2, h3, h4, h7, h8, h9⟩ := id hf
    dsimp only at hC hA hsize
    obtain ⟨x, hx⟩ : ∃ x, x = L[i] := ⟨_, rfl⟩
    have hBx : s.mem (2 * n + 1 + i) = x := by rw [hB.get (hL ▸ hi), hx]
    have hd := (digit n p x).isLt
    have hdv : x / p % (n + 2) = digit n p x := rfl
    have hget := hC.counter hd
    obtain ⟨e, he⟩ : ∃ e, e = ds.val[(digit n p x).val]'(by rwa [ds.property]) := ⟨_, rfl⟩
    rw [← he] at hget
    have hsub : (e - if 0 < e then 1 else 0) = e - 1 := by split <;> omega
    have hsub' : (if 0 < e then 1 else 0) ≤ e := by split <;> omega
    have hstep : (countingSort.placeRecords (digit n p) (L.drop i) (cs, L.toArray)).ret =
        (⟨ds.val.set (digit n p x) (e - 1) (by rwa [ds.property]), by simp [ds.property]⟩,
          out.setIfInBounds (e - 1) x) := by
      rw [List.drop_eq_getElem_cons (hL ▸ hi), ← hx]
      simp only [countingSort.placeRecords, ret_bind, hst, ret_pure, he]
    by_cases hpos : e - 1 < n
    · refine ⟨16, le_rfl, ?_⟩
      execute [hpc, h0, h1, h2, h4, h7, h8, h9, h5, hBx, hdv, hget, hsub, hsub', hpos]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, rfl, by simp,
        (((((((((hf.update _).update _).update _).update _).update _).update _).update _).update
          _).update _).update _, (hB.update (by omega) _).update (by omega) _, _, hstep, ?_, ?_,
        by simpa using hsize⟩
      · exact (hC.setCounter (by rwa [ds.property]) _).update (by omega) _
      · rw [Array.toList_setIfInBounds, Nat.add_comm (e - 1)]
        exact (hA.update (by simp [hsize]; omega) _).set _ _
    · refine ⟨13, by omega, ?_⟩
      execute [hpc, h0, h1, h2, h4, h7, h8, h9, h5, hBx, hdv, hget, hsub, hsub', hpos]
      refine ⟨by omega, by omega, by omega, by omega, rfl, by simp,
        ((((((((hf.update _).update _).update _).update _).update _).update _).update _).update
          _).update _, hB.update (by omega) _, _, hstep, ?_, ?_, by simpa using hsize⟩
      · exact hC.setCounter (by rwa [ds.property]) _
      · rw [Array.toList_setIfInBounds, List.set_eq_of_length_le (by simp [hsize]; omega)]
        exact hA.update (by simp [hsize]; omega) _
  refine entry.loop (b := 1) body ?_ (by omega)
  rintro s ⟨hpc, h5, hf, hB, st, hst, hC, hA, hsize⟩
  rw [List.drop_zero] at hst
  refine ⟨1, le_rfl, ?_⟩
  execute [hpc, h5]
  exact ⟨hf, by rwa [hst]⟩

/-- One pass of the main loop, from the test at 16 with `k + 1` passes left to the copy at 9 with
`k` passes left. It replaces a list `L` of `n` keys, which must fill both arrays, by its counting
sort on the digit that the power `p` selects, and multiplies the power by the base. The bounds
`4 * n + 3 ≤ S ≤ M`, `(n + 2) * (n + 2) ≤ M` and `p * (n + 2) < M` exclude address errors and
overflow. -/
private theorem pass_within {κ M S n p k : ℕ} (hS : 4 * n + 3 ≤ S) (hM : S ≤ M)
    (hsq : (n + 2) * (n + 2) ≤ M) (hp : p * (n + 2) < M) {L : List ℕ} (hL : L.length = n)
    {s : NState} (hpc : s.pc = 16) (h : Arrays n p (k + 1) L s) :
    Within (program κ) M S (41 * n + 41) s fun s' =>
      s'.pc = 9 ∧ Frame n (p * (n + 2)) k s'.reg ∧
        Holds s'.mem 1 (countingSort (digit n p) L.toArray).ret.toList := by
  refine (clear_within hS hM hL hpc h).trans (U := 36 * n + 27) ?_ (by omega)
  rintro s ⟨hpc, h, hC, h0⟩
  refine (count_within hS hM hL hpc h hC h0).trans (U := 24 * n + 24) ?_ (by omega)
  rintro s ⟨hpc, h, hC, hle⟩
  refine (accumulate_within hS hM hsq hL hpc h hC hle).trans (U := 16 * n + 4) ?_ (by omega)
  rintro s ⟨hpc, h, hC⟩
  refine (place_within hS hM hL hpc h hC).trans (U := 2) ?_ (by omega)
  rintro s ⟨hpc, ⟨h0, h1, h2, h3, h4, h7, h8, h9⟩, hA⟩
  refine ⟨2, le_rfl, ?_⟩
  execute [hpc, h1, h2, h9]
  exact ⟨hp, by simp [Frame, *], hA⟩

/-- The `κ` digits of `x` in base `n + 2`, most significant digit first. -/
private def digits (n κ x : ℕ) : Vector (Fin (n + 2)) κ :=
  Vector.ofFn fun i => digit n ((n + 2) ^ (κ - (i + 1))) x

private theorem ofDigits_digits {n κ x : ℕ} (hx : x < (n + 2) ^ κ) :
    Nat.ofDigits (n + 2) ((digits n κ x).toList.reverse.map Fin.val) = x := by
  have hlist : (digits n κ x).toList.reverse.map Fin.val =
      List.ofFn fun i : Fin κ => x / (n + 2) ^ i.val % (n + 2) := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      have hi : i < κ := by simpa using h₂
      have hsub : κ - (κ - 1 - i + 1) = i := by omega
      simp [digits, digit, hsub]
  have hval (m : ℕ) : Nat.ofDigits (n + 2)
      (List.ofFn fun i : Fin m => x / (n + 2) ^ i.val % (n + 2)) = x % (n + 2) ^ m := by
    induction m with
    | zero => simp [Nat.mod_one]
    | succ m ih =>
      rw [List.ofFn_succ', List.concat_eq_append, Nat.ofDigits_append, Nat.mod_pow_succ]
      simp [ih]
  rw [hlist, hval, Nat.mod_eq_of_lt hx]

/-- The main loop, from the copy at 9 with a list `L` of `n` keys in the cells from 1 on, `k ≤ κ`
passes left and the power `(n + 2) ^ (κ - k)`. It performs the last `k` passes of radix sort on the
`κ` digits of the keys and leaves the result in the buffer. The bounds `4 * n + 3 ≤ S ≤ M`,
`(n + 2) * (n + 2) ≤ M` and `(n + 2) ^ κ < M` exclude address errors and overflow. -/
private theorem sort_within {κ M S n k : ℕ} (hS : 4 * n + 3 ≤ S) (hM : S ≤ M)
    (hsq : (n + 2) * (n + 2) ≤ M) (hκ : (n + 2) ^ κ < M) (hk : k ≤ κ) {L : List ℕ}
    (hL : L.length = n) {s : NState} (hpc : s.pc = 9) (hf : Frame n ((n + 2) ^ (κ - k)) k s.reg)
    (hA : Holds s.mem 1 L) :
    Within (program κ) M S (k * (47 * n + 43) + (6 * n + 3)) s fun s' =>
      s'.pc = 66 ∧ Frame n ((n + 2) ^ κ) 0 s'.reg ∧ Holds s'.mem (2 * n + 1)
        (radixSort.loop (digits n κ) k hk L.toArray).ret.toList := by
  induction k generalizing L s with
  | zero =>
    refine (copy_within hS hM hL hpc hf hA).trans (U := 1) ?_ (by omega)
    rintro s ⟨hpc, hf, hA, hB⟩
    refine ⟨1, le_rfl, ?_⟩
    execute [hpc, hf.2.2.2.1]
    exact ⟨hf, hB⟩
  | succ k ih =>
    have hpow : (n + 2) ^ (κ - (k + 1)) * (n + 2) = (n + 2) ^ (κ - k) := by
      rw [← pow_succ]
      congr 1
      omega
    have hlt : (n + 2) ^ (κ - k) < M :=
      (Nat.pow_le_pow_right (by omega) (Nat.sub_le κ k)).trans_lt hκ
    have hsucc : (k + 1) * (47 * n + 43) = k * (47 * n + 43) + (47 * n + 43) := Nat.succ_mul ..
    refine (copy_within hS hM hL hpc hf hA).trans
      (U := 41 * n + 41 + (k * (47 * n + 43) + (6 * n + 3))) ?_ (by omega)
    rintro s ⟨hpc, hf, hA, hB⟩
    refine (pass_within hS hM hsq (hpow ▸ hlt) hL hpc ⟨hf, hA, hB⟩).trans ?_ le_rfl
    rintro s ⟨hpc, hf, hA⟩
    have hlen :=
      (countingSort_correct (digit n ((n + 2) ^ (κ - (k + 1)))) L.toArray).2.1.length_eq
    have hkey : (fun x => (digits n κ x)[k]'hk) = digit n ((n + 2) ^ (κ - (k + 1))) := by
      funext x
      simp [digits]
    have := ih (by omega) (hlen.trans hL) hpc (hpow ▸ hf) hA
    simpa only [radixSort.loop, ret_bind, hkey, Array.toArray_toList] using this

/-- The numbers `k₁, c₁, …, k_r, c_r` of a list of pairs `(k₁, c₁), …, (k_r, c_r)`. -/
private def flat (ps : List (ℕ × ℕ)) : List ℕ := ps.flatMap fun p => [p.1, p.2]

private theorem length_flat (ps : List (ℕ × ℕ)) : (flat ps).length = 2 * ps.length := by
  simp [flat, List.length_flatMap, Nat.mul_comm]

private theorem flat_concat (ps : List (ℕ × ℕ)) (a c : ℕ) :
    flat (ps ++ [(a, c)]) = flat ps ++ [a, c] := by
  simp [flat]

private theorem Holds.append {mem : ℕ → ℕ} {o m a c : ℕ} {l : List ℕ} (h : Holds mem o l)
    (hm : o + l.length = m) :
    Holds (Function.update (Function.update mem m a) (m + 1) c) o (l ++ [a, c]) := by
  subst hm
  intro j hj
  simp only [List.length_append, List.length_cons, List.length_nil] at hj
  rcases lt_trichotomy j l.length with hlt | rfl | hgt
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      List.getElem?_append_left hlt]
    exact h j hlt
  · simp
  · obtain rfl : j = l.length + 1 := by omega
    simp [← Nat.add_assoc]

/-- The scan, from 66 with a sorted list `R` of length `n` in the buffer and the registers of
`Frame` in place. It ends at 90 with the number of pairs and then the pairs of a list of at most `n`
pairs in the cells from 0 on. The keys of this list strictly increase, its counts are positive and
it expands to `R`. The bounds `4 * n + 3 ≤ S ≤ M` exclude address errors and overflow. -/
private theorem scan_within {κ M S n p k : ℕ} (hS : 4 * n + 3 ≤ S) (hM : S ≤ M) {R : List ℕ}
    (hR : R.length = n) (hsorted : R.Pairwise (· ≤ ·)) {s : NState} (hpc : s.pc = 66)
    (hf : Frame n p k s.reg) (hB : Holds s.mem (2 * n + 1) R) :
    Within (program κ) M S (15 * n + 7) s fun s' =>
      s'.pc = 90 ∧ ∃ ps : List (ℕ × ℕ), ps.Pairwise (fun p q => p.1 < q.1) ∧ (∀ p ∈ ps, 0 < p.2) ∧
        ps.flatMap (fun p => List.replicate p.2 p.1) = R ∧ ps.length ≤ n ∧
        Holds s'.mem 0 (ps.length :: flat ps) := by
  let I (i : ℕ) (s : NState) : Prop := s.pc = 68 ∧ Frame n p k s.reg ∧
    Holds s.mem (2 * n + 1) R ∧ ∃ (xs ys : List ℕ) (ps : List (ℕ × ℕ)), R = xs ++ ys ∧
      ys.length = i ∧ s.reg 5 = xs.length ∧ s.reg 12 = 2 * ps.length ∧ ps.length ≤ xs.length ∧
      Holds s.mem 1 (flat ps) ∧ ps.Pairwise (fun p q => p.1 < q.1) ∧ (∀ p ∈ ps, 0 < p.2) ∧
      ps.flatMap (fun p => List.replicate p.2 p.1) = xs
  have entry : Within (program κ) M S 2 s (I n) := by
    obtain ⟨h0, h1, h2, h3, h4, h7, h8, h9⟩ := id hf
    refine ⟨2, le_rfl, ?_⟩
    execute [hpc, h9]
    exact ⟨by omega, rfl, (hf.update _).update _, hB, [], R, [], rfl, hR, by simp, by simp, le_rfl,
      by simp [Holds, flat], by simp, by simp, rfl⟩
  have body : ∀ i < n, ∀ s, I (i + 1) s → Within (program κ) M S 15 s (I i) := by
    rintro i hi s ⟨hpc, hf, hB, xs, ys, ps, hxy, hys, h5, h12, hle, hO, hkeys, hpos, hexp⟩
    obtain ⟨h0, h1, h2, h3, h4, h7, h8, h9⟩ := id hf
    obtain ⟨x, ys, rfl⟩ := List.exists_cons_of_length_eq_add_one hys
    have hlen : xs.length < n := by simp [← hR, hxy]
    have hx : s.mem (2 * n + 1 + xs.length) = x := by simp [hB.get (hR ▸ hlen), hxy]
    have hfl := length_flat ps
    -- the keys written so far are at most `x`
    have hbelow : ∀ q ∈ ps, q.1 ≤ x := by
      intro q hq
      have hmem : q.1 ∈ xs := by
        rw [← hexp]
        exact List.mem_flatMap.mpr ⟨q, hq, by simp [(hpos q hq).ne']⟩
      rw [hxy, List.pairwise_append] at hsorted
      exact hsorted.2.2 _ hmem _ (by simp)
    -- a new pair is correct as soon as all the keys written so far are below `x`
    have hnew (h : ∀ q ∈ ps, q.1 < x) :
        (ps ++ [(x, 1)]).Pairwise (fun p q : ℕ × ℕ => p.1 < q.1) ∧
          (∀ p ∈ ps ++ [(x, 1)], 0 < p.2) ∧
          (ps ++ [(x, 1)]).flatMap (fun p : ℕ × ℕ => List.replicate p.2 p.1) = xs ++ [x] := by
      refine ⟨List.pairwise_append.mpr ⟨hkeys, by simp, by simpa using h⟩, ?_, by simp [hexp]⟩
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hpos q hq
      · simp [List.mem_singleton.mp hq]
    rcases List.eq_nil_or_concat ps with rfl | ⟨qs, ⟨a, c⟩, rfl⟩
    · obtain ⟨hkeys', hpos', hexp'⟩ := hnew (by simp)
      refine ⟨11, by omega, ?_⟩
      execute [hpc, h0, h4, h7, h9, h5, h12, hx, hlen]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, rfl,
        ((((hf.update _).update _).update _).update _).update _, (hB.update (by omega) _).update
          (by omega) _, xs ++ [x], ys, [(x, 1)], by simp [hxy], by simpa using hys, by simp,
        by simp, by simp, by simpa [flat] using hO.append (a := x) (c := 1) rfl, hkeys', hpos',
        hexp'⟩
    · rw [List.concat_eq_append] at *
      simp only [List.length_append, List.length_singleton] at h12 hle hfl
      rw [flat_concat] at hO
      have hflq := length_flat qs
      have haddr : 2 * (qs.length + 1) - 1 = 2 * qs.length + 1 := by omega
      have ha : s.mem (2 * qs.length + 1) = a := by
        simpa [hflq, Nat.add_comm] using hO.get (i := 2 * qs.length) (by simp [hflq])
      have hc : s.mem (2 * (qs.length + 1)) = c := by
        have := hO.get (i := 2 * qs.length + 1) (by simp [hflq])
        rw [show 1 + (2 * qs.length + 1) = 2 * (qs.length + 1) by omega] at this
        simpa [List.getElem_append_right, hflq] using this
      have hcx : c ≤ xs.length := by simp [← hexp]
      by_cases hax : a = x
      · refine ⟨14, by omega, ?_⟩
        execute [hpc, h0, h4, h7, h9, h5, h12, hx, hlen, haddr, ha, hc, hax]
        subst hax
        obtain ⟨hkeys₁, -, hkeys₂⟩ := List.pairwise_append.mp hkeys
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, rfl,
          (((((((hf.update _).update _).update _).update _).update _).update _).update _).update _,
          hB.update (by omega) _, xs ++ [a], ys, qs ++ [(a, c + 1)], by simp [hxy],
          by simpa using hys, by simp, by simp [h12], by simp; omega, ?_,
          List.pairwise_append.mpr ⟨hkeys₁, by simp, by simpa using hkeys₂⟩, ?_, ?_⟩
        · have := hO.set (2 * qs.length + 1) (c + 1)
          rw [show 1 + (2 * qs.length + 1) = 2 * (qs.length + 1) by omega,
            List.set_append_right _ _ (by omega)] at this
          simpa [flat_concat, hflq] using this
        · intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · exact hpos q (List.mem_append_left _ hq)
          · simp [List.mem_singleton.mp hq]
        · simp [← hexp, List.replicate_succ']
      · refine ⟨15, by omega, ?_⟩
        execute [hpc, h0, h4, h7, h9, h5, h12, hx, hlen, haddr, ha, hax]
        obtain ⟨-, -, hkeys₂⟩ := List.pairwise_append.mp hkeys
        have hax' : a < x := lt_of_le_of_ne (hbelow (a, c) (by simp)) hax
        obtain ⟨hkeys', hpos', hexp'⟩ := hnew fun q hq => by
          rcases List.mem_append.mp hq with hq | hq
          · exact (hkeys₂ q hq (a, c) (by simp)).trans hax'
          · simpa [List.mem_singleton.mp hq] using hax'
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, rfl,
          (((((((hf.update _).update _).update _).update _).update _).update _).update _).update _,
          (hB.update (by omega) _).update (by omega) _, xs ++ [x], ys, _, by simp [hxy],
          by simpa using hys, by simp, by simp; omega, by simp; omega, by
            rw [flat_concat, flat_concat]
            exact hO.append (by simp [hflq]; omega), hkeys', hpos', hexp'⟩
  refine entry.loop (b := 5) body ?_ (by omega)
  rintro s ⟨hpc, hf, hB, xs, ys, ps, hxy, hys, h5, h12, hle, hO, hkeys, hpos, hexp⟩
  obtain rfl := List.length_eq_zero_iff.mp hys
  rw [List.append_nil] at hxy
  subst hxy
  obtain ⟨h0, h1, h2, h3, h4, h7, h8, h9⟩ := hf
  refine ⟨5, le_rfl, ?_⟩
  execute [hpc, h0, h9, h5, h12, hR]
  refine ⟨by omega, by omega, ps, hkeys, hpos, hexp, hR ▸ hle, fun j hj => ?_⟩
  cases j with
  | zero => simp
  | succ j => simpa [Nat.add_comm] using hO j (by simpa using hj)

/-- The whole program, for a list `x` of `n` numbers below `(n + 2) ^ κ`. From position 0, with all
registers zero and `n` followed by `x` in the cells from 0 on, it reaches the end of its code with
the number `r ≤ n` of pairs in the encoding of `x`, followed by these pairs, in the cells from 0 on.
The bounds `4 * n + 3 ≤ S ≤ M`, `(n + 2) * (n + 2) ≤ M`, `κ < M` and `(n + 2) ^ κ < M` exclude
address errors and overflow. -/
private theorem program_within {κ M S : ℕ} {x : List ℕ} (hS : 4 * x.length + 3 ≤ S) (hM : S ≤ M)
    (hsq : (x.length + 2) * (x.length + 2) ≤ M) (hκM : κ < M) (hκ : (x.length + 2) ^ κ < M)
    (hx : ∀ a ∈ x, a < (x.length + 2) ^ κ) {mem : ℕ → ℕ} (hmem : Holds mem 0 (x.length :: x)) :
    Within (program κ) M S (κ * (47 * x.length + 43) + (21 * x.length + 19)) ⟨0, fun _ => 0, mem⟩
      fun s' => (program κ).length ≤ s'.pc ∧
        (runLengthMultiplicityEncoding x).length ≤ x.length ∧ Holds s'.mem 0
          ((runLengthMultiplicityEncoding x).length :: flat (runLengthMultiplicityEncoding x)) := by
  have h0 : mem 0 = x.length := by simpa using hmem 0 (by simp)
  have hA : Holds mem 1 x := fun j hj => by
    simpa [Nat.add_comm] using hmem (j + 1) (by simpa using hj)
  have setup : Within (program κ) M S 9 ⟨0, fun _ => 0, mem⟩ fun s =>
      s.pc = 9 ∧ Frame x.length ((x.length + 2) ^ (κ - κ)) κ s.reg ∧ Holds s.mem 1 x := by
    refine ⟨9, le_rfl, ?_⟩
    execute [h0]
    exact ⟨by omega, by omega, by omega, by omega, by omega, hκM, by omega, by omega, by omega,
      by simp [Frame]; omega, hA⟩
  obtain ⟨-, hperm, -, hvalue⟩ := radixSort_correct (digits x.length κ) x.toArray (by omega)
  have hsorted : (radixSort (digits x.length κ) x.toArray (by omega)).ret.toList.Pairwise
      (· ≤ ·) := hvalue.imp_of_mem fun {a b} ha hb hab => by
    rwa [ofDigits_digits (hx a (hperm.mem_iff.mp ha)),
      ofDigits_digits (hx b (hperm.mem_iff.mp hb))] at hab
  refine setup.trans (U := κ * (47 * x.length + 43) + (6 * x.length + 3) + (15 * x.length + 7)) ?_
    (by omega)
  rintro s ⟨hpc, hf, hA⟩
  refine (sort_within hS hM hsq hκ le_rfl rfl hpc hf hA).trans ?_ le_rfl
  rintro s ⟨hpc, hf, hB⟩
  refine (scan_within hS hM hperm.length_eq hsorted hpc hf hB).trans (U := 0) ?_ le_rfl
  rintro s ⟨hpc, ps, hkeys, hpos, hexp, hle, hO⟩
  have henc : runLengthMultiplicityEncoding x = ps :=
    (runLengthMultiplicityEncoding_eq_iff x ps).mpr
      ⟨hkeys, hpos, by simpa only [hexp] using ⟨hsorted, hperm⟩⟩
  rw [henc]
  exact ⟨0, le_rfl, by simp [program, hpc], hle, hO⟩

/-- If `w` is at least `2 * m` times the integer logarithm of `n + 2` and `m` is positive, then
`(n + 2) ^ m < 2 ^ w`. -/
private theorem pow_lt_two_pow {n m w : ℕ} (hm : 0 < m) (h : 2 * m * Nat.log 2 (n + 2) ≤ w) :
    (n + 2) ^ m < 2 ^ w := by
  have hlog : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by omega) (by omega)
  calc (n + 2) ^ m < (2 ^ (Nat.log 2 (n + 2) + 1)) ^ m :=
        Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by omega) _) hm.ne'
    _ = 2 ^ ((Nat.log 2 (n + 2) + 1) * m) := (pow_mul ..).symm
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by nlinarith)

/-- **Radix sorting with multiplicity extraction in linear time.** For every natural number
$\kappa$ there are a word-RAM program $P$ and natural numbers $c$ and $C$ with the following two
properties, in which $\log_2$ is rounded down to an integer.

1. For all $n$ and $w$ with $w \ge c \log_2 (n+2)$ one has $(n+2)^\kappa \le 2^w$ and
   $C(n+1) \le 2^w$: a word of $w$ bits holds every number below $(n+2)^\kappa$, and such words
   address $C(n+1)$ cells.
2. Let the word size $w(m)$ and the number $S(m)$ of memory cells at input size $m$ satisfy
   $m \le S(m) \le 2^{w(m)}$ for every $m$, as the word-RAM model requires, and let
   $x_0, \dots, x_{n-1}$ be $n \ge 0$ natural numbers, each below $(n+2)^\kappa$. The input consists
   of the $n+1$ words $n, x_0, \dots, x_{n-1}$. If $w(n+1) \ge c \log_2 (n+2)$ and
   $S(n+1) \ge C(n+1)$, then $P$ halts on this input after at most $C(n+1)$ instructions, and
   cells $0, 1, \dots, 2r$ then hold $r, k_1, c_1, \dots, k_r, c_r$, where
   $(k_1, c_1), \dots, (k_r, c_r)$ is the run-length multiplicity encoding of $x_0, \dots, x_{n-1}$.

The program depends only on $\kappa$, not on $n$, the numbers, the word size or the memory size.
Rounding the logarithm down only admits more word sizes, so all $w \ge c \log_2 (n+2)$ with the real
logarithm are covered. The lower bound on the memory does not restrict the word size: by the first
property it holds for the full address space of $2^{w(n+1)}$ cells. It is stated because the model
allows a memory of $n+1$ cells, whereas the output takes up to $2n+1$.

Source: [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
3rd ed. (§§8.2–8.3)][cormen2009clrs3] (not read; unverified), for counting sort and radix sort;
D. E. Knuth, *The Art of Computer Programming, Volume 3: Sorting and Searching*, 2nd ed.,
Addison-Wesley, 1998, §5.2.5 (not read; unverified), for radix sort. The program, its scan for the
runs and the bound on its instructions are derived here. -/
theorem exists_program_runLengthMultiplicityEncoding (κ : ℕ) :
    ∃ (P : List Instruction) (c C : ℕ),
      (∀ n w : ℕ, c * Nat.log 2 (n + 2) ≤ w → (n + 2) ^ κ ≤ 2 ^ w ∧ C * (n + 1) ≤ 2 ^ w) ∧
      ∀ w S : ℕ → ℕ, (∀ m, m ≤ S m ∧ S m ≤ 2 ^ w m) → ∀ x : List ℕ,
        (∀ a ∈ x, a < (x.length + 2) ^ κ) →
        c * Nat.log 2 (x.length + 2) ≤ w (x.length + 1) →
        C * (x.length + 1) ≤ S (x.length + 1) →
        ∃ t ≤ C * (x.length + 1), ∃ s : State (w (x.length + 1)) (S (x.length + 1)),
          RunsIn P w S (fun i : Fin (x.length + 1) => BitVec.ofNat _ (x.length :: x)[i]) t s ∧
          let pairs := runLengthMultiplicityEncoding x
          ∀ i v, (pairs.length :: pairs.flatMap fun p => [p.1, p.2])[i]? = some v →
            ∃ h : i < S (x.length + 1), (s.mem ⟨i, h⟩).toNat = v := by
  have hbound (n w : ℕ) (hw : 2 * (47 * κ + 22) * Nat.log 2 (n + 2) ≤ w) :
      (n + 2) ^ (47 * κ + 22) < 2 ^ w := pow_lt_two_pow (by omega) hw
  refine ⟨program κ, 2 * (47 * κ + 22), 47 * κ + 21, fun n w hw => ⟨?_, ?_⟩, ?_⟩
  · exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hbound n w hw).le
  · refine le_trans ?_ (hbound n w hw).le
    calc (47 * κ + 21) * (n + 1) ≤ (n + 2) ^ (47 * κ + 21) * (n + 2) :=
          Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (by omega)
      _ = (n + 2) ^ (47 * κ + 22) := (pow_succ ..).symm
  · intro w S hwS x hx hw hC
    have hlt := hbound x.length _ hw
    have hpow {m : ℕ} (hm : m ≤ 47 * κ + 22) : (x.length + 2) ^ m < 2 ^ w (x.length + 1) :=
      (Nat.pow_le_pow_right (by omega) hm).trans_lt hlt
    have hκ := hpow (m := κ) (by omega)
    have hn := hpow (m := 1) (by omega)
    rw [pow_one] at hn
    have hsq := hpow (m := 2) (by omega)
    have hS : 4 * x.length + 3 ≤ S (x.length + 1) := by nlinarith
    let mem (a : ℕ) : ℕ := if h : a < x.length + 1 then (x.length :: x)[a] else 0
    obtain ⟨t, ht, hrun⟩ := program_within (mem := mem) hS (hwS _).2 (by nlinarith)
      ((Nat.lt_pow_self (by omega)).trans hκ) hκ hx fun j hj => by
        rw [List.getElem?_eq_getElem hj, Nat.zero_add]
        exact congrArg some (dite_eq_left hj)
    have hmem (a : ℕ) : mem a < 2 ^ w (x.length + 1) := by
      dsimp only [mem]
      split
      · next h =>
        rcases List.mem_cons.mp (List.getElem_mem (l := x.length :: x) h) with h | h
        · rw [h]
          omega
        · exact (hx _ h).trans hκ
      · omega
    obtain ⟨s', hs', hb, -, hle, hO⟩ := After.runExact (by omega) (fun s h => h.1)
      ⟨fun _ => (Nat.zero_le _).trans_lt hκ, hmem⟩ hrun
    refine ⟨t, ht.trans (by nlinarith), toWords _ _ s', (runsIn_iff ..).mpr ⟨hwS, ?_⟩, ?_⟩
    · rw [← hs']
      congr 1
      simp only [toWords, State.mk.injEq, true_and, mem]
      refine ⟨rfl, funext fun a => ?_⟩
      by_cases h : a.val < x.length + 1 <;> simp [h]
    · intro pairs i v hi
      have hlen := (List.getElem?_eq_some_iff.mp hi).1
      have hi' : s'.mem i = v := by simpa [flat] using (hO i hlen).trans hi
      have hcount := length_flat pairs
      simp only [flat] at hcount
      simp only [List.length_cons, hcount, pairs] at hlen
      refine ⟨by omega, ?_⟩
      exact (BitVec.toNat_ofNat ..).trans ((Nat.mod_eq_of_lt (hb.2 i)).trans hi')

end Cslib.Algorithms.Lean.WordRAM
