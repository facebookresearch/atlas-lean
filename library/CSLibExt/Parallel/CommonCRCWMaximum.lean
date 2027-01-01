/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Parallel.CommonCRCWTime
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Maximum on a common CRCW PRAM

Each ordered pair has a processor. All writes to a given cell in one round agree, both when
marking strict losers and when reporting the winning value. The schedule includes the two
rounds needed to initialize the flags. -/

@[expose] public section

namespace Cslib.Parallel.PRAM.CommonMaximum

section Rounds

variable {A I : Type*} {p t : ℕ} {eval : I → (ℕ → A) → ℕ → A}
  {mem : ℕ → A} {regs : Fin p → ℕ → A} {post : (ℕ → A) → (Fin p → ℕ → A) → Prop}
  {rest : List (Fin p → (ℕ → A) → Option (UnitOp I))}

private def Reaches (eval : I → (ℕ → A) → ℕ → A)
    (code : List (Fin p → (ℕ → A) → Option (UnitOp I)))
    (mem : ℕ → A) (regs : Fin p → ℕ → A) (t : ℕ) (post : (ℕ → A) → (Fin p → ℕ → A) → Prop) : Prop :=
  ∃ out final work, CommonCRCWRun eval code mem regs out final t work ∧ post out final

-- A conditional write round preserves the registers, including those of idle processors.
private theorem write_round {act : Fin p → (ℕ → A) → Option (UnitOp I)}
    (guard : Fin p → Prop) [DecidablePred guard] (r : ℕ) (addr : Fin p → ℕ) (v : A)
    (ha : ∀ i, act i (regs i) = if guard i then some (.write r (addr i)) else none)
    (hv : ∀ i, guard i → regs i r = v)
    (next : ∀ mem' : ℕ → A, (∀ i, guard i → mem' (addr i) = v) →
      (∀ a, (∀ i, guard i → addr i ≠ a) → mem' a = mem a) →
      Reaches eval rest mem' regs t post) :
    Reaches eval (act :: rest) mem regs (t + 1) post := by
  let w : PramProg A p := {
    readAddr := fun _ => 0
    compute := fun i _ => if guard i then regs i r else regs i 0
    writeAddr := fun i => if guard i then some (addr i) else none }
  have hval (i : Fin p) (hi : guard i) : writeVal mem w i = v := by
    simp [writeVal, w, hi, hv i hi]
  have legal : CommonLegal mem w := by
    have active (a : ℕ) (i : Fin p) (hi : i ∈ writers w a) : guard i := by
      by_contra h
      simp [writers, w, h] at hi
    intro a i hi j hj
    exact (hval i (active a i hi)).trans (hval j (active a j hj)).symm
  have store (i : Fin p) (hi : guard i) : stepCRCW mem w (addr i) = v :=
    (stepCRCW_of_common mem legal (i := i) (by simp [w, hi])).trans (hval i hi)
  have keep (a : ℕ) (h : ∀ i, guard i → addr i ≠ a) : stepCRCW mem w a = mem a := by
    apply stepCRCW_of_no_writer
    intro i
    by_cases hi : guard i
    · simp [w, hi, h i hi]
    · simp [w, hi]
  obtain ⟨out, final, work, tail, hout⟩ := next _ store keep
  refine ⟨out, final, _, .cons (work := work) (writes := w) ?_ legal ?_, hout⟩
  · unfold w
    congr 1 <;> funext i <;> rw [ha] <;> split <;> rfl
  · convert tail using 1
    funext i
    rw [ha]
    by_cases hi : guard i <;> simp [hi]

private def silent (regs : Fin p → ℕ → A) : PramProg A p :=
  ⟨fun _ => 0, fun i _ => regs i 0, fun _ => none⟩

private theorem silent_step (mem : ℕ → A) (regs : Fin p → ℕ → A) :
    stepCRCW mem (silent regs) = mem :=
  funext fun _ => stepCRCW_of_no_writer mem fun _ => by simp [silent]

private theorem silent_legal (mem : ℕ → A) (regs : Fin p → ℕ → A) :
    CommonLegal mem (silent regs) := by
  intro a i hi
  simp [writers, silent] at hi

private theorem read_round (addr : Fin p → ℕ) (r : ℕ)
    (next : Reaches eval rest mem (fun i => Function.update (regs i) r (mem (addr i))) t post) :
    Reaches eval ((fun i _ => some (.read (addr i) r)) :: rest) mem regs (t + 1) post := by
  obtain ⟨out, final, work, tail, hout⟩ := next
  refine ⟨out, final, _, .cons (work := work) (writes := silent regs) rfl
    (silent_legal mem regs) ?_, hout⟩
  rw [silent_step]
  exact tail

private theorem local_round (op : I)
    (next : Reaches eval rest mem (fun i => eval op (regs i)) t post) :
    Reaches eval ((fun _ _ => some (.localOp op)) :: rest) mem regs (t + 1) post := by
  obtain ⟨out, final, work, tail, hout⟩ := next
  refine ⟨out, final, _, .cons (work := work) (writes := silent regs) rfl
    (silent_legal mem regs) ?_, hout⟩
  rw [silent_step]
  exact tail

end Rounds

/-- The two local instructions of the all-pairs maximum algorithm. -/
inductive Instruction where
  /-- Load the Boolean zero into register 2. -/
  | clear
  /-- Compare the input words in registers 0 and 1 and put the strict comparison in register 2. -/
  | compare

variable {α : Type*}

/-- Interpret a local instruction, changing only register 2. Boolean words are flags and
words of type `α` are data. A comparison of data uses one order test. A comparison with
a flag operand returns false. -/
def evaluate [LinearOrder α] (op : Instruction) (r : ℕ → Bool ⊕ α) : ℕ → Bool ⊕ α :=
  let b := match op, r 0, r 1 with
    | .compare, .inr a, .inr b => decide (a < b)
    | _, _, _ => false
  Function.update r 2 (.inl b)

/-- Final action of processor `(i,j)`. Only a diagonal processor with a zero flag in
register 2 writes the value of register 0 to the output. -/
def report (n : ℕ) (q : Fin (n * n)) (r : ℕ → Bool ⊕ α) : Option (UnitOp Instruction) :=
  let ij : Fin n × Fin n := finProdFinEquiv.symm q
  match r 2 with
  | .inl false => if ij.1 = ij.2 then some (.write 0 (n + n)) else none
  | _ => none

/-- Eight synchronous rounds on one processor per ordered pair. Inputs occupy addresses
`i < n`, flags occupy `n + i`, and the output address is `n + n`. After initialization each
processor reads its two inputs in separate rounds, compares them and marks the first position
if strictly smaller. The diagonal processors report positions whose flags are still zero. -/
def schedule (n : ℕ) : List (Fin (n * n) → (ℕ → Bool ⊕ α) → Option (UnitOp Instruction)) :=
  let ix := (finProdFinEquiv (m := n) (n := n)).symm
  [fun _ _ => some (.localOp .clear),
   fun q _ => some (.write 2 (n + (ix q).1.val)),
   fun q _ => some (.read (ix q).1.val 0),
   fun q _ => some (.read (ix q).2.val 1),
   fun _ _ => some (.localOp .compare),
   fun q r => match r 2 with
     | .inl true => some (.write 2 (n + (ix q).1.val))
     | _ => none,
   fun q _ => some (.read (n + (ix q).1.val) 2),
   report n]

variable [LinearOrder α] {n : ℕ}

private theorem run (hn : 1 ≤ n) (x : Fin n → α) (mem : ℕ → Bool ⊕ α)
    (regs : Fin (n * n) → ℕ → Bool ⊕ α) (hin : ∀ i : Fin n, mem i.val = .inr (x i))
    (k : Fin n) (hk : ∀ i, x i ≤ x k) :
    Reaches evaluate (schedule n) mem regs 8 fun out final =>
      out (n + n) = .inr (x k) ∧
      (∀ i : Fin n, out i.val = .inr (x i) ∧ out (n + i.val) = .inl (decide (x i < x k))) ∧
      ∀ i j : Fin n, let q := finProdFinEquiv (i, j)
        final q 0 = .inr (x i) ∧ report n q (final q) =
          if i = j ∧ x i = x k then some (.write 0 (n + n)) else none := by
  let ix := (finProdFinEquiv (m := n) (n := n)).symm
  have pair (i j : Fin n) : ix (finProdFinEquiv (i, j)) = (i, j) :=
    Equiv.symm_apply_apply _ _
  unfold schedule
  refine local_round Instruction.clear ?_
  refine write_round (fun _ => True) 2 (fun q => n + (ix q).1.val) (.inl false) ?_ ?_ ?_
  · intro q
    rfl
  · intro q _
    simp [evaluate]
  intro init store keep
  have zero (i : Fin n) : init (n + i.val) = .inl false := by
    simpa only [pair] using store (finProdFinEquiv (i, i)) trivial
  have input (i : Fin n) : init i.val = .inr (x i) := by
    rw [keep _ (by intros; omega), hin]
  refine read_round (fun q => (ix q).1.val) 0 ?_
  refine read_round (fun q => (ix q).2.val) 1 ?_
  refine local_round Instruction.compare ?_
  refine write_round (fun q => x (ix q).1 < x (ix q).2) 2 (fun q => n + (ix q).1.val)
    (.inl true) ?_ ?_ ?_
  · intro q
    by_cases h : x (ix q).1 < x (ix q).2 <;> simp [evaluate, input, h]
    rfl
  · intro q h
    simp [evaluate, input, h]
  intro marked mark unchanged
  have flags (i : Fin n) : marked (n + i.val) = .inl (decide (x i < x k)) := by
    by_cases hi : x i < x k
    · have h := mark (finProdFinEquiv (i, k)) (by simpa only [pair])
      simpa only [pair, hi, decide_true] using h
    · rw [unchanged, zero]
      · simp [hi]
      intro q hq heq
      have he : (ix q).1 = i := Fin.ext (Nat.add_left_cancel heq)
      rw [he] at hq
      exact hi (hq.trans_le (hk _))
  refine read_round (fun q => n + (ix q).1.val) 2 ?_
  refine write_round (fun q => (ix q).1 = (ix q).2 ∧ x (ix q).1 = x k) 0
    (fun _ => n + n) (.inr (x k)) ?_ ?_ ?_
  · intro q
    rcases (hk (ix q).1).eq_or_lt with h | h
    · simp [report, flags, h]
      rfl
    · simp [report, flags, h, h.ne]
  · intro q h
    simp [evaluate, input, h.2]
  intro out write retain
  refine ⟨out, _, _, .nil (Nat.mul_pos hn hn) _ _, ?_, ?_, ?_⟩
  · exact write (finProdFinEquiv (k, k)) (by simp only [pair, and_self])
  · intro i
    rw [retain i.val (by intros; omega), retain (n + i.val) (by intros; omega),
      unchanged i.val (by intros; omega), input, flags]
    exact ⟨rfl, rfl⟩
  · intro i j
    dsimp only
    rcases (hk i).eq_or_lt with h | h
    · simp [report, evaluate, pair, input, flags, h]
    · simp [report, evaluate, pair, input, flags, h, h.ne]

/-- On a nonempty array over a linearly ordered type, one data word per position, the common
CRCW schedule returns a greatest input in eight rounds on `n * n` processors with a unit-cost
comparison. The input words are preserved and each flag records whether its input is strictly
below the result. Initial flags, output and registers are unrestricted. Processor `(i,j)`
retains input `i` in register 0 and writes it to the common output exactly when `i = j` and
input `i` attains the maximum, so all tied maxima contribute.

Source: [D. R. Karger, *6.854 Advanced Algorithms: Parallel Algorithms* (PRAM, differences in
practice)][karger2020parallel] (not read; unverified)

Source: [U. Vishkin, *Thinking in Parallel: Some Basic Data-Parallel Algorithms and Techniques*
(§2.1, pp. 8–9, and §§8–8.1, pp. 52–54)][vishkin2010thinking] (not read; unverified)

Source: J. JáJá, *An Introduction to Parallel Algorithms*, Addison-Wesley, 1992
(background) (not read; unverified) -/
theorem common_crcw_maximum (hn : 1 ≤ n) (x : Fin n → α) (mem : ℕ → Bool ⊕ α)
    (regs : Fin (n * n) → ℕ → Bool ⊕ α) (hin : ∀ i : Fin n, mem i.val = .inr (x i)) :
    ∃ out final work m, CommonCRCWRun evaluate (schedule n) mem regs out final 8 work ∧
      IsGreatest (Set.range x) m ∧ out (n + n) = .inr m ∧
      (∀ i : Fin n, out i.val = .inr (x i) ∧ out (n + i.val) = .inl (decide (x i < m))) ∧
      ∀ i j : Fin n, let q := finProdFinEquiv (i, j)
        final q 0 = .inr (x i) ∧ report n q (final q) =
          if i = j ∧ x i = m then some (.write 0 (n + n)) else none := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ x ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hmax (i : Fin n) := hk i (Finset.mem_univ _)
  obtain ⟨out, final, work, hr, hout⟩ := run hn x mem regs hin k hmax
  refine ⟨out, final, work, x k, hr, ⟨⟨k, rfl⟩, ?_⟩, hout⟩
  rintro _ ⟨i, rfl⟩
  exact hmax i

end Cslib.Parallel.PRAM.CommonMaximum
