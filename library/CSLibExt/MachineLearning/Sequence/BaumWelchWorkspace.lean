/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sequence.SingleSweepBaumWelch
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# An indexed two-bank Baum–Welch forward sweep

The executable input is a rational-weight HMM on `Fin n`, a read-only observation accessor,
and `k` requested transition/emission tags. `T` is the last observation index, so `T = 0`
processes one symbol. The result is the active bank, including unnormalized count weights.
The iteration uses an old bank and an overwrite bank. It computes the new forward column
before counts: transitions inject the old forward value, and emissions inject the new one.

Source: Churbanov and Winters-Hilt, BMC Bioinformatics 9 (2008), 224,
<https://doi.org/10.1186/1471-2105-9-224>, Methods, "Forward sweep strategy explained",
Eqs. (3)–(6) and Theorem 1. The summands in the emission recurrence are added, as in the
proof of Theorem 1. The indexed bank machine and its resource accounting are introduced here.

## Storage model

A bank has a forward segment and a flat count segment; the two banks occupy distinct logical
addresses. The modeled allocation creates four segments, each of its final size. Indexing
and overwriting are RAM reads and writes; `Vector.set` is their value semantics, not an
assertion about Lean's physical allocation or copy-on-write behavior. The bank-role swap
moves only descriptors. Finite loops are counted loops (their Lean implementation uses
`Nat.fold` and `Fin.foldl`, which compile to tail-recursive loops). They do not retain a list of
indices, snapshots, or earlier banks. An observation and the HMM/tag accessors are read-only
inputs, with access modeled as atomic; input storage and the implementation of the accessors
are not part of the workspace.

The model reserves a fixed control block throughout the run: four segment descriptors,
one bank-role bit, four loop/address registers (time, destination, source, flat count index),
one symbol and two tag coordinates, and six accounting registers. There are four scalar
registers for a cell, sufficient for the running sum, temporary operand, term/product, and
injection. Products are evaluated in place and the dot product iterates a single accumulator.
The monitor records a high-water mark on allocation, writes, role changes, and transfer;
reads and scalar operations use the same reserved registers and do not allocate storage.
No operation accumulates a trace. The final command transfers the active bank, without a
copy, and releases the two inactive segments. This is a scalar/word workspace model, not a
bound on rational bit lengths, Lean stack/heap allocation, or full runtime. The dense inner
scan has no sparsity or out-degree assumption.
-/

public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace CSLibExt.MachineLearning.Sequence.BaumWelchWorkspace

open Cslib.MachineLearning.Sequence.HiddenMarkov
open Cslib.Algorithms.Lean (TimeM)

/-- A bank for `n` forward values and one count value per state for each of `k` tags. The count
address for a tag-state pair is its index in the product of the two finite index types.

Source: this bank layout is introduced here for the forward recurrences of Churbanov and
Winters-Hilt, BMC Bioinformatics 9:224 (2008), Methods, Eqs. (3)–(6). -/
structure Bank (n k : ℕ) where
  /-- The forward column. -/
  forward : Vector ℚ n
  /-- The flat count segment; the tag is the first coordinate of an address. -/
  counts : Vector ℚ (k * n)
  deriving Repr

/-- Read one forward (`none`) or tagged count (`some`) cell from a bank. The address is in bounds
by construction; a zero-weight cell is not an absent address.

Source: this indexed access is introduced here for the forward recurrences of Churbanov and
Winters-Hilt, BMC Bioinformatics 9:224 (2008), Methods, Eqs. (3)–(6). -/
def Bank.cell {n k : ℕ} (bank : Bank n k) (col : Option (Fin k)) (m : Fin n) : ℚ :=
  match col with
  | none => bank.forward.get m
  | some p => bank.counts.get (finProdFinEquiv (p, m))

/-- Workspace instrumentation for this RAM model. Reads are actual bank-cell reads, not accesses
through the read-only input accessors. Writes are individual cell overwrites, not allocation.
The allocation and release counters count segment allocations and releases.

Source: this instrumentation is introduced here for the forward sweep space bound of Churbanov
and Winters-Hilt, BMC Bioinformatics 9:224 (2008), Methods, Theorem 1. -/
structure Meter where
  /-- Segments allocated so far. -/
  allocated : ℕ
  /-- Segments released so far. -/
  released : ℕ
  /-- Bank-cell reads. -/
  reads : ℕ
  /-- Bank-cell overwrites. -/
  writes : ℕ
  /-- Completed changes of active bank. -/
  swaps : ℕ
  /-- Maximum live cell count observed so far, including the fixed registers. -/
  peak : ℕ
  deriving DecidableEq, Repr

/-- Fixed register reservation for the introduced scalar RAM model: four descriptors, a role bit,
four loop/address registers, a symbol and two tag coordinates, six counters, and four scalars.

Source: this fixed register count is introduced here for the forward sweep space bound of
Churbanov and Winters-Hilt, BMC Bioinformatics 9:224 (2008), Methods, Theorem 1. -/
def registerWords : ℕ := 4 + 1 + 4 + 3 + 6 + 4

private def Meter.sample (m : Meter) (storage : ℕ) : Meter :=
  { m with peak := max m.peak (storage + registerWords) }

private def Bank.storage {n k : ℕ} (b : Bank n k) : ℕ :=
  b.forward.toArray.size + b.counts.toArray.size

@[simp] private theorem Bank.storage_eq {n k : ℕ} (b : Bank n k) : b.storage = n + k * n := by
  simp [Bank.storage]

private def emptyBank (n k : ℕ) : Bank n k := ⟨Vector.replicate n 0, Vector.replicate (k * n) 0⟩

private structure Machine (n k : ℕ) where
  old : Bank n k
  next : Bank n k
  -- Physical bank identities, represented by which of the two banks is active.
  side : Bool
  meter : Meter

private def allocate (n k : ℕ) : Machine n k :=
  let a := emptyBank n k
  let b := emptyBank n k
  let m : Meter := ⟨0, 0, 0, 0, 0, 0⟩
  let m := ({ m with allocated := m.allocated + 2 } : Meter).sample a.storage
  let m := ({ m with allocated := m.allocated + 2 } : Meter).sample (a.storage + b.storage)
  ⟨a, b, false, m⟩

private def swap {n k : ℕ} (s : Machine n k) : Machine n k :=
  ⟨s.next, s.old, !s.side,
    ({ s.meter with swaps := s.meter.swaps + 1 } : Meter).sample
      (s.next.storage + s.old.storage)⟩

-- Count actual reads at their value-producing instructions.
private def load {n k : ℕ} (b : Bank n k) (c : Option (Fin k)) (m : Fin n) : TimeM ℕ ℚ :=
  ⟨b.cell c m, 1⟩

private def carry {n k : ℕ} {O : Type*} (h : HMM (Fin n) O ℚ) (o : O)
    (old : Bank n k) (col : Option (Fin k)) (m : Fin n) : TimeM ℕ ℚ :=
  let dot := Fin.foldl n (fun (a : TimeM ℕ ℚ) i =>
    let v := load old col i
    ⟨a.ret + v.ret * h.trans i m, a.time + v.time⟩) ⟨0, 0⟩
  ⟨dot.ret * h.emit m o, dot.time⟩

private def initialForward {n : ℕ} {O : Type*} (h : HMM (Fin n) O ℚ) (o : O) (m : Fin n) :
    TimeM ℕ ℚ := ⟨h.init m * h.emit m o, 0⟩

private def initialCount {n k : ℕ} {O : Type*} [DecidableEq O]
    (o : O) (tag : Fin k → (Fin n × Fin n) ⊕ (Fin n × O)) (new : Vector ℚ n)
    (p : Fin k) (m : Fin n) : TimeM ℕ ℚ :=
  match tag p with
  | .inl _ => ⟨0, 0⟩
  | .inr (i, γ) => if i = m ∧ γ = o then ⟨new.get m, 1⟩ else ⟨0, 0⟩

private def updateCount {n k : ℕ} {O : Type*} [DecidableEq O]
    (h : HMM (Fin n) O ℚ) (o : O) (tag : Fin k → (Fin n × Fin n) ⊕ (Fin n × O))
    (old : Bank n k) (new : Vector ℚ n) (p : Fin k) (m : Fin n) : TimeM ℕ ℚ :=
  let prev := carry h o old (some p) m
  let injection : TimeM ℕ ℚ := match tag p with
    | .inl (i, j) => if m = j then
        let v := load old none i
        ⟨v.ret * h.trans i m * h.emit m o, v.time⟩
      else ⟨0, 0⟩
    | .inr (i, γ) => if i = m ∧ γ = o then ⟨new.get m, 1⟩ else ⟨0, 0⟩
  ⟨injection.ret + prev.ret, injection.time + prev.time⟩

-- Only the overwritten segment is passed as mutable loop state; `other` counts the
-- other three allocated segments. `f` reads only the other segments or read-only inputs.
private def overwriteAt {s q : ℕ} (other : ℕ) (address : Fin q → Fin s)
    (f : Fin q → TimeM ℕ ℚ) (xs : Vector ℚ s) (m : Meter) : Vector ℚ s × Meter :=
  Fin.foldl q (fun (a : Vector ℚ s × Meter) i =>
    let x := f i
    let j := address i
    let m := { a.2 with reads := a.2.reads + x.time, writes := a.2.writes + 1 }
    (a.1.set j.val x.ret j.isLt, m.sample (a.1.toArray.size + other))) (xs, m)

private def overwrite {s : ℕ} (other : ℕ) (f : Fin s → TimeM ℕ ℚ)
    (xs : Vector ℚ s) (m : Meter) : Vector ℚ s × Meter :=
  overwriteAt other id f xs m

private def fill {n k : ℕ} (s : Machine n k) (fw : Fin n → TimeM ℕ ℚ)
    (ct : Vector ℚ n → Fin k → Fin n → TimeM ℕ ℚ) : Machine n k :=
  let (nextFw, m) := overwrite (s.old.storage + s.next.counts.toArray.size) fw
    s.next.forward s.meter
  let (nextCount, m) := overwrite (s.old.storage + nextFw.toArray.size) (fun a =>
    let (p, i) := (finProdFinEquiv : Fin k × Fin n ≃ Fin (k * n)).symm a
    ct nextFw p i) s.next.counts m
  { s with next := ⟨nextFw, nextCount⟩, meter := m }

private def startSweep {n k : ℕ} {O : Type*} [DecidableEq O]
    (h : HMM (Fin n) O ℚ) (o : O) (tag : Fin k → (Fin n × Fin n) ⊕ (Fin n × O)) : Machine n k :=
  swap (fill (allocate n k) (initialForward h o) (initialCount o tag))

private def step {n k : ℕ} {O : Type*} [DecidableEq O]
    (h : HMM (Fin n) O ℚ) (o : O) (tag : Fin k → (Fin n × Fin n) ⊕ (Fin n × O))
    (s : Machine n k) : Machine n k :=
  swap (fill s (carry h o s.old none) (updateCount h o tag s.old))

private def loop {n k : ℕ} {O : Type*} [DecidableEq O]
    (h : HMM (Fin n) O ℚ) (x : ℕ → O) (tag : Fin k → (Fin n × Fin n) ⊕ (Fin n × O))
    (T : ℕ) : Machine n k :=
  Nat.fold T (fun t _ s => step h (x (t + 1)) tag s) (startSweep h (x 0) tag)

/-- The result transfers the active bank rather than copying it. The model's inactive segments
have been released at this point.

Source: this result layout is introduced here for the forward sweep of Churbanov and
Winters-Hilt, BMC Bioinformatics 9:224 (2008), Methods, Eqs. (3)–(6) and Theorem 1. -/
structure Result (n k : ℕ) where
  /-- The transferred bank at the last observation. -/
  bank : Bank n k
  /-- Whether the second allocated bank was active at transfer. -/
  secondBank : Bool
  /-- Footprint and operation counts, including final release. -/
  meter : Meter
  deriving Repr

private def transfer {n k : ℕ} (s : Machine n k) : Result n k :=
  ⟨s.old, s.side, ({ s.meter with released := s.meter.released + 2 } : Meter).sample
    s.old.storage⟩

/-- Execute the dense rational forward sweep through `x T` (including `x 0`), tracking the supplied
transition and emission tags in the same bank. Read-only input accessors supply observations,
weights and tags. There is no normalization or positivity requirement. The output contains the
last forward column and unnormalized counts, not an EM parameter update.

Source: Churbanov and Winters-Hilt, BMC Bioinformatics 9:224 (2008), Methods, Eqs. (3)–(6).
The rational indexed execution is introduced here. -/
def run {n k : ℕ} {O : Type*} [DecidableEq O]
    (h : HMM (Fin n) O ℚ) (x : ℕ → O) (tag : Fin k → (Fin n × Fin n) ⊕ (Fin n × O))
    (T : ℕ) : Result n k :=
  transfer (loop h x tag T)

private theorem overwriteAt_get {s q : ℕ} (other : ℕ) (address : Fin q → Fin s)
    (ha : Function.Injective address) (f : Fin q → TimeM ℕ ℚ) (xs : Vector ℚ s) (m : Meter)
    (i : Fin q) : (overwriteAt other address f xs m).1.get (address i) = (f i).ret := by
  induction q with
  | zero => exact Fin.elim0 i
  | succ q ih =>
    unfold overwriteAt
    rw [Fin.foldl_succ_last]
    let prev := overwriteAt other (address ∘ Fin.castSucc) (f ∘ Fin.castSucc) xs m
    let last := address (Fin.last q)
    change (prev.1.set last.val (f (Fin.last q)).ret last.isLt).get (address i) = _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Vector.getElem_set_self _
    · have hne : (address (Fin.last q)).val ≠ (address j.castSucc).val := by
        intro e
        have hv := congrArg Fin.val (ha (Fin.ext e))
        simp only [Fin.val_last, Fin.val_castSucc] at hv
        omega
      change (prev.1.set last.val (f (Fin.last q)).ret last.isLt)[(address j.castSucc).val] = _
      rw [Vector.getElem_set_ne _ _ hne]
      exact ih (address ∘ Fin.castSucc) (ha.comp (Fin.castSucc_injective q))
        (f ∘ Fin.castSucc) j

private theorem overwrite_get {s : ℕ} (other : ℕ) (f : Fin s → TimeM ℕ ℚ)
    (xs : Vector ℚ s) (m : Meter) (i : Fin s) :
    (overwrite other f xs m).1.get i = (f i).ret :=
  overwriteAt_get other id Function.injective_id f xs m i

private theorem fill_forward {n k : ℕ} (s : Machine n k) (fw : Fin n → TimeM ℕ ℚ)
    (ct : Vector ℚ n → Fin k → Fin n → TimeM ℕ ℚ) (m : Fin n) :
    (fill s fw ct).next.forward.get m = (fw m).ret := by
  exact overwrite_get _ _ _ _ m

private theorem fill_counts {n k : ℕ} (s : Machine n k) (fw : Fin n → TimeM ℕ ℚ)
    (ct : Vector ℚ n → Fin k → Fin n → TimeM ℕ ℚ) (p : Fin k) (m : Fin n) :
    (fill s fw ct).next.cell (some p) m = (ct (fill s fw ct).next.forward p m).ret := by
  unfold fill Bank.cell
  dsimp only
  rw [overwrite_get, Equiv.symm_apply_apply]

private theorem foldDot_ret {n : ℕ} (f : Fin n → TimeM ℕ ℚ) (a : TimeM ℕ ℚ) :
    (Fin.foldl n (fun s i => (⟨s.ret + (f i).ret, s.time + (f i).time⟩ : TimeM ℕ ℚ)) a).ret =
      a.ret + ∑ i, (f i).ret := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
    change (Fin.foldl n (fun s i =>
      (⟨s.ret + (f i.castSucc).ret, s.time + (f i.castSucc).time⟩ : TimeM ℕ ℚ)) a).ret +
        (f (Fin.last n)).ret = _
    rw [ih, add_assoc]

private theorem carry_ret {n k : ℕ} {O : Type*} (h : HMM (Fin n) O ℚ) (o : O)
    (old : Bank n k) (c : Option (Fin k)) (m : Fin n) :
    (carry h o old c m).ret = (∑ i, old.cell c i * h.trans i m) * h.emit m o := by
  unfold carry
  change (Fin.foldl n (fun a i =>
    (⟨a.ret + (old.cell c i * h.trans i m), a.time + 1⟩ : TimeM ℕ ℚ)) ⟨0, 0⟩).ret *
      h.emit m o = _
  simp only [foldDot_ret (f := fun i => ⟨old.cell c i * h.trans i m, 1⟩), zero_add]

private theorem loop_zero {n k : ℕ} {O : Type*} [DecidableEq O]
    (h : HMM (Fin n) O ℚ) (x : ℕ → O) (tag : Fin k → (Fin n × Fin n) ⊕ (Fin n × O)) :
    loop h x tag 0 = startSweep h (x 0) tag := by simp [loop]

private theorem loop_succ {n k : ℕ} {O : Type*} [DecidableEq O]
    (h : HMM (Fin n) O ℚ) (x : ℕ → O) (tag : Fin k → (Fin n × Fin n) ⊕ (Fin n × O))
    (T : ℕ) : loop h x tag (T + 1) = step h (x (T + 1)) tag (loop h x tag T) := by
  simp only [loop, Nat.fold_succ]

/-- The real interpretation of the same rational initial, transition and emission weights.

Source: this arithmetic bridge is introduced here for the forward recurrences of Churbanov
and Winters-Hilt, BMC Bioinformatics 9:224 (2008), Methods, Eqs. (3)–(6). -/
noncomputable def realModel {n : ℕ} {O : Type*} (h : HMM (Fin n) O ℚ) : HMM (Fin n) O ℝ :=
  ⟨fun s => h.init s, fun s m => h.trans s m, fun s o => h.emit s o⟩

private theorem carry_cast {n k : ℕ} {O : Type*} (h : HMM (Fin n) O ℚ) (o : O)
    (bank : Bank n k) (c : Option (Fin k)) (m : Fin n) :
    ((carry h o bank c m).ret : ℝ) =
      (∑ i, (bank.cell c i : ℝ) * (realModel h).trans i m) * (realModel h).emit m o := by
  rw [carry_ret]
  push_cast
  rfl

open CSLibExt.MachineLearning.Sequence.SingleSweepBaumWelch (sweep)

private theorem loop_eq_sweep {n k : ℕ} {O : Type*} [DecidableEq O]
    (h : HMM (Fin n) O ℚ) (x : ℕ → O) (tag : Fin k → (Fin n × Fin n) ⊕ (Fin n × O))
    (T : ℕ) (c : Option (Fin k)) (m : Fin n) :
    ((loop h x tag T).old.cell c m : ℝ) =
      sweep (realModel h) x (fun _ => Finset.univ) tag T c m := by
  induction T generalizing c m with
  | zero =>
    rw [loop_zero]
    let z := fill (allocate n k) (initialForward h (x 0)) (initialCount (x 0) tag)
    change (z.next.cell c m : ℝ) = _
    have hf (i : Fin n) : z.next.forward.get i = (initialForward h (x 0) i).ret :=
      fill_forward _ _ _ i
    cases c with
    | none =>
      change (z.next.forward.get m : ℝ) = _
      rw [hf]
      simp [initialForward, sweep, realModel]
    | some p =>
      have hc : z.next.cell (some p) m = (initialCount (x 0) tag z.next.forward p m).ret :=
        fill_counts _ _ _ p m
      rw [hc]
      cases ht : tag p with
      | inl z => simp [initialCount, sweep, ht]
      | inr z =>
        rcases z with ⟨i, γ⟩
        by_cases hi : i = m <;> by_cases hg : γ = x 0 <;>
          simp [initialCount, sweep, ht, hi, hg, hf, initialForward, realModel]
  | succ T ih =>
    rw [loop_succ]
    let s := loop h x tag T
    let z := fill s (carry h (x (T + 1)) s.old none) (updateCount h (x (T + 1)) tag s.old)
    have hold (c) (i) : (s.old.cell c i : ℝ) =
        sweep (realModel h) x (fun _ => Finset.univ) tag T c i := ih c i
    have hcarry (c) (i) : ((carry h (x (T + 1)) s.old c i).ret : ℝ) =
        (∑ j, sweep (realModel h) x (fun _ => Finset.univ) tag T c j *
          (realModel h).trans j i) * (realModel h).emit i (x (T + 1)) := by
      simp only [carry_cast, hold]
    have hnew (i) : (z.next.forward.get i : ℝ) =
        sweep (realModel h) x (fun _ => Finset.univ) tag (T + 1) none i := by
      have hf := fill_forward s (carry h (x (T + 1)) s.old none)
        (updateCount h (x (T + 1)) tag s.old) i
      change z.next.forward.get i = _ at hf
      rw [hf, hcarry, sweep]
    change (z.next.cell c m : ℝ) = _
    cases c with
    | none => exact hnew m
    | some p =>
      have hc := fill_counts s (carry h (x (T + 1)) s.old none)
        (updateCount h (x (T + 1)) tag s.old) p m
      change z.next.cell (some p) m =
        (updateCount h (x (T + 1)) tag s.old z.next.forward p m).ret at hc
      rw [hc, sweep]
      cases ht : tag p with
      | inl e =>
        rcases e with ⟨i, j⟩
        by_cases hj : m = j <;>
          simp [updateCount, ht, hj, load, hcarry, hold, realModel]
      | inr e =>
        rcases e with ⟨i, γ⟩
        by_cases hi : i = m <;> by_cases hg : γ = x (T + 1) <;>
          simp [updateCount, ht, hi, hg, hcarry, hnew, sweep]

/-- Every cell of the transferred bank, cast from exact rationals to reals, is the corresponding
cell of the established dense mixed sweep at time `T`. The time index is zero-based; this
statement about unnormalized weights needs no positivity hypothesis.
Source: Churbanov–Winters-Hilt (2008), Eqs. (3)–(6); the machine refinement is proved here. -/
theorem run_eq_sweep {n k : ℕ} {O : Type*} [DecidableEq O]
    (h : HMM (Fin n) O ℚ) (x : ℕ → O) (tag : Fin k → (Fin n × Fin n) ⊕ (Fin n × O))
    (T : ℕ) (c : Option (Fin k)) (m : Fin n) :
    ((run h x tag T).bank.cell c m : ℝ) =
      sweep (realModel h) x (fun _ => Finset.univ) tag T c m :=
  loop_eq_sweep h x tag T c m

/-- The executable forward and tagged count columns agree with the existing real forward and
weighted path sums for the same weights. No likelihood division is performed, even when
all joint weights vanish.

Source: Churbanov and Winters-Hilt, BMC Bioinformatics 9:224 (2008), Methods, Eqs. (3)–(6)
and Theorem 1. The identification of the rational program with the real path sums is proved here. -/
theorem run_path_sums {n k : ℕ} {O : Type*} [DecidableEq O]
    (h : HMM (Fin n) O ℚ) (x : ℕ → O) (tag : Fin k → (Fin n × Fin n) ⊕ (Fin n × O))
    (T : ℕ) (m : Fin n) :
    ((run h x tag T).bank.cell none m : ℝ) = forward (realModel h) x T m ∧
      (∀ p i j, tag p = .inl (i, j) →
        ((run h x tag T).bank.cell (some p) m : ℝ) =
          Cslib.MachineLearning.Sequence.BaumWelch.transPathSum (realModel h) x i j T m) ∧
      (∀ p i γ, tag p = .inr (i, γ) →
        ((run h x tag T).bank.cell (some p) m : ℝ) =
          Cslib.MachineLearning.Sequence.BaumWelch.emitPathSum (realModel h) x i γ T m) := by
  obtain ⟨hf, ht, he⟩ := SingleSweepBaumWelch.sweep_correct (realModel h) x
    (fun _ => Finset.univ) (by simp) tag T
  exact ⟨(run_eq_sweep h x tag T none m).trans (congrFun hf m),
    fun p i j hp => (run_eq_sweep h x tag T (some p) m).trans (congrFun (ht p i j hp) m),
    fun p i γ hp => (run_eq_sweep h x tag T (some p) m).trans (congrFun (he p i γ hp) m)⟩

private theorem overwriteAt_meter {s q : ℕ} (other : ℕ) (addr : Fin q → Fin s)
    (f : Fin q → TimeM ℕ ℚ) (xs : Vector ℚ s) (m : Meter) {cap : ℕ}
    (hm : m.peak = cap) (hs : s + other + registerWords ≤ cap) :
    let out := (overwriteAt other addr f xs m).2
    out.peak = cap ∧ out.allocated = m.allocated ∧ out.released = m.released ∧
      out.swaps = m.swaps ∧ out.writes = m.writes + q := by
  induction q with
  | zero => simp [overwriteAt, hm]
  | succ q ih =>
    unfold overwriteAt
    rw [Fin.foldl_succ_last]
    have hp := ih (addr ∘ Fin.castSucc) (f ∘ Fin.castSucc)
    dsimp only at hp
    let prev := overwriteAt other (addr ∘ Fin.castSucc) (f ∘ Fin.castSucc) xs m
    change prev.2.peak = cap ∧ prev.2.allocated = m.allocated ∧
      prev.2.released = m.released ∧ prev.2.swaps = m.swaps ∧ prev.2.writes = m.writes + q at hp
    obtain ⟨hpeak, ha, hr, hswap, hw⟩ := hp
    let m' : Meter := { prev.2 with
      reads := prev.2.reads + (f (Fin.last q)).time
      writes := prev.2.writes + 1 }
    change (m'.sample (prev.1.toArray.size + other)).peak = cap ∧
      (m'.sample (prev.1.toArray.size + other)).allocated = m.allocated ∧
      (m'.sample (prev.1.toArray.size + other)).released = m.released ∧
      (m'.sample (prev.1.toArray.size + other)).swaps = m.swaps ∧
      (m'.sample (prev.1.toArray.size + other)).writes = m.writes + (q + 1)
    have hcap : s + (other + registerWords) ≤ cap := by simpa [Nat.add_assoc] using hs
    simp [m', Meter.sample, hpeak, ha, hr, hswap, hw, Nat.add_assoc, max_eq_left hcap]

private def cap (n k : ℕ) : ℕ := 2 * (n + k * n) + registerWords

private theorem fill_meter {n k : ℕ} (s : Machine n k) (fw : Fin n → TimeM ℕ ℚ)
    (ct : Vector ℚ n → Fin k → Fin n → TimeM ℕ ℚ) (hp : s.meter.peak = cap n k) :
    let out := (fill s fw ct).meter
    out.peak = cap n k ∧ out.allocated = s.meter.allocated ∧
      out.released = s.meter.released ∧ out.swaps = s.meter.swaps ∧
      out.writes = s.meter.writes + (n + k * n) := by
  let a := overwrite (s.old.storage + s.next.counts.toArray.size) fw s.next.forward s.meter
  have h₁ := overwriteAt_meter (s.old.storage + s.next.counts.toArray.size) id fw
    s.next.forward s.meter hp (by simp [cap]; omega)
  change a.2.peak = cap n k ∧ a.2.allocated = s.meter.allocated ∧
    a.2.released = s.meter.released ∧ a.2.swaps = s.meter.swaps ∧
    a.2.writes = s.meter.writes + n at h₁
  let f := fun i => let (p, m) := (finProdFinEquiv : Fin k × Fin n ≃ Fin (k * n)).symm i
                   ct a.1 p m
  have h₂ := overwriteAt_meter (s.old.storage + a.1.toArray.size) id f s.next.counts a.2
    h₁.1 (by simp [cap]; omega)
  obtain ⟨hp₂, ha₂, hr₂, hs₂, hw₂⟩ := h₂
  exact ⟨hp₂, ha₂.trans h₁.2.1, hr₂.trans h₁.2.2.1, hs₂.trans h₁.2.2.2.1,
    (hw₂.trans (congrArg (· + k * n) h₁.2.2.2.2)).trans (Nat.add_assoc _ _ _)⟩

private def Accounting (n k completed : ℕ) (m : Meter) : Prop :=
  m.peak = cap n k ∧ m.allocated = 4 ∧ m.released = 0 ∧
    m.swaps = completed ∧ m.writes = completed * (n + k * n)

private theorem allocate_accounting (n k : ℕ) : Accounting n k 0 (allocate n k).meter := by
  simp [Accounting, allocate, Meter.sample, cap, Nat.two_mul]

private theorem fill_swap_accounting {n k t : ℕ} (s : Machine n k)
    (fw : Fin n → TimeM ℕ ℚ) (ct : Vector ℚ n → Fin k → Fin n → TimeM ℕ ℚ)
    (hs : Accounting n k t s.meter) : Accounting n k (t + 1) (swap (fill s fw ct)).meter := by
  obtain ⟨hp, ha, hr, hswap, hw⟩ := hs
  obtain ⟨hp₁, ha₁, hr₁, hs₁, hw₁⟩ := fill_meter s fw ct hp
  have hh : (n + k * n) + (n + k * n) + registerWords = cap n k := by
    unfold cap
    omega
  simp [Accounting, swap, Meter.sample, hp₁, ha₁, hr₁, hs₁, hw₁, ha, hr, hswap, hw, hh,
    Nat.succ_mul]

private theorem loop_accounting {n k : ℕ} {O : Type*} [DecidableEq O]
    (h : HMM (Fin n) O ℚ) (x : ℕ → O) (tag : Fin k → (Fin n × Fin n) ⊕ (Fin n × O))
    (T : ℕ) : Accounting n k (T + 1) (loop h x tag T).meter := by
  induction T with
  | zero =>
    rw [loop_zero]
    exact fill_swap_accounting _ _ _ (allocate_accounting n k)
  | succ T ih =>
    rw [loop_succ]
    exact fill_swap_accounting _ _ _ ih

/-- The measured maximum number of live cells is twice the size of the indexed slice plus the
fixed register reservation. The run allocates four segments once, releases the two inactive
segments on transfer, overwrites every cell once per symbol, and swaps roles once per symbol.
This counts the high-water mark of the operations in the introduced RAM model, not heap bytes
or arithmetic precision. The proof covers initialization and every prefix of each write loop.
Source: Churbanov–Winters-Hilt (2008), forward sweep space bound. The indexed accounting
is introduced here. -/
theorem run_workspace {n k : ℕ} {O : Type*} [DecidableEq O]
    (h : HMM (Fin n) O ℚ) (x : ℕ → O) (tag : Fin k → (Fin n × Fin n) ⊕ (Fin n × O))
    (T : ℕ) :
    let m := (run h x tag T).meter
    m.peak = 2 * (n + k * n) + registerWords ∧ m.allocated = 4 ∧ m.released = 2 ∧
      m.swaps = T + 1 ∧ m.writes = (T + 1) * (n + k * n) := by
  obtain ⟨hp, ha, hr, hs, hw⟩ := loop_accounting h x tag T
  have hcap : n + k * n + registerWords ≤ 2 * (n + k * n) + registerWords := by omega
  simp [run, transfer, Meter.sample, hp, ha, hr, hs, hw, cap, max_eq_left hcap]

end CSLibExt.MachineLearning.Sequence.BaumWelchWorkspace
