/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.IdealCache
public import CSLibExt.Computability.Decidability.RAMMachines
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Work, cache complexity, and cache obliviousness

A unit-cost RAM computation supplies the ordered word addresses read or written at each step.
RAM work counts steps, including steps with no word accesses; the ideal cache is fed the
concatenated address list. Work and misses are defined per completed execution. How to combine
inputs of one size (for example, by taking a worst case) is left to the caller.

The trace instruments the existing canonical RAM: instructions receive no free input
preprocessor and each instruction touches at most two data words. The input is supplied
already resident, with the length at address zero followed by the payload. Reading the
length is a data-word access and the instruction that reads it counts toward work.
Instruction fetches and accumulator accesses are not sent to the data cache. The model
counts unit-cost RAM instructions, not bit costs or the running time of the Lean interpreter.

## References

* Matteo Frigo, Charles E. Leiserson, Harald Prokop, and Sridhar Ramachandran,
  *Cache-Oblivious Algorithms*, ACM Transactions on Algorithms 8(1), Article 4 (2012),
  §1, pp. 4:2–4:3, Fig. 1 and assumption (1); first published in FOCS 1999, pp. 285–297.
* Harald Prokop, *Cache-Oblivious Algorithms*, S.M. thesis, MIT, 1999, §1, pp. 9–12,
  Fig. 1-1 and assumption (1.1).
-/

public section

namespace Cslib.Algorithms.Lean.IdealCache

open Asymptotics Filter OfflineCaching
open Cslib.Decidability
open scoped Asymptotics

variable {Index : Type*}

/-- **Data-word accesses of a RAM step.** The accesses are in issue order, with repeats
retained. A single canonical RAM instruction can touch at most two data words: an indirect
access reads the address register before reading or writing its target. The accumulator and
instruction stream are not part of data memory. -/
structure RAMStepAccesses where
  /-- Data-word addresses, in order. -/
  words : List ℕ
  /-- At most two word accesses, including address indirection. -/
  length_le_two : words.length ≤ 2

private def operandWords (s : RAMState) : RAMAddr → RAMStepAccesses
  | .imm _ => ⟨[], by decide⟩
  | .dir a => ⟨[a], by simp⟩
  | .ind a => ⟨[a, s.regs a], by simp⟩

private def instructionWords (s : RAMState) : RAMInstr → RAMStepAccesses
  | .load a | .add a | .sub a => operandWords s a
  | .store (.dir a) => ⟨[a], by simp⟩
  | .store (.ind a) => ⟨[a, ramDestIndex s (.ind a)], by simp⟩
  | .jump _ | .jz _ | .halt => ⟨[], by decide⟩

/-- **Cache-aware and cache-oblivious algorithms.** In the canonical RAM model, an oblivious
algorithm is a fixed program. An aware algorithm may select its program using the cache size
and line length, modelling parameters that can be set at compile time or supplied to code at
run time. Selection sees only the configuration, not the input words. No optimality of the
selection is assumed. Both variants start from the same fixed input layout; all subsequent
input processing consists of RAM steps.

Source: Matteo Frigo, Charles E. Leiserson, Harald Prokop, and Sridhar Ramachandran,
*Cache-Oblivious Algorithms*, ACM Transactions on Algorithms 8(1), Article 4 (2012),
§1, pp. 4:2–4:3. -/
inductive CacheAlgorithm where
  | oblivious (program : List RAMInstr)
  | aware (tune : Config → List RAMInstr)

private def CacheAlgorithm.program (algorithm : CacheAlgorithm) (C : Config) : List RAMInstr :=
  match algorithm with
  | .oblivious p => p
  | .aware tune => tune C

private def traceFrom (p : List RAMInstr) : ℕ → RAMState → Option (List RAMStepAccesses)
  | 0, s => if p.length ≤ s.pc then some [] else none
  | fuel + 1, s =>
    match p[s.pc]? with
    | none => some []
    | some instr => List.cons (instructionWords s instr) <$> traceFrom p fuel (ramStep p s)

/-- **Completed RAM step trace.** Execute the selected program for at most `fuel` unit-cost
instructions. The input is already resident: word `0` holds the input length, and words
`1` through that length hold the payload in order. Other data words, the accumulator, and
the PC initially hold zero. Initial placement is not an instruction. Reading the length
uses a data-word access, and its instruction counts toward work just like any other.
An out-of-range PC means the execution has halted. Each dispatched instruction, including
`halt`, contributes one entry (possibly with no addresses). If the budget expires before
halting, return `none`. An empty program returns the empty trace even with budget zero. -/
def CacheAlgorithm.trace (algorithm : CacheAlgorithm) (C : Config) (input : List ℕ)
    (fuel : ℕ) : Option (List RAMStepAccesses) :=
  traceFrom (algorithm.program C) fuel (ramInit (input.length :: input))

/- Selecting an aware program and running it is the same as running that fixed program. -/
theorem CacheAlgorithm.trace_aware (tune : Config → List RAMInstr) (C : Config)
    (input : List ℕ) (fuel : ℕ) :
    (aware tune).trace C input fuel = (oblivious (tune C)).trace C input fuel := by
  simp only [trace, program]

/-- **Oblivious traces are configuration-independent.** For the same input and step budget,
the entire list of per-instruction addresses (and hence its concatenation) for a fixed program
is independent of the cache configuration, including the case of no completed trace. -/
theorem CacheAlgorithm.trace_oblivious (p : List RAMInstr) (C D : Config)
    (input : List ℕ) (fuel : ℕ) : (oblivious p).trace C input fuel =
      (oblivious p).trace D input fuel := by
  simp only [trace, program]

private theorem traceFrom_loads (ops : List (Option ℕ)) (p : List RAMInstr) (s : RAMState)
    (hs : s.pc = p.length) (fuel : ℕ) :
    traceFrom (p ++ ops.map (fun a => .load (a.elim (.imm 0) .dir))) fuel s =
      if ops.length ≤ fuel then some (ops.map (fun a => ⟨a.toList, by cases a <;> simp⟩))
      else none := by
  induction ops generalizing p s fuel with
  | nil =>
    cases fuel <;> simp [traceFrom, hs]
  | cons a ops ih =>
    let instr := RAMInstr.load (a.elim (.imm 0) .dir)
    let q := ops.map (fun a => RAMInstr.load (a.elim (.imm 0) .dir))
    change traceFrom (p ++ instr :: q) fuel s = _
    have hin : (p ++ instr :: q)[s.pc]? = some instr := by simp [hs]
    cases fuel with
    | zero =>
      simp [traceFrom, hs]
    | succ fuel =>
      have hn : (ramStep (p ++ instr :: q) s).pc = (p ++ [instr]).length := by
        cases a <;> simp [ramStep, instr, hs]
      have ht := ih (p ++ [instr]) (ramStep (p ++ instr :: q) s) hn fuel
      simp only [List.append_assoc, List.singleton_append] at ht
      have hw : instructionWords s instr = ⟨a.toList, by cases a <;> simp⟩ := by
        cases a <;> rfl
      rw [traceFrom, hin]
      change List.cons (instructionWords s instr) <$> traceFrom (p ++ instr :: q) fuel
        (ramStep (p ++ instr :: q) s) = _
      rw [ht, hw]
      simp only [List.length_cons, Nat.succ_le_succ_iff, List.map_cons]
      split <;> rfl

/-- **Straight-line immediate and direct loads.** For a fixed program consisting of loads,
`none` denotes an immediate zero and `some a` denotes a read from word `a`. Each load takes one
step. With enough budget the trace has an empty entry for each immediate load and a singleton
for each direct load, in program order; otherwise there is no completed trace. -/
theorem CacheAlgorithm.trace_oblivious_loads (ops : List (Option ℕ)) (C : Config)
    (input : List ℕ) (fuel : ℕ) :
    (oblivious (ops.map (fun a => .load (a.elim (.imm 0) .dir)))).trace C input fuel =
      if ops.length ≤ fuel then some (ops.map (fun a => ⟨a.toList, by cases a <;> simp⟩))
      else none := by
  simpa only [trace, program, List.nil_append] using
    traceFrom_loads ops [] (ramInit (input.length :: input)) rfl fuel

/-- **An indirect store accesses two words.** A program consisting of one indirect store
reads the address word `a`, then writes the target held there. In the length-prefixed input
layout the target is the `a`th word of `input.length :: input` (indexing from zero), or zero
if `a` is out of bounds. The program halts after this single instruction. -/
theorem CacheAlgorithm.trace_oblivious_indirect_store (C : Config) (input : List ℕ) (a : ℕ) :
    (oblivious [.store (.ind a)]).trace C input 1 =
      some [⟨[a, (input.length :: input).getD a 0], by simp⟩] := by
  simp [trace, program, traceFrom, ramInit, instructionWords, ramDestIndex, ramStep]

private def setWord (s : RAMState) (x v : ℕ) : RAMState :=
  { s with regs := Function.update s.regs x v }

private theorem step_setWord (p : List RAMInstr) (s : RAMState) (x v : ℕ) (i : RAMInstr)
    (hi : p[s.pc]? = some i) (hx : x ∉ (instructionWords s i).words) :
    instructionWords (setWord s x v) i = instructionWords s i ∧
      ramStep p (setWord s x v) = setWord (ramStep p s) x v := by
  have he : p[(setWord s x v).pc]? = some i := hi
  rw [ramStep, he, ramStep, hi]
  have hop (a : RAMAddr) (ha : x ∉ (operandWords s a).words) :
      operandWords (setWord s x v) a = operandWords s a ∧
      ramResolve (setWord s x v) a = ramResolve s a := by
    cases a <;> simp [operandWords] at ha <;>
      simp [operandWords, ramResolve, setWord, Ne.symm, *]
  cases i with
  | load a | add a | sub a =>
    obtain ⟨hw, hv⟩ := hop a hx
    simp only [instructionWords, hw, hv, true_and]; rfl
  | store d =>
    cases d with
    | dir a =>
      simp [instructionWords] at hx
      simp [instructionWords, ramDestIndex, setWord, Function.update_comm hx]
    | ind a =>
      simp [instructionWords, ramDestIndex] at hx
      simp [instructionWords, ramDestIndex, setWord, Ne.symm hx.1, Function.update_comm hx.2]
  | jump | jz | halt => exact ⟨rfl, rfl⟩

private theorem traceFrom_setWord (p : List RAMInstr) (fuel : ℕ) (s : RAMState) (x v : ℕ)
    (steps : List RAMStepAccesses) (h : traceFrom p fuel s = some steps)
    (hx : x ∉ steps.flatMap RAMStepAccesses.words) :
    traceFrom p fuel (setWord s x v) = some steps ∧
      ramExecN p fuel (setWord s x v) = setWord (ramExecN p fuel s) x v := by
  induction fuel generalizing s steps with
  | zero => exact ⟨h, rfl⟩
  | succ fuel ih =>
    rw [traceFrom] at h ⊢
    have he : (setWord s x v).pc = s.pc := rfl
    rw [he]
    cases hi : p[s.pc]? with
    | none =>
      have hp := List.getElem?_eq_none_iff.mp hi
      have hp' : p.length ≤ (setWord s x v).pc := hp
      refine ⟨by simpa [hi] using h, ?_⟩
      rw [ramExecN_eq_of_halted (t₁ := 0) (s := s) hp (Nat.zero_le _),
        ramExecN_eq_of_halted (t₁ := 0) (s := setWord s x v) hp' (Nat.zero_le _)]
      rfl
    | some i =>
      rw [hi] at h
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [List.flatMap_cons, List.mem_append, not_or] at hx
      obtain ⟨hw, hs⟩ := step_setWord p s x v i hi hx.1
      obtain ⟨ht', hr⟩ := ih _ _ ht hx.2
      simp only [ramExecN, Function.iterate_succ_apply, hs, hw, ht']
      exact ⟨rfl, hr⟩

/-- If a fixed RAM program has a completed trace for `input` with the given cache and budget
and does not access payload address `u + 1`, changing entry `u` to any value preserves that
trace and the final contents of every other word. An out-of-range edit does nothing. -/
theorem CacheAlgorithm.trace_set_of_not_mem (p : List RAMInstr) (C : Config) (input : List ℕ)
    (fuel u v : ℕ) (steps : List RAMStepAccesses)
    (h : (oblivious p).trace C input fuel = some steps)
    (hu : u + 1 ∉ steps.flatMap RAMStepAccesses.words) :
    (oblivious p).trace C (input.set u v) fuel = some steps ∧
      ∀ y, y ≠ u + 1 → (ramExecN p fuel (ramInit (input.length :: input.set u v))).regs y =
        (ramExecN p fuel (ramInit (input.length :: input))).regs y := by
  by_cases hlt : u < input.length
  · have he : ramInit (input.length :: input.set u v) =
        setWord (ramInit (input.length :: input)) (u + 1) v := by
      simp only [ramInit, setWord, RAMState.mk.injEq, true_and]
      funext y
      cases y with
      | zero => simp
      | succ y =>
        by_cases he : u = y
        · subst y; simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hlt]
        · rw [Function.update_of_ne (show y + 1 ≠ u + 1 by omega)]
          simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne he]
    obtain ⟨ht, hr⟩ := traceFrom_setWord p fuel (ramInit (input.length :: input)) _ v steps h hu
    unfold trace
    rw [List.length_set, he, hr]
    exact ⟨ht, fun y hy => Function.update_of_ne hy ..⟩
  · rw [List.set_eq_of_length_le (by omega : input.length ≤ u)]
    exact ⟨h, fun _ _ => rfl⟩

/-- **Work and cache complexity of a completed execution.** Given a cache configuration and
an execution trace grouped by unit-cost RAM step, the first component is the number of steps
and the second is `Config.cacheMisses` on their concatenated word addresses in execution order.
The cache starts empty. A step with no addresses still contributes one to work, but it makes no
cache request. A completed trace for a particular input gives the two costs on that input; the
same trace can have different miss counts on different configurations.

Source: Frigo, Leiserson, Prokop, and Ramachandran, *Cache-Oblivious Algorithms*, §1, p. 4:2. -/
def Config.executionCosts (C : Config) (steps : List RAMStepAccesses) : ℕ × ℕ :=
  (steps.length, C.cacheMisses (steps.flatMap RAMStepAccesses.words))

theorem Config.executionCosts_snd (C : Config) (steps : List RAMStepAccesses) :
    (C.executionCosts steps).2 = C.cacheMisses (steps.flatMap RAMStepAccesses.words) := by
  simp [executionCosts]

/-- Straight-line RAM code for a sequence of source and destination addresses. Each pair
loads the source directly and stores the accumulator directly at the destination. -/
@[expose] def copyProgram (ops : List (ℕ × ℕ)) : List RAMInstr :=
  ops.flatMap fun p => [.load (.dir p.1), .store (.dir p.2)]

private theorem run_copies (ops : List (ℕ × ℕ)) (pre : List RAMInstr) (s : RAMState)
    (hs : s.pc = pre.length) :
    ∃ steps, traceFrom (pre ++ copyProgram ops) (2 * ops.length) s = some steps ∧
      steps.flatMap RAMStepAccesses.words = ops.flatMap (fun p => [p.1, p.2]) ∧
      (ramExecN (pre ++ copyProgram ops) (2 * ops.length) s).regs =
        ops.foldl (fun f p => Function.update f p.2 (f p.1)) s.regs := by
  induction ops generalizing pre s with
  | nil => exact ⟨[], by simp [traceFrom, copyProgram, hs], rfl, rfl⟩
  | cons p ops ih =>
    let ins : List RAMInstr := [.load (.dir p.1), .store (.dir p.2)]
    let prog := pre ++ copyProgram (p :: ops)
    have h₁ : prog[s.pc]? = some (.load (.dir p.1)) := by simp [prog, hs, copyProgram]
    have h₂ : prog[(ramStep prog s).pc]? = some (.store (.dir p.2)) := by
      rw [ramStep, h₁]; simp [prog, hs, copyProgram]
    let s' := ramStep prog (ramStep prog s)
    have hpc : s'.pc = (pre ++ ins).length := by
      unfold s'; rw [ramStep, h₂, ramStep, h₁]; simp [ins, hs]
    have hregs : s'.regs = Function.update s.regs p.2 (s.regs p.1) := by
      unfold s'; rw [ramStep, h₂]; simp [ramStep, h₁, ramDestIndex, ramResolve]
    obtain ⟨steps, ht, hw, hr⟩ := ih (pre ++ ins) s' hpc
    have he : pre ++ ins ++ copyProgram ops = prog := by simp [prog, ins, copyProgram]
    rw [he] at ht hr
    refine ⟨⟨[p.1], by simp⟩ :: ⟨[p.2], by simp⟩ :: steps, ?_, by simp [hw], ?_⟩
    · rw [List.length_cons, Nat.mul_succ, traceFrom, h₁]
      change List.cons _ <$> traceFrom prog (2 * ops.length + 1) (ramStep prog s) = _
      rw [traceFrom, h₂]
      change List.cons _ <$> (List.cons _ <$> traceFrom prog (2 * ops.length) s') = _
      rw [ht]; rfl
    · rw [List.length_cons, Nat.mul_succ, ramExecN, Function.iterate_succ_apply,
        Function.iterate_succ_apply]
      rw [hregs] at hr
      exact hr

/-- On any input and cache the fixed program for a list of direct copies completes within
a budget of two steps per copy. It incurs the ideal-cache cost of the interleaved sources and
destinations. Its final registers apply the copies in order to the length-prefixed input. -/
theorem CacheAlgorithm.trace_oblivious_copies (ops : List (ℕ × ℕ)) (C : Config) (input : List ℕ) :
    ∃ steps, (oblivious (copyProgram ops)).trace C input (2 * ops.length) = some steps ∧
      (C.executionCosts steps).2 = C.cacheMisses (ops.flatMap fun p => [p.1, p.2]) ∧
      (ramExecN (copyProgram ops) (2 * ops.length) (ramInit (input.length :: input))).regs =
        ops.foldl (fun f p => Function.update f p.2 (f p.1))
          (ramInit (input.length :: input)).regs := by
  obtain ⟨steps, ht, hw, hr⟩ := run_copies ops [] (ramInit (input.length :: input)) rfl
  exact ⟨steps, ht, congrArg C.cacheMisses hw, hr⟩

/-- **Costs with two word accesses.** For any completed trace with exactly two accesses, the
first access always misses. The second is a hit if and only if the words belong to the same
cache line. Work is the number of steps, not necessarily two. -/
theorem Config.executionCosts_two (C : Config) (steps : List RAMStepAccesses) (a b : ℕ)
    (h : steps.flatMap RAMStepAccesses.words = [a, b]) :
    C.executionCosts steps =
      (steps.length, if a / C.lineWords = b / C.lineWords then 1 else 2) := by
  have hcap : 0 < C.lineCapacity := Nat.div_pos_iff.2
    ⟨C.lineWords_pos, C.lineWords_le_cacheWords⟩
  unfold executionCosts cacheMisses Config.run lineRequests
  rw [h]
  change (steps.length, misses (furthestInFuture C.lineCapacity [C.lineOf a, C.lineOf b] []).1) = _
  rw [(furthestInFuture_cons _ _ _ [] (by simp) (by simp)).2.2.1 (by simp) hcap]
  have ht := furthestInFuture_cons C.lineCapacity (C.lineOf b) [] [C.lineOf a]
    (by simp) (by simpa using (Nat.succ_le_iff.mpr hcap))
  by_cases heq : C.lineOf a = C.lineOf b
  · rw [ht.1 (by simp [heq]), furthestInFuture_nil]
    have heq' : a / C.lineWords = b / C.lineWords := heq
    simp [misses, heq', List.countP_cons]
  · have hn : C.lineOf b ∉ [C.lineOf a] := by simpa [eq_comm] using heq
    change a / C.lineWords ≠ b / C.lineWords at heq
    rcases Nat.eq_or_lt_of_le hcap with hsingle | hmore
    · rw [ht.2.2.2 hn hcap (by simpa using hsingle) (C.lineOf a) rfl]
      simp [furthestInFuture_nil, misses, heq, List.countP_cons]
    · rw [ht.2.2.1 hn (by simpa using hmore)]
      simp [furthestInFuture_nil, misses, heq, List.countP_cons]

/-- **Tall cache.** For a family of ideal-cache configurations and a limiting filter,
the cache is tall when squared line length is big-O of cache size, both measured in words.
Equivalently some positive real constant times squared line length is at most the cache size
eventually in that filter. It is a growth condition, not a fixed inequality with constant one.

Source: Frigo, Leiserson, Prokop, and Ramachandran, *Cache-Oblivious Algorithms*, §1,
assumption (1), p. 4:2. -/
def TallCache (l : Filter Index) (configs : Index → Config) : Prop :=
  (fun i => ((configs i).lineWords : ℝ) ^ 2) =O[l] fun i => ((configs i).cacheWords : ℝ)

/-- **Tall cache in terms of a lower bound.** A family of ideal caches is tall along `l`
exactly when some positive multiple of squared line length is eventually bounded above by
the cache size. The multiplier is independent of the family index. -/
theorem tallCache_iff (l : Filter Index) (configs : Index → Config) : TallCache l configs ↔
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, c * ((configs i).lineWords : ℝ) ^ 2 ≤ (configs i).cacheWords := by
  simp [TallCache, isBigO_iff'', Real.norm_eq_abs, abs_pow]

end Cslib.Algorithms.Lean.IdealCache
