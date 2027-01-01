/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Boolean.Basic
public import CSLibExt.Crypto.SymmetricKey.GGM
public import CSLibExt.Computability.Circuit.CircuitClass
public import Mathlib.Data.List.OfFn
public import Mathlib.Computability.StateTransition
public import Mathlib.Data.Nat.Log

import Cslib.Computability.Circuit.Boolean.Synthesis
import Cslib.Computability.Circuit.Composition
import Mathlib.Tactic.Linarith

/-!
# GGM-tree evaluation

A word-RAM evaluator for the label of any vertex, and a Boolean circuit size bound for
the indexed bits of the concatenated leaf labels with truncation and zero padding.
-/

set_option autoImplicit false

namespace Cslib.GGMTreeEvaluationWanted

open Cslib.Circuits

@[expose] public section

/-- The two ordered halves of a length-doubling circuit's output. -/
def generator {n : ℕ} (C : Circuit Boolean.signature n (2 * n))
    (x : Fin n → Bool) : (Fin n → Bool) × (Fin n → Bool) :=
  (fun q => C.eval Boolean.interpretation x
      ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_mul_of_pos_left n Nat.two_pos)⟩,
   fun q => C.eval Boolean.interpretation x
      ⟨n + q.val, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left q.isLt n) (Nat.two_mul n).symm⟩)

/-- The label of vertex `(i, j)` of the GGM tree of `C` with root label `x`: starting from `x`,
read the `i` low bits of `j` from the most significant one down, and on each bit replace the
label by the first half of `C`'s output on it for `0` and by the second half for `1`. -/
def vertex {n : ℕ} (C : Circuit Boolean.signature n (2 * n))
    (x : Fin n → Bool) (i j : ℕ) : Fin n → Bool :=
  Cslib.Crypto.GGM.walk (generator C)
    (List.ofFn fun q : Fin i => j.testBit (i - 1 - q.val)) x

/-- The first `T` bits of the leaf labels in increasing vertex-index order. -/
def treeOutput {n : ℕ} (C : Circuit Boolean.signature n (2 * n))
    (T k : ℕ) (x : Fin n → Bool) : List Bool :=
  ((List.ofFn fun j : Fin (2 ^ k) => List.ofFn (vertex C x k j.val)).flatten).take T

/-- The indexed bits of a string, padded with `false` beyond its end. Input bits are in
most-significant-first order. -/
def indexedBit (T : ℕ) (y : List Bool) (address : Fin (Nat.clog 2 T) → Bool) : Bool :=
  y.getD (Nat.ofBits (address ∘ Fin.rev)) false

/-- The bound `a * s * (1 + Nat.clog 2 T) * (1 + Nat.clog 2 (s * (1 + Nat.clog 2 T))) ^ d`:
the main term `s * (1 + Nat.clog 2 T)` times a factor polylogarithmic in it, with constant `a`
and exponent `d`. -/
def softBound (a d s T : ℕ) : ℕ :=
  a * s * (1 + Nat.clog 2 T) * (1 + Nat.clog 2 (s * (1 + Nat.clog 2 T))) ^ d

/-- The prerequisite's circuit-class interface specialized to a gate-count bound. -/
def sizeClass (bound : ℕ) : Cslib.RangeAvoidanceWanted.CircuitClass Boolean.signature :=
  fun _ _ => { D | D.size ≤ bound }

/-- States of a random-access evaluator: load the seed, evaluate gates, copy the selected
half into a separate buffer, or halt with the vertex label in the first `n` memory cells. -/
inductive EvalState where
  | load (q : ℕ) (memory : ℕ → Bool)
  | gates (level q : ℕ) (memory : ℕ → Bool)
  | copy (level q : ℕ) (memory buffer : ℕ → Bool)
  | halt (memory : ℕ → Bool)

theorem ite_add_lt_two_mul {n q : ℕ} (b : Bool) (hq : q < n) :
    (if b then n else 0) + q < 2 * n :=
  Bool.casesOn (motive := fun b : Bool => (if b = true then n else 0) + q < 2 * n) b
    ((Nat.zero_add q).symm ▸ Nat.lt_of_lt_of_le hq (Nat.le_mul_of_pos_left n Nat.two_pos))
    (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hq n) (Nat.two_mul n).symm)

/-- A fixed interpreter for all circuits, seeds and vertex addresses. Circuit gate records
(`program.lines`), output-wire records and the seed are read-only random-access arrays.
Each transition performs a bounded number of word operations: a gate has at most two
arguments, and a load or copy handles one bit. Memory updates are single-cell writes.
Words hold indices of `O(log (n + C.size + T))` bits on valid instances; the depth and vertex
index are supplied in binary. This is an operational word-RAM model, not a claim about the
cost of reducing Lean functions or of simulating RAM on a Turing machine. -/
def evalStep {n : ℕ} (C : Circuit Boolean.signature n (2 * n))
    (x : Fin n → Bool) (i j : ℕ) : EvalState → Option EvalState
  | .load q memory =>
      if hq : q < n then
        some (.load (q + 1) (Function.update memory q (x ⟨q, hq⟩)))
      else if i = 0 then some (.halt memory)
      else some (.gates 0 0 memory)
  | .gates level q memory =>
      if hq : q < C.size then
        let line := C.program.lines ⟨q, hq⟩
        let value := line.eval Boolean.interpretation
          (fun r => memory r.val) (fun r => memory (n + r.val))
        some (.gates level (q + 1) (Function.update memory (n + q) value))
      else some (.copy level 0 memory (fun _ => false))
  | .copy level q memory buffer =>
      if hq : q < n then
        let offset := if j.testBit (i - 1 - level) then n else 0
        let wire := C.outputs ⟨offset + q, ite_add_lt_two_mul (j.testBit (i - 1 - level)) hq⟩
        let value := Wire.elim (fun r => memory r.val)
          (fun r => memory (n + r.val)) wire
        some (.copy level (q + 1) memory (Function.update buffer q value))
      else if level + 1 = i then some (.halt buffer)
      else some (.gates (level + 1) 0 buffer)
  | .halt _ => none

end

open Boolean

private theorem depth_le {T n k : ℕ} (hc : T ≤ 2 ^ k * n)
    (hm : ∀ r < k, 2 ^ r * n < T) : k ≤ Nat.clog 2 T := by
  by_contra! h
  have hlt := hm _ h
  have hn : 0 < n := by
    by_contra! e
    simp [Nat.eq_zero_of_le_zero e] at hc
    omega
  exact hlt.not_ge ((Nat.le_pow_clog (by decide : 1 < 2) T).trans
    (Nat.le_mul_of_pos_right _ hn))

private abbrev Mem := ℕ → Bool

private def Runs (step : EvalState → Option EvalState) (a b : EvalState) (t : ℕ) : Prop :=
  (flip bind step)^[t] (some a) = some b

private theorem Runs.thenRun {step : EvalState → Option EvalState} {a b c : EvalState} {t u : ℕ}
    (ha : Runs step a b t) (hb : Runs step b c u) : Runs step a c (t + u) := by
  unfold Runs at *
  rw [Nat.add_comm, Function.iterate_add_apply, ha, hb]

private theorem Runs.next {step : EvalState → Option EvalState} {a b c : EvalState} {t : ℕ}
    (ha : Runs step a b t) (hb : step b = some c) : Runs step a c (t + 1) :=
  ha.thenRun (show Runs step b c 1 from hb)

-- All three loops fill a contiguous interval, leaving the memory below it unchanged.
private theorem fill {m : ℕ} (step : EvalState → Option EvalState) (state : ℕ → Mem → EvalState)
    (start : Mem) (off : ℕ) (v : Fin m → Bool)
    (advance : ∀ (q : Fin m) (a : Mem), (∀ i < off, a i = start i) →
      (∀ i : Fin m, i.val < q.val → a (off + i.val) = v i) →
      step (state q.val a) = some (state (q.val + 1) (Function.update a (off + q.val) (v q)))) :
    ∃ a, Runs step (state 0 start) (state m a) m ∧ (∀ i < off, a i = start i) ∧
      ∀ i : Fin m, a (off + i.val) = v i := by
  have loop (t : ℕ) (ht : t ≤ m) :
      ∃ a, Runs step (state 0 start) (state t a) t ∧ (∀ i < off, a i = start i) ∧
        ∀ i : Fin m, i.val < t → a (off + i.val) = v i := by
    induction t with
    | zero => exact ⟨start, rfl, fun _ _ => rfl, fun _ h => by omega⟩
    | succ t ih =>
      obtain ⟨a, run, lo, hv⟩ := ih (by omega)
      refine ⟨_, run.next (advance ⟨t, ht⟩ a lo hv), ?_, ?_⟩
      · intro i hi
        rw [Function.update_of_ne (by change i ≠ off + t; omega), lo i hi]
      · intro i hi
        by_cases he : i.val = t
        · obtain rfl : i = ⟨t, ht⟩ := Fin.ext he
          exact Function.update_self ..
        · rw [Function.update_of_ne (by change off + i.val ≠ off + t; omega), hv i (by omega)]
  obtain ⟨a, run, lo, hv⟩ := loop m le_rfl
  exact ⟨a, run, lo, fun i => hv i i.isLt⟩

-- A widened line only reads earlier gates, hence it works on a partially filled gate array.
private theorem eval_partial {n g : ℕ} (p : Program signature n g) (x : Fin n → Bool)
    (q : Fin g) (v : Fin g → Bool)
    (hv : ∀ i : Fin g, i.val < q.val → v i = p.eval interpretation x i) :
    (p.lines q).eval interpretation x v = p.eval interpretation x q := by
  induction p with
  | empty => exact q.elim0
  | @gate g p l ih =>
    have widen (r : Line signature n g) :
        (r.mapWires Wire.Renaming.castSucc).eval interpretation x v =
          r.eval interpretation x (v ∘ Fin.castSucc) := by
      apply Line.eval_mapWires
      intro w
      cases w <;> rfl
    induction q using Fin.lastCases with
    | last =>
      rw [Program.lines_gate_last, widen, Program.eval_gate_last]
      have heq : v ∘ Fin.castSucc = p.eval interpretation x := by
        funext i
        exact (hv i.castSucc i.isLt).trans (Program.eval_gate_castSucc _ _ _ _ _)
      rw [heq]
    | cast q =>
      rw [Program.lines_gate_castSucc, widen, Program.eval_gate_castSucc]
      exact ih q _ fun i hi => (hv i.castSucc hi).trans (Program.eval_gate_castSucc _ _ _ _ _)

private def stage (i level : ℕ) (a : Mem) : EvalState :=
  if level = i then .halt a else .gates level 0 a

private def label {n : ℕ} (C : Circuit signature n (2 * n)) (x : Fin n → Bool) (i j l : ℕ) :=
  Cslib.Crypto.GGM.walk (generator C) (List.ofFn fun q : Fin l => j.testBit (i - 1 - q.val)) x

private theorem label_succ {n : ℕ} (C : Circuit signature n (2 * n)) (x : Fin n → Bool)
    (i j l : ℕ) : label C x i j (l + 1) =
      (bif j.testBit (i - 1 - l) then (generator C (label C x i j l)).2
       else (generator C (label C x i j l)).1) := by
  unfold label Cslib.Crypto.GGM.walk
  rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
  rfl

private theorem run_level {n : ℕ} (C : Circuit signature n (2 * n)) (x : Fin n → Bool)
    (i j l : ℕ) (hl : l < i) (a : Mem) (ha : ∀ q : Fin n, a q.val = label C x i j l q) :
    ∃ b, Runs (evalStep C x i j) (stage i l a) (stage i (l + 1) b) (C.size + n + 2) ∧
      ∀ q : Fin n, b q.val = label C x i j (l + 1) q := by
  let y := label C x i j l
  have gates := fill (evalStep C x i j) (.gates l · ·) a n (C.program.eval interpretation y)
  obtain ⟨mem, hrun, hlo, hgate⟩ := gates (by
    intro q u hu hv
    have hin : (fun r : Fin n => u r.val) = y := funext fun r => (hu r r.isLt).trans (ha r)
    simp only [evalStep, dite_eq_left q.isLt, hin, eval_partial C.program y q _ hv])
  have hcopy := hrun.next (c := .copy l 0 mem (fun _ => false)) (by simp [evalStep])
  have hin : (fun r : Fin n => mem r.val) = y := funext fun r => (hlo r r.isLt).trans (ha r)
  have hg : (fun r : Fin C.size => mem (n + r.val)) = C.program.eval interpretation y :=
    funext hgate
  have copy := fill (evalStep C x i j) (.copy l · mem ·) (fun _ => false) 0 (label C x i j (l + 1))
  obtain ⟨b, hb, _, hval⟩ := copy (by
    intro q u _ _
    simp only [evalStep, dite_eq_left q.isLt, hin, hg, Nat.zero_add, label_succ]
    rcases Bool.eq_false_or_eq_true (j.testBit (i - 1 - l)) with h | h <;>
      simp [h, generator, y, Circuit.eval, Program.trace])
  refine ⟨b, ?_, by simpa using hval⟩
  rw [stage, ite_eq_right hl.ne, show C.size + n + 2 = C.size + 1 + n + 1 by omega]
  apply (hcopy.thenRun hb).next
  simp [evalStep, stage, apply_ite some]

private theorem evaluator {n : ℕ} (C : Circuit signature n (2 * n))
    (x : Fin n → Bool) (i j : ℕ) :
    ∃ memory : ℕ → Bool,
      Nonempty (StateTransition.EvalsToInTime (evalStep C x i j)
        (.load 0 (fun _ => false)) (some (.halt memory))
        (n + 1 + i * (C.size + n + 2))) ∧
      ∀ q : Fin n, memory q.val = vertex C x i j q := by
  have load := fill (evalStep C x i j) .load (fun _ => false) 0 x
  obtain ⟨a, ha, _, hx⟩ := load (by
    intro q u _ _
    simp [evalStep, q.isLt])
  have levels (l : ℕ) (hl : l ≤ i) :
      ∃ b, Runs (evalStep C x i j) (.load 0 (fun _ => false)) (stage i l b)
        (n + 1 + l * (C.size + n + 2)) ∧ ∀ q : Fin n, b q.val = label C x i j l q := by
    induction l with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero]
      refine ⟨a, ha.next ?_, ?_⟩
      · by_cases hi : i = 0 <;> simp [evalStep, stage, hi, Ne.symm]
      · simpa [label, Cslib.Crypto.GGM.walk] using hx
    | succ l ih =>
      obtain ⟨u, hu, hy⟩ := ih (by omega)
      obtain ⟨v, hv, hz⟩ := run_level C x i j l hl u hy
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact ⟨v, hu.thenRun hv, hz⟩
  obtain ⟨b, hb, hy⟩ := levels i le_rfl
  rw [stage, ite_eq_left rfl] at hb
  exact ⟨b, ⟨⟨⟨_, hb⟩, le_rfl⟩⟩, hy⟩

-- Keep the threshold tests for every prefix residue. One more bit doubles the
-- residue and adds 0 or 1, so each new test needs just a constant number of gates.
variable {m n : ℕ} {s : Set (BooleanFunction m)}

private def addr (x : Fin m → Bool) := Nat.ofBits (x ∘ Fin.rev)

private def test (m n t a : ℕ) : BooleanFunction m := fun x => decide (addr x / 2 ^ t % n < a)

private theorem input_bit (t : ℕ) (ht : t < m) :
    (fun x => (addr x).testBit t) ∈ inputs m := by
  refine ⟨(⟨t, ht⟩ : Fin m).rev, funext fun x => ?_⟩
  exact (Nat.testBit_ofBits_lt (x ∘ Fin.rev) t ht).symm

private theorem next_test {t : ℕ} (ht : t < m) (hn : 0 < n) (hs : inputs m ⊆ s)
    (prev : ∀ a ≤ n, test m n (t + 1) a ∈ s) (a : ℕ) (ha : a ≤ n) :
    Synthesis interpretation s {test m n t a} 12 := by
  let v (x : Fin m → Bool) := 2 * (addr x / 2 ^ (t + 1) % n) + addr x / 2 ^ t % 2
  have cmp (u : ℕ) (hu : u ≤ 2 * n) :
      Synthesis interpretation s {fun x => decide (v x < u)} 3 := by
    have h := (Synthesis.of_mem (I := interpretation) (prev (u / 2) (by omega))).or
      ((Synthesis.of_mem (hs (input_bit t ht))).not.and
        (Synthesis.of_mem (prev ((u + 1) / 2) (by omega))))
    convert h using 2
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [test, v, Nat.testBit_eq_decide_div_mod_eq]
    omega
  have heq (x : Fin m → Bool) : addr x / 2 ^ t % n = v x % n := by
    unfold v
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.mod_add_mod, Nat.mul_mod_mod,
      Nat.mod_add_mod, Nat.div_add_mod]
  have h := (cmp a (by omega)).or ((cmp n (by omega)).not.and (cmp (n + a) (by omega)))
  convert h using 2
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [test, heq, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  have hv : v x < 2 * n := by
    unfold v
    have := Nat.mod_lt (addr x / 2 ^ (t + 1)) hn
    omega
  by_cases hlt : v x < n
  · rw [Nat.mod_eq_of_lt hlt]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : v x ≥ n), Nat.mod_eq_of_lt (by omega : v x - n < n)]
    omega

private theorem prefix_tests (m n : ℕ) (hn : 0 < n) (t : ℕ) (ht : t ≤ m) :
    ∃ s, Synthesis interpretation (inputs m) s ((m - t + 1) * ((n + 1) * 12)) ∧
      ∀ i, t ≤ i → i ≤ m → ∀ a ≤ n, test m n i a ∈ s := by
  induction ht using Nat.decreasingInduction with
  | self =>
    have hc (a : Fin (n + 1)) :
        Synthesis interpretation (inputs m) {test m n m a.val} 1 := by
      have h : test m n m a.val = fun _ => decide (0 < a.val) := by
        funext x
        simp [test, addr, Nat.div_eq_of_lt (Nat.ofBits_lt_two_pow _)]
      rw [h]
      exact Synthesis.const _
    have h := Synthesis.family (fun a : Fin (n + 1) => test m n m a.val) (fun _ => 1) hc
    refine ⟨_, h.mono Set.Subset.rfl Set.Subset.rfl (by simp), ?_⟩
    intro i hi hi' a ha
    obtain rfl := Nat.le_antisymm hi hi'
    exact ⟨⟨a, by omega⟩, rfl⟩
  | of_succ t ht ih =>
    obtain ⟨s, hs, hprev⟩ := ih
    have h := Synthesis.family (fun a : Fin (n + 1) => test m n t a.val) (fun _ => 12)
      (fun a => next_test ht hn Set.subset_union_left
        (fun u hu => Set.mem_union_right _ (hprev _ le_rfl ht u hu)) a.val (by omega))
    refine ⟨_, (hs.comp h).mono Set.Subset.rfl Set.Subset.rfl ?_, ?_⟩
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [← Nat.succ_mul, show (m - (t + 1) + 1).succ = m - t + 1 by omega]
    · intro i hi hi' a ha
      rcases hi.eq_or_lt with rfl | hlt
      · exact Set.mem_union_right _ ⟨⟨a, by omega⟩, rfl⟩
      · exact Set.mem_union_left _ (hprev i hlt hi' a ha)

private theorem quotient_bit (hn : 0 < n) (t : ℕ) (h : test m (2 * n) t n ∈ s) :
    Synthesis interpretation s {fun x => (addr x / n).testBit t} 1 := by
  convert (Synthesis.of_mem (I := interpretation) h).not using 2
  funext x
  have hdiv : addr x / n / 2 ^ t = addr x / 2 ^ t / n := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm, Nat.div_div_eq_div_mul]
  rw [Nat.testBit_eq_decide_div_mod_eq, hdiv, ← Nat.mod_mul_left_div_self]
  apply Bool.eq_iff_iff.mpr
  simp only [test, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  have hlt := Nat.mod_lt (addr x / 2 ^ t) (by omega : 0 < 2 * n)
  exact ⟨fun he => by
    by_contra! he'
    rw [Nat.div_eq_of_lt he'] at he
    omega, fun he => Nat.div_eq_of_lt_le (by simpa) (by simpa using hlt)⟩

-- Moving the high-bit cut one position to the left costs at most a NOT and an AND or OR.
private theorem below (m t : ℕ) (ht : t ≤ m) (u : ℕ) :
    Synthesis interpretation (inputs m) {fun x => decide (addr x % 2 ^ t < u)} (1 + 2 * t) := by
  induction t generalizing u with
  | zero => simpa [Nat.mod_one] using (Synthesis.const (s := inputs m) (decide (0 < u)))
  | succ t ih =>
    have bit := (Synthesis.of_mem (I := interpretation) (input_bit t ht)).not
    have bit_cases (x : Fin m → Bool) : addr x / 2 ^ t % 2 = 0 ∨ addr x / 2 ^ t % 2 = 1 := by
      omega
    have hl (x : Fin m → Bool) := Nat.mod_lt (addr x) (by positivity : 0 < 2 ^ t)
    by_cases hu : u ≤ 2 ^ t
    · have h := (ih (by omega) u).and bit
      convert h.mono Set.Subset.rfl Set.Subset.rfl (by omega : _ ≤ 1 + 2 * (t + 1)) using 2
      funext x
      apply Bool.eq_iff_iff.mpr
      rcases bit_cases x with e | e <;>
        simp [pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq, e]
      omega
    · have h := (ih (by omega) (u - 2 ^ t)).or bit
      convert h.mono Set.Subset.rfl Set.Subset.rfl (by omega : _ ≤ 1 + 2 * (t + 1)) using 2
      funext x
      apply Bool.eq_iff_iff.mpr
      have := hl x
      rcases bit_cases x with e | e <;>
        simp [pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq, e] <;> omega

-- Appending the program once makes *all* its outputs available at the same time.
private theorem apply_program {p : ℕ} (C : Circuit signature n p)
    (y : (Fin m → Bool) → Fin n → Bool) (h : ∀ q, (fun x => y x q) ∈ s) :
    Synthesis interpretation s (Set.range fun q x => C.eval interpretation (y x) q) C.size := by
  intro g prog hs
  choose feed hf using fun q => mem_available.mp (hs (h q))
  refine ⟨_, prog.append feed C.program, le_rfl, ?_, ?_⟩
  · intro f hmem
    obtain ⟨w, hw⟩ := mem_available.mp hmem
    exact mem_available.mpr ⟨w.castAdd C.size, fun x =>
      (prog.trace_append_castAdd feed interpretation x C.program w).trans (hw x)⟩
  · rintro _ ⟨q, rfl⟩
    refine mem_available.mpr ⟨Program.appendedWire feed (C.outputs q), fun x => ?_⟩
    rw [Program.trace_append_appendedWire, show (fun i => prog.trace interpretation x (feed i)) =
      y x from funext fun i => hf i x]
    rfl

private theorem synth_labels (C : Circuit signature n (2 * n)) (seed : Fin n → Bool)
    (k : ℕ) (hk : k ≤ m) (hn : 0 < n) (ht : ∀ i ≤ m, test m (2 * n) i n ∈ s) (l : ℕ) :
    Synthesis interpretation s
      (Set.range fun q x => label C seed k (addr x / n) l q) (n + l * (C.size + n * 6)) := by
  induction l with
  | zero =>
    simpa [label, Cslib.Crypto.GGM.walk] using
      (Synthesis.family (s := s) (I := interpretation) (fun q _ => seed q) (fun _ => 1)
        (fun _ => Synthesis.const _))
  | succ l ih =>
    let y := fun x : Fin m → Bool => label C seed k (addr x / n) l
    let b := fun x : Fin m → Bool => (addr x / n).testBit (k - 1 - l)
    let src := s ∪ Set.range fun q x => y x q
    have hC := apply_program (s := src) C y (fun q => Set.mem_union_right _ ⟨q, rfl⟩)
    let next := src ∪ Set.range fun q x => C.eval interpretation (y x) q
    have hb : Synthesis interpretation next {b} 1 :=
      quotient_bit hn _ (Set.mem_union_left _ (Set.mem_union_left _ (ht _ (by omega))))
    have mux (q : Fin n) :
        Synthesis interpretation next {fun x => label C seed k (addr x / n) (l + 1) q} 6 := by
      have hL : (fun x => (generator C (y x)).1 q) ∈ next :=
        Set.mem_union_right _ ⟨⟨q.val, by omega⟩, rfl⟩
      have hR : (fun x => (generator C (y x)).2 q) ∈ next :=
        Set.mem_union_right _ ⟨⟨n + q.val, by omega⟩, rfl⟩
      have h := (hb.and (Synthesis.of_mem hR)).or (hb.not.and (Synthesis.of_mem hL))
      convert h using 2
      funext x
      rw [label_succ]
      unfold b y
      cases (addr x / n).testBit (k - 1 - l) <;> simp
    have h := Synthesis.family (fun q x => label C seed k (addr x / n) (l + 1) q)
      (fun _ => 6) mux
    simpa [Nat.succ_mul, Nat.add_assoc] using ih.trans (hC.trans h)

private theorem select_bit (hn : 0 < n) (y : (Fin m → Bool) → Fin n → Bool)
    (h : ∀ q, (fun x => y x q) ∈ s) (ht : ∀ a ≤ n, test m n 0 a ∈ s) :
    Synthesis interpretation s {fun x => y x ⟨addr x % n, Nat.mod_lt _ hn⟩} (n * 4 + 1) := by
  let f (q : Fin n) (x : Fin m → Bool) := decide (addr x % n = q.val) && y x q
  have hf (q : Fin n) : Synthesis interpretation s {f q} 3 := by
    have hq := ((Synthesis.of_mem (I := interpretation) (ht q.val (by omega))).not.and
      (Synthesis.of_mem (ht (q.val + 1) q.isLt))).and (Synthesis.of_mem (h q))
    convert hq using 2
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [f, test]
    omega
  have hout := Synthesis.exists_mem Finset.univ f (fun _ => 3) (fun q _ => hf q)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hout
  convert hout using 2
  funext x
  symm
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Finset.mem_univ, true_and, f, Bool.and_eq_true]
  constructor
  · rintro ⟨q, hq, hy⟩
    exact (congrArg (y x) (Fin.ext hq)).trans hy
  · exact fun hy => ⟨_, rfl, hy⟩

private theorem indexed_eq {T k : ℕ} (C : Circuit signature n (2 * n)) (seed : Fin n → Bool)
    (hn : 0 < n) (hc : T ≤ 2 ^ k * n) (x : Fin (Nat.clog 2 T) → Bool) :
    indexedBit T (treeOutput C T k seed) x =
      (decide (addr x < T) && vertex C seed k (addr x / n) ⟨addr x % n, Nat.mod_lt _ hn⟩) := by
  let f (i : Fin (2 ^ k * n)) := vertex C seed k (i.val / n) ⟨i.val % n, Nat.mod_lt _ hn⟩
  have h : List.ofFn f = (List.ofFn fun j : Fin (2 ^ k) =>
      List.ofFn (vertex C seed k j.val)).flatten := by
    rw [List.ofFn_mul]
    congr 1
    apply congrArg List.ofFn
    funext j
    apply congrArg List.ofFn
    funext q
    simp [f, Nat.mod_eq_of_lt q.isLt,
      Nat.mul_comm j.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt q.isLt]
  unfold treeOutput indexedBit
  rw [← h, List.getD_eq_getElem?_getD, List.getElem?_take,
    show Nat.ofBits (x ∘ Fin.rev) = addr x from rfl]
  by_cases hx : addr x < T
  · simp [hx, hx.trans_le hc, f]
  · simp [hx]

private theorem synth_tree {n T k : ℕ} (C : Circuit signature n (2 * n))
    (x : Fin n → Bool) (hc : T ≤ 2 ^ k * n) (hk : k ≤ Nat.clog 2 T) :
    Synthesis interpretation (inputs (Nat.clog 2 T))
      {indexedBit T (treeOutput C T k x)}
      (100 * (n + C.size + 2 * n + 1) * (1 + Nat.clog 2 T)) := by
  by_cases hzero : T = 0
  · subst T
    have heq : indexedBit 0 (treeOutput C 0 k x) = fun _ => false := by
      funext a
      simp [indexedBit, treeOutput, List.getD_eq_getElem?_getD]
    rw [heq]
    exact (Synthesis.const false).mono Set.Subset.rfl Set.Subset.rfl (by simp; omega)
  have hn : 0 < n := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hc
    contradiction
  let m := Nat.clog 2 T
  obtain ⟨r, hr, tr⟩ := prefix_tests m n hn 0 (by omega)
  obtain ⟨p, hp, tp⟩ := prefix_tests m (2 * n) (by omega) 0 (by omega)
  let src := inputs m ∪ (r ∪ p)
  have labels := synth_labels (s := src) C x k hk hn (fun i hi =>
    Set.mem_union_right _ (Set.mem_union_right _ (tp i (by omega) hi n (by omega)))) k
  let y := fun a : Fin m → Bool => vertex C x k (addr a / n)
  have out := select_bit (s := src ∪ Set.range fun q a => y a q) hn y
    (fun q => Set.mem_union_right _ ⟨q, rfl⟩) (fun u hu => Set.mem_union_left _
      (Set.mem_union_right _ (Set.mem_union_left _ (tr 0 le_rfl (by omega) u hu))))
  have hlt : Synthesis interpretation (inputs m) {fun a => decide (addr a < T)} (1 + 2 * m) := by
    have eq (a : Fin m → Bool) : addr a % 2 ^ m = addr a :=
      Nat.mod_eq_of_lt (Nat.ofBits_lt_two_pow _)
    simpa only [eq] using below m m le_rfl T
  have h := hlt.and ((hr.union hp).trans (labels.trans out))
  rw [show indexedBit T (treeOutput C T k x) = _ from funext (indexed_eq C x hn hc)]
  apply h.mono Set.Subset.rfl Set.Subset.rfl
  have hk' : k * (C.size + n * 6) ≤ m * (C.size + n * 6) := Nat.mul_le_mul_right _ hk
  change _ ≤ 100 * (n + C.size + 2 * n + 1) * (1 + m)
  simp only [Nat.sub_zero]
  nlinarith

/-- **GGM-tree vertex evaluation and the circuit complexity of its output strings.**
For a Boolean circuit `C : {0,1}ⁿ → {0,1}²ⁿ`, `T ≥ 4n`, and the least height `k` with
`2^k n ≥ T`, the uniform random-access evaluator computes every valid vertex label in
`Õ(|C| log T)` time. The root label is the seed, and each left/right child is the
first/second half of the circuit's output. Every string in the image of the first `T`
concatenated leaf bits has an indexed-bit circuit on `⌈log₂ T⌉` inputs of the same
asymptotic size.

Time counts transitions of `evalStep`, each a bounded number of word-RAM instructions;
`|C|` is `n + C.size + 2*n + 1`, so input/output storage and binary wire indices are
accounted for, including zero-gate projections. The constants in `softBound` are uniform,
and its hidden factor is polylogarithmic in `|C| * (1 + ⌈log₂ T⌉)`.
For non-power-of-two `T`, the truth table is padded with zero bits. The supplied least-height
conditions also cover `n = T = 0` and exclude `n = 0 < T` without a positivity assumption.

Sources: Z. Li, "Symmetric Exponential Time Requires Near-Maximum Circuit Size: Simplified,
Truly Uniform", STOC 2024, arXiv:2310.17762, Section 3.1 (Definition 3.1 and Lemma 3.2);
L. Chen, S. Hirahara and H. Ren, "Symmetric Exponential Time Requires Near-Maximum Circuit
Size", STOC 2024, arXiv:2309.12912 (Li's Section 3.1 cites its Lemma 3.2 for the circuit
bound on the output); O. Korten, "The Hardest Explicit Construction", FOCS 2021,
arXiv:2106.00875. The source does not fix the zero padding of the truth table for
non-power-of-two `T`. -/
public theorem ggm_tree_vertex_evaluation :
  ∃ a d : ℕ, 0 < a ∧
    ∀ (n T k : ℕ) (C : Circuit Boolean.signature n (2 * n))
      (hT : 4 * n ≤ T) (hcover : T ≤ 2 ^ k * n)
      (hminimal : ∀ r < k, 2 ^ r * n < T),
      let s := n + C.size + 2 * n + 1
      let bound := softBound a d s T
      (∀ (x : Fin n → Bool) (i j : ℕ) (hi : i ≤ k) (hj : j < 2 ^ i),
        ∃ memory : ℕ → Bool,
          Nonempty (StateTransition.EvalsToInTime (evalStep C x i j)
            (.load 0 (fun _ => false)) (some (.halt memory)) bound) ∧
          (∀ q : Fin n, memory q.val = vertex C x i j q)) ∧
      (∀ y ∈ Set.range (treeOutput C T k),
        ∃ D : Circuit Boolean.signature (Nat.clog 2 T) 1,
          D ∈ sizeClass bound (Nat.clog 2 T) 1 ∧
          D.Computes Boolean.interpretation (single (indexedBit T y))) := by
  refine ⟨100, 0, by decide, ?_⟩
  intro n T k C _ hc hm
  have hk := depth_le hc hm
  simp only [softBound, pow_zero, mul_one]
  constructor
  · intro x i j hi _
    obtain ⟨mem, ⟨run⟩, hmem⟩ := evaluator C x i j
    refine ⟨mem, ⟨⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩⟩, hmem⟩
    rw [Nat.mul_add _ 1, Nat.mul_one, Nat.mul_comm i]
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (hi.trans hk))
  · rintro _ ⟨x, rfl⟩
    obtain ⟨D, hD, hsize⟩ := (synth_tree C x hc hk).exists_circuit
    exact ⟨D, hsize, hD⟩

end Cslib.GGMTreeEvaluationWanted
