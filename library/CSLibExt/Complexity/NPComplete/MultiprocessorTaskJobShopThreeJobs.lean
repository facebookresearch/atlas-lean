/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobsDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to multiprocessor-task job shop with three jobs

The proof of `satDec_polyManyOneRed_multiprocessorTaskJobShopThreeJobs` uses the
NP-completeness of PARTITION. The reduction doubles the weights and gives each of the first
two jobs an idle-time budget of half the doubled total. In each stage the third job runs two
tasks of the item's weight, one on each worker's main machine, followed by a long spacer.
The timing of the first task determines which worker must idle for at least that weight.
Counting disjoint idle intervals recovers a partition.
Conversely, a partition gives a schedule by placing each pair early or late in its stage.

The encoder builds the three chains and the makespan bound in polynomial time using binary
arithmetic and bounded iteration over the framed weights. Malformed inputs to the PARTITION
reduction map to a rejected string.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobs

open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength eligible)
open BitstringEncoding

private structure Data where
  weights : List ℕ
  budget : ℕ

private abbrev Data.n (d : Data) : ℕ := d.weights.length
private def Data.scale (d : Data) : ℕ := 2 * d.budget + 1
private def Data.gap (d : Data) : ℕ := (d.n + 1) * (12 * d.scale)
private def Data.width (d : Data) : ℕ := d.gap + 12 * d.scale
private def Data.bound (d : Data) : ℕ := d.n * d.width + d.budget

-- Jobs 0 and 1 do the partitioned work. Job 2 places a pair of weight-length
-- tasks ahead of a spacer, with one spacer in each stage.
private def block (s gap a : ℕ) (j : Fin 3) (r : Fin 4) : ℕ × List ℕ :=
  match j.val, r.val with
  | 0, 0 => (2 * s, [1])
  | 0, 1 => (4 * s, [1])
  | 0, 2 => (2 * s, [3])
  | 0, _ => (gap + 4 * s, [1])
  | 1, 0 => (4 * s, [3])
  | 1, 1 => (4 * s, [2])
  | 1, 2 => (0, [2])
  | 1, _ => (gap + 4 * s, [2])
  | _, 0 => (a, [1])
  | _, 1 => (a, [2])
  | _, 2 => (gap, [3])
  | _, _ => (0, [3])

private def terminal : ℕ × List ℕ := (0, [3])

private def chain (s gap : ℕ) (j : Fin 3) (as : List ℕ) : List (ℕ × List ℕ) :=
  as.flatMap (fun a => List.ofFn (block s gap a j)) ++ [terminal]

private theorem chain_length (s gap : ℕ) (j : Fin 3) (as : List ℕ) :
    (chain s gap j as).length = 4 * as.length + 1 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [chain, List.flatMap_cons, List.append_assoc, List.length_append,
      List.length_ofFn, List.length_cons] at ih ⊢
    omega

private theorem chain_get (s gap : ℕ) (j : Fin 3) (as : List ℕ) (i : ℕ)
    (hi : i < as.length) (r : Fin 4) :
    (chain s gap j as)[4 * i + r.val]'(by rw [chain_length]; omega) =
      block s gap (as.getD i 0) j r := by
  induction as generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    have he : chain s gap j (a :: as) = List.ofFn (block s gap a j) ++ chain s gap j as := by
      simp [chain]
    cases i with
    | zero =>
      fin_cases r <;> simp [he]
    | succ i =>
      have hi' : i < as.length := by simpa using hi
      have hr : (List.ofFn (block s gap a j)).length ≤ 4 * (i + 1) + r.val := by
        rw [List.length_ofFn]
        omega
      simp only [he, List.getElem_append_right hr, List.length_ofFn, List.getD_cons_succ,
        show 4 * (i + 1) + r.val - 4 = 4 * i + r.val by omega]
      exact ih i hi'

private theorem chain_last (s gap : ℕ) (j : Fin 3) (as : List ℕ) :
    (chain s gap j as)[4 * as.length]'(by rw [chain_length]; omega) = terminal := by
  have h : (as.flatMap fun a => List.ofFn (block s gap a j)).length = 4 * as.length := by
    have := chain_length s gap j as
    simp only [chain, List.length_append, List.length_singleton] at this
    omega
  simp only [chain, List.getElem_append_right (Nat.le_of_eq h), h, Nat.sub_self]
  rfl

private def instanceOf (d : Data) : MPMJobShopInstance :=
  (3, List.ofFn (fun j : Fin 3 => chain d.scale d.gap j d.weights), d.bound)

private theorem instance_job (d : Data) (j : Fin 3) :
    (instanceOf d).2.1.get (j.cast (by simp [instanceOf])) =
      chain d.scale d.gap j d.weights := by
  fin_cases j <;> rfl

private theorem instance_job_length (d : Data) (j : Fin (instanceOf d).2.1.length) :
    ((instanceOf d).2.1.get j).length = 4 * d.n + 1 := by
  let j' : Fin 3 := j.cast (by simp [instanceOf])
  have hjob : (instanceOf d).2.1.get j = chain d.scale d.gap j' d.weights :=
    instance_job d j'
  rw [hjob, chain_length]

private def duration (d : Data) (j : Fin 3) (i : ℕ) (r : Fin 4) : ℕ :=
  (block d.scale d.gap (d.weights.getD i 0) j r).1

private def machines (d : Data) (j : Fin 3) (i : ℕ) (r : Fin 4) : List ℕ :=
  (block d.scale d.gap (d.weights.getD i 0) j r).2

private def taskAt (d : Data) (j : Fin 3) (k : ℕ) (hk : k ≤ 4 * d.n) :
    Operation (instanceOf d) :=
  ⟨j.cast (by simp [instanceOf]), ⟨k, by rw [instance_job_length]; omega⟩⟩

private theorem taskAt_opLength (d : Data) (j : Fin 3) (i : ℕ) (hi : i < d.n) (r : Fin 4) :
    opLength (instanceOf d) (taskAt d j (4 * i + r.val) (by omega)) =
      duration d j i r := by
  unfold opLength duration taskAt
  simp only [List.get_eq_getElem]
  simp only [← List.get_eq_getElem (l := (instanceOf d).2.1), instance_job]
  rw [chain_get _ _ _ _ _ hi r]

private theorem taskAt_eligible (d : Data) (j : Fin 3) (i : ℕ) (hi : i < d.n) (r : Fin 4) :
    eligible (instanceOf d) (taskAt d j (4 * i + r.val) (by omega)) =
      machines d j i r := by
  unfold eligible machines taskAt
  simp only [List.get_eq_getElem]
  simp only [← List.get_eq_getElem (l := (instanceOf d).2.1), instance_job]
  rw [chain_get _ _ _ _ _ hi r]

private theorem taskAt_terminal (d : Data) (j : Fin 3) :
    opLength (instanceOf d) (taskAt d j (4 * d.n) le_rfl) = 0 := by
  unfold opLength taskAt
  simp only [List.get_eq_getElem]
  simp only [← List.get_eq_getElem (l := (instanceOf d).2.1), instance_job]
  rw [chain_last]
  rfl

private theorem instance_wf (d : Data) : WellFormed (instanceOf d) := by
  have hmachine : ∀ a j r, ∃ m : ℕ, (block d.scale d.gap a j r).2 = [m] ∧
      1 ≤ m ∧ m ≤ 3 := by
    intro a j r
    fin_cases j <;> fin_cases r <;> simp [block]
  have htask : ∀ job ∈ (instanceOf d).2.1, ∀ t ∈ job,
      ∃ m : ℕ, t.2 = [m] ∧ 1 ≤ m ∧ m ≤ 3 := by
    intro job hj t ht
    rw [instanceOf, List.mem_ofFn] at hj
    obtain ⟨j, rfl⟩ := hj
    simp only [chain, List.mem_append, List.mem_flatMap, List.mem_ofFn,
      List.mem_singleton] at ht
    rcases ht with ⟨a, _, r, rfl⟩ | rfl
    · exact hmachine a j r
    · exact ⟨3, rfl, by decide, le_rfl⟩
  refine ⟨⟨rfl, ?_, ?_, ?_⟩, by simp [instanceOf]⟩
  · intro job hj
    rw [instanceOf, List.mem_ofFn] at hj
    obtain ⟨j, rfl⟩ := hj
    intro h
    have := congrArg List.length h
    rw [chain_length] at this
    simp at this
  · intro job hj t ht
    obtain ⟨m, hm, _, _⟩ := htask job hj t ht
    simp [hm]
  · intro job hj t ht m hm
    obtain ⟨m', hm', hlo, hhi⟩ := htask job hj t ht
    have : m = m' := by simpa [hm'] using hm
    subst m
    exact ⟨hlo, hhi⟩

private def slot (k : ℕ) : Fin 4 := ⟨k % 4, Nat.mod_lt _ (by decide)⟩

private theorem slot_index (i : ℕ) (r : Fin 4) :
    (4 * i + r.val) / 4 = i ∧ slot (4 * i + r.val) = r := by
  have hr := r.isLt
  refine ⟨by omega, Fin.ext ?_⟩
  change (4 * i + r.val) % 4 = r.val
  omega

private theorem exists_slot (k : ℕ) : ∃ (i : ℕ) (r : Fin 4), k = 4 * i + r.val := by
  refine ⟨k / 4, slot k, ?_⟩
  change k = 4 * (k / 4) + k % 4
  omega

private def lengthAt (d : Data) (j : Fin 3) (k : ℕ) : ℕ :=
  duration d j (k / 4) (slot k)

private theorem lengthAt_index (d : Data) (j : Fin 3) (i : ℕ) (r : Fin 4) :
    lengthAt d j (4 * i + r.val) = duration d j i r := by
  obtain ⟨hi, hr⟩ := slot_index i r
  simp [lengthAt, hi, hr]

private theorem taskAt_length (d : Data) (j : Fin 3) (k : ℕ) (hk : k < 4 * d.n) :
    opLength (instanceOf d) (taskAt d j k (by omega)) = lengthAt d j k := by
  have he : 4 * (k / 4) + (slot k).val = k := by change 4 * (k / 4) + k % 4 = k; omega
  simpa only [lengthAt, he] using
    taskAt_opLength d j (k / 4) (by omega) (slot k)

private theorem exists_taskAt (d : Data) (t : Operation (instanceOf d)) :
    ∃ (j : Fin 3) (k : ℕ) (hk : k ≤ 4 * d.n), t = taskAt d j k hk := by
  rcases t with ⟨j, k⟩
  let j' : Fin 3 := j.cast (by simp [instanceOf])
  have hlen := instance_job_length d j
  have hk := k.isLt
  exact ⟨j', k.val, by omega, rfl⟩

private def Before (s p t q : ℕ) : Prop := s + p ≤ t ∨ t + q ≤ s

private structure Trace (d : Data) where
  time : Fin 3 → ℕ → ℕ
  next : ∀ j k, k < 4 * d.n → time j k + lengthAt d j k ≤ time j (k + 1)
  deadline : ∀ j, time j (4 * d.n) ≤ d.bound
  apart : ∀ (j j' : Fin 3) (i i' : ℕ) (r r' : Fin 4),
    j ≠ j' → i < d.n → i' < d.n →
    (∃ m ∈ machines d j i r, m ∈ machines d j' i' r') →
    0 < duration d j i r → 0 < duration d j' i' r' →
    Before (time j (4 * i + r.val)) (duration d j i r)
      (time j' (4 * i' + r'.val)) (duration d j' i' r')

private theorem walk {N : ℕ} {t p c : ℕ → ℕ}
    (ht : ∀ k < N, t k + c k ≤ t (k + 1))
    (hp : ∀ k < N, p (k + 1) ≤ p k + c k) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    t a + p b ≤ t b + p a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    rfl
  | succ b ih =>
    by_cases h : a = b + 1
    · subst a
      rfl
    · have h₁ := ih (by omega) (by omega)
      have h₂ := ht b (by omega)
      have h₃ := hp b (by omega)
      omega

private theorem Trace.time_mono {d : Data} (tr : Trace d) (j : Fin 3) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ 4 * d.n) : tr.time j a ≤ tr.time j b := by
  simpa using walk (tr.next j) (p := fun _ => 0) (by simp) hab hb

private theorem Trace.end_le {d : Data} (tr : Trace d) (j : Fin 3) {a b : ℕ}
    (hab : a < b) (hb : b ≤ 4 * d.n) :
    tr.time j a + lengthAt d j a ≤ tr.time j b :=
  (tr.next j a (by omega)).trans (tr.time_mono j (by omega) hb)

private theorem trace_of_feasible (d : Data) (h : MultiprocessorTaskJobShopThreeJobsFeasible
    (instanceOf d)) : Nonempty (Trace d) := by
  obtain ⟨σ, hσ, hK⟩ := h
  let t (j : Fin 3) (k : ℕ) := if hk : k ≤ 4 * d.n then σ (taskAt d j k hk) else 0
  refine ⟨⟨t, ?_, ?_, ?_⟩⟩
  · intro j k hk
    simp only [t, dite_eq_left (Nat.le_of_lt hk), dite_eq_left (show k + 1 ≤ 4 * d.n by omega),
      ← taskAt_length d j k hk]
    exact hσ.2 _ (taskAt d j k (by omega)).2 (taskAt d j (k + 1) (by omega)).2 rfl
  · intro j
    have h : σ (taskAt d j (4 * d.n) le_rfl) +
        opLength (instanceOf d) (taskAt d j (4 * d.n) le_rfl) ≤ d.bound :=
      hK (taskAt d j (4 * d.n) le_rfl).1 (taskAt d j (4 * d.n) le_rfl).2
        (instance_job_length d (taskAt d j (4 * d.n) le_rfl).1).symm
    simpa only [t, dite_eq_left le_rfl, taskAt_terminal, Nat.add_zero] using h
  · intro j j' i i' r r' hne hi hi' hm hp hp'
    have hne' : taskAt d j (4 * i + r.val) (by omega) ≠
        taskAt d j' (4 * i' + r'.val) (by omega) := by
      intro he
      exact hne (Fin.ext (congrArg (fun o => o.1.val) he))
    have hs := hσ.1 _ _ hne'
    rw [taskAt_eligible d j i hi r, taskAt_eligible d j' i' hi' r',
      taskAt_opLength d j i hi r, taskAt_opLength d j' i' hi' r'] at hs
    simpa [Before, t, dite_eq_left (by have := r.isLt; omega : 4 * i + r.val ≤ 4 * d.n),
      dite_eq_left (by have := r'.isLt; omega : 4 * i' + r'.val ≤ 4 * d.n)] using hs hm hp hp'

private theorem feasible_of_trace (d : Data) (tr : Trace d) :
    MultiprocessorTaskJobShopThreeJobsFeasible (instanceOf d) := by
  let σ (o : Operation (instanceOf d)) := tr.time (o.1.cast (by simp [instanceOf])) o.2.val
  have hσ (j : Fin 3) (k : ℕ) (hk : k ≤ 4 * d.n) :
      σ (taskAt d j k hk) = tr.time j k := rfl
  refine ⟨σ, ⟨?_, ?_⟩, ?_⟩
  · intro t t' hne hm hp hp'
    obtain ⟨j, k, hk, rfl⟩ := exists_taskAt d t
    obtain ⟨j', l, hl, rfl⟩ := exists_taskAt d t'
    have hk' : k < 4 * d.n := by
      rcases lt_or_eq_of_le hk with h | rfl
      · exact h
      · simp [taskAt_terminal] at hp
    have hl' : l < 4 * d.n := by
      rcases lt_or_eq_of_le hl with h | rfl
      · exact h
      · simp [taskAt_terminal] at hp'
    rw [hσ, hσ]
    by_cases he : j = j'
    · subst j'
      rw [taskAt_length d j k hk', taskAt_length d j l hl']
      rcases lt_trichotomy k l with h | rfl | h
      · exact Or.inl (tr.end_le j h hl)
      · exact (hne rfl).elim
      · exact Or.inr (tr.end_le j h hk)
    · obtain ⟨i, r, rfl⟩ := exists_slot k
      obtain ⟨i', r', rfl⟩ := exists_slot l
      rw [taskAt_eligible d j i (by omega), taskAt_eligible d j' i' (by omega)] at hm
      rw [taskAt_opLength d j i (by omega)] at hp ⊢
      rw [taskAt_opLength d j' i' (by omega)] at hp' ⊢
      exact tr.apart j j' i i' r r' he (by omega) (by omega) hm hp hp'
  · intro j k l hkl
    let j' : Fin 3 := j.cast (by simp [instanceOf])
    have hlen := instance_job_length d j
    have hl := l.isLt
    change σ (taskAt d j' k.val (by omega)) + opLength _ (taskAt d j' k.val (by omega)) ≤
      σ (taskAt d j' l.val (by omega))
    rw [hσ, hσ, taskAt_length d j' k.val (by omega), hkl]
    exact tr.next j' k.val (by omega)
  · intro j k hk
    let j' : Fin 3 := j.cast (by simp [instanceOf])
    have hlen := instance_job_length d j
    have h : k.val = 4 * d.n := by omega
    have he : (⟨j, k⟩ : Operation (instanceOf d)) = taskAt d j' (4 * d.n) le_rfl := by
      have hk' : k = (taskAt d j' (4 * d.n) le_rfl).2 := Fin.ext h
      exact congrArg (Sigma.mk j) hk'
    rw [he, hσ, taskAt_terminal, Nat.add_zero]
    exact tr.deadline j'

private def offset (s : ℕ) (j : Fin 3) (r : Fin 4) : ℕ :=
  if j = 0 then
    match r.val with
    | 0 => 0
    | 1 => 2 * s
    | 2 => 6 * s
    | _ => 8 * s
  else
    match r.val with
    | 0 => 0
    | 1 => 4 * s
    | _ => 8 * s

private def nominal (d : Data) (j : Fin 3) (k : ℕ) : ℕ :=
  (k / 4) * d.width + offset d.scale j (slot k)

private theorem nominal_index (d : Data) (j : Fin 3) (i : ℕ) (r : Fin 4) :
    nominal d j (4 * i + r.val) = i * d.width + offset d.scale j r := by
  obtain ⟨hi, hr⟩ := slot_index i r
  simp [nominal, hi, hr]

private theorem nominal_zero (d : Data) (j : Fin 3) : nominal d j 0 = 0 := by
  change _ + (if j = 0 then 0 else 0) = _
  simp

private theorem nominal_boundary (d : Data) (j : Fin 3) (i : ℕ) :
    nominal d j (4 * i) = i * d.width := by
  have h := nominal_index d j i (0 : Fin 4)
  simpa [offset] using h

private theorem nominal_next (d : Data) (j : Fin 3) (hj : j ≠ 2) (k : ℕ) :
    nominal d j (k + 1) = nominal d j k + lengthAt d j k := by
  obtain ⟨i, r, rfl⟩ := exists_slot k
  rw [lengthAt_index, nominal_index]
  fin_cases r
  · change nominal d j (4 * i + (1 : Fin 4).val) = _
    rw [nominal_index d j i (1 : Fin 4)]
    fin_cases j <;> simp_all [offset, duration, block]
  · change nominal d j (4 * i + (2 : Fin 4).val) = _
    rw [nominal_index d j i (2 : Fin 4)]
    fin_cases j <;> simp_all [offset, duration, block] <;> omega
  · change nominal d j (4 * i + (3 : Fin 4).val) = _
    rw [nominal_index d j i (3 : Fin 4)]
    fin_cases j <;> simp_all [offset, duration, block]
    omega
  · change nominal d j (4 * (i + 1)) = _
    rw [nominal_boundary]
    fin_cases j <;> simp_all [offset, duration, block, Nat.add_mul, Data.width] <;> omega

private theorem Trace.drift {d : Data} (tr : Trace d) (j : Fin 3) (hj : j ≠ 2) {k : ℕ}
    (hk : k ≤ 4 * d.n) :
    nominal d j k ≤ tr.time j k ∧ tr.time j k ≤ nominal d j k + d.budget := by
  have he (l : ℕ) (_ : l < 4 * d.n) :
      nominal d j (l + 1) ≤ nominal d j l + lengthAt d j l := by
    rw [nominal_next d j hj]
  have hlo := walk (tr.next j) he (Nat.zero_le k) hk
  have hhi := walk (tr.next j) he hk le_rfl
  rw [nominal_zero] at hlo
  rw [nominal_boundary] at hhi
  have := tr.deadline j
  unfold Data.bound at this
  omega

-- Ignore the two weight-length tasks when bounding the clock's progress.
private def clockBase (d : Data) (k : ℕ) : ℕ := ((k + 1) / 4) * d.gap

private theorem clockBase_next (d : Data) (k : ℕ) :
    clockBase d (k + 1) ≤ clockBase d k + lengthAt d 2 k := by
  obtain ⟨i, r, rfl⟩ := exists_slot k
  rw [lengthAt_index]
  have h₀ : (4 * i + 1) / 4 = i := by omega
  have h₁ : (4 * i + 2) / 4 = i := by omega
  have h₂ : (4 * i + 3) / 4 = i := by omega
  have h₃ : (4 * i + 4) / 4 = i + 1 := by omega
  have h₄ : (4 * i + 5) / 4 = i + 1 := by omega
  fin_cases r <;>
    simp [clockBase, duration, block, Nat.add_assoc, h₀, h₁, h₂, h₃, h₄, Nat.add_mul]

private theorem Trace.clock_range {d : Data} (tr : Trace d) {i : ℕ} (hi : i < d.n) :
    i * d.gap ≤ tr.time 2 (4 * i) ∧
      tr.time 2 (4 * i + 1) + d.weights.getD i 0 ≤
        i * d.width + d.n * (12 * d.scale) + d.budget := by
  have hb : 4 * i + 2 ≤ 4 * d.n := by omega
  have hbase (k : ℕ) (_ : k < 4 * d.n) := clockBase_next d k
  have h₀ := walk (tr.next 2) hbase (Nat.zero_le (4 * i)) (by omega : 4 * i ≤ 4 * d.n)
  have h₁ := walk (tr.next 2) hbase hb le_rfl
  have h₂ := tr.next 2 (4 * i + 1) (by omega)
  have he := lengthAt_index d 2 i (1 : Fin 4)
  change lengthAt d 2 (4 * i + 1) = d.weights.getD i 0 at he
  have hdiv (a : ℕ) : (4 * a + 1) / 4 = a := by omega
  have hdiv' : (4 * i + 2 + 1) / 4 = i := by omega
  simp only [clockBase, hdiv, hdiv'] at h₀ h₁
  rw [show (0 + 1) / 4 = 0 by decide, Nat.zero_mul, Nat.add_zero] at h₀
  rw [he] at h₂
  change tr.time 2 (4 * i + 1) + d.weights.getD i 0 ≤ tr.time 2 (4 * i + 2) at h₂
  have h₃ := tr.deadline 2
  have he' : d.n * d.width = d.n * d.gap + d.n * (12 * d.scale) := by
    simp [Data.width, Nat.mul_add]
  have he'' : i * d.width = i * d.gap + i * (12 * d.scale) := by
    simp [Data.width, Nat.mul_add]
  unfold Data.bound at h₃
  omega

private theorem sum_weights (as : List ℕ) :
    (∑ i ∈ Finset.range as.length, as.getD i 0) = as.sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simpa [Finset.sum_range_succ', Nat.add_comm] using ih

private def selected (as : List ℕ) (choose : ℕ → Bool) : ℕ :=
  ∑ i ∈ Finset.range as.length, if choose i then as.getD i 0 else 0

private theorem selected_complement (as : List ℕ) (choose : ℕ → Bool) :
    selected as choose + selected as (fun i => !choose i) = as.sum := by
  rw [selected, selected, ← Finset.sum_add_distrib, ← sum_weights as]
  apply Finset.sum_congr rfl
  intro i _
  cases choose i <;> simp

private theorem selected_cons (a : ℕ) (as : List ℕ) (choose : ℕ → Bool) :
    selected (a :: as) choose =
      (if choose 0 then a else 0) + selected as (fun i => choose (i + 1)) := by
  simp [selected, Finset.sum_range_succ', Nat.add_comm]

private theorem exists_color_of_sublist {as bs : List ℕ} (h : bs.Sublist as) :
    ∃ choose : ℕ → Bool, selected as choose = bs.sum := by
  induction h with
  | slnil => exact ⟨fun _ => false, by simp [selected]⟩
  | cons a _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨fun | 0 => false | i + 1 => c i, by simp [selected_cons, hc]⟩
  | cons_cons a _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨fun | 0 => true | i + 1 => c i, by simp [selected_cons, hc]⟩

private theorem sublist_of_color (as : List ℕ) (choose : ℕ → Bool) :
    ∃ bs : List ℕ, bs.Sublist as ∧ bs.sum = selected as choose := by
  induction as generalizing choose with
  | nil => exact ⟨[], .slnil, by simp [selected]⟩
  | cons a as ih =>
    obtain ⟨bs, hs, he⟩ := ih (fun i => choose (i + 1))
    cases hc : choose 0
    · exact ⟨bs, hs.cons a, by simp [selected_cons, hc, he]⟩
    · exact ⟨a :: bs, hs.cons_cons a, by simp [selected_cons, hc, he]⟩

private theorem Data.weight_lt (d : Data) (hs : d.weights.sum = 2 * d.budget)
    {i : ℕ} (hi : i < d.n) : d.weights.getD i 0 < d.scale := by
  have hm : d.weights.getD i 0 ∈ d.weights := by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have hw : d.weights.getD i 0 ≤ d.weights.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) _ hm
  unfold Data.scale
  omega

private theorem Data.gap_eq (d : Data) :
    d.gap = d.n * (12 * d.scale) + 12 * d.scale := by
  simp [Data.gap, Nat.add_mul]

private theorem Data.slack_lt (d : Data) : d.budget < d.scale := by simp only [Data.scale]; omega

private theorem Trace.clock_end {d : Data} (tr : Trace d) {i : ℕ} (hi : i < d.n) :
    tr.time 2 (4 * i + 1) + d.weights.getD i 0 ≤ (i + 1) * d.width := by
  have h := (tr.clock_range hi).2
  have hg := d.gap_eq
  have hb := d.slack_lt
  rw [Nat.add_mul, Nat.one_mul]
  unfold Data.width at *
  omega

private theorem Trace.clock_after_earlier {d : Data} (tr : Trace d) {i k : ℕ}
    (hk : k < i) (hi : i < d.n) :
    k * d.width + 9 * d.scale ≤ tr.time 2 (4 * i) := by
  have h₀ := (tr.clock_range hi).1
  have h₁ := Nat.mul_le_mul_right d.width (show k + 1 ≤ i by omega)
  have h₂ := Nat.mul_le_mul_right (12 * d.scale) (show i ≤ d.n by omega)
  have h₃ := d.gap_eq
  rw [Nat.add_mul, Nat.one_mul] at h₁
  have h₄ : i * d.width = i * d.gap + i * (12 * d.scale) := by
    simp [Data.width, Nat.mul_add]
  have h₅ := d.slack_lt
  change k * d.width + (d.gap + 12 * d.scale) ≤ i * d.width at h₁
  omega

private theorem before_disjoint {s p t q : ℕ} (h : Before s p t q) :
    Disjoint (Finset.Ico s (s + p)) (Finset.Ico t (t + q)) := by
  rw [Finset.disjoint_left]
  intro k h₁ h₂
  have h₃ := Finset.mem_Ico.mp h₁
  have h₄ := Finset.mem_Ico.mp h₂
  rcases h with h | h <;> omega

-- Near the start of a stage, the clock's first task uses idle time from job 0.
-- Farther into the stage, its second task uses idle time from job 1.
private theorem Trace.charge {d : Data} (tr : Trace d) (hs : d.weights.sum = 2 * d.budget)
    (a : Bool) {i k : ℕ} (hi : i < d.n) (hk : k < d.n) (r : Fin 4)
    (ha : a = decide (tr.time 2 (4 * i) < i * d.width + 5 * d.scale)) :
    let j : Fin 3 := if a then 0 else 1
    let first := tr.time 2 (4 * i + if a then 0 else 1)
    let work := tr.time j (4 * k + r.val)
    Disjoint (Finset.Ico work (work + duration d j k r))
      (Finset.Ico first (first + d.weights.getD i 0)) := by
  have hn := r.isLt
  have hd₀ := tr.drift 0 (by decide) (k := 4 * k + r.val) (by omega)
  have hd₁ := tr.drift 1 (by decide) (k := 4 * k + r.val) (by omega)
  rw [nominal_index] at hd₀ hd₁
  have hseq := tr.next 2 (4 * i) (by omega)
  have he := lengthAt_index d (2 : Fin 3) i (0 : Fin 4)
  change lengthAt d 2 (4 * i) = d.weights.getD i 0 at he
  rw [he] at hseq
  have hprevious : k < i → k * d.width + 9 * d.scale ≤ tr.time 2 (4 * i) :=
    fun h => tr.clock_after_earlier h hi
  have hfuture : i < k → tr.time 2 (4 * i + 1) + d.weights.getD i 0 ≤ k * d.width :=
    fun h => (tr.clock_end hi).trans (Nat.mul_le_mul_right _ (by omega))
  have hw := d.weight_lt hs hi
  have hb := d.slack_lt
  by_cases hp : 0 < d.weights.getD i 0
  · cases a with
    | true =>
      have hcut : tr.time 2 (4 * i) < i * d.width + 5 * d.scale := by
        simpa using ha.symm
      simp only [↓reduceIte, Nat.add_zero]
      fin_cases r
      · apply before_disjoint
        exact tr.apart 0 2 k i 0 0 (by decide) hk hi ⟨1, by simp [machines, block],
          by simp [machines, block]⟩ (by simp [duration, block]; omega) hp
      · apply before_disjoint
        exact tr.apart 0 2 k i 1 0 (by decide) hk hi ⟨1, by simp [machines, block],
          by simp [machines, block]⟩ (by simp [duration, block]; omega) hp
      · apply before_disjoint
        change Before (tr.time 0 (4 * k + 2)) (2 * d.scale)
          (tr.time 2 (4 * i)) (d.weights.getD i 0)
        unfold Before
        simp [offset] at hd₀
        rcases lt_trichotomy k i with h | rfl | h
        · have := hprevious h
          omega
        · omega
        · have := hfuture h
          omega
      · apply before_disjoint
        exact tr.apart 0 2 k i 3 0 (by decide) hk hi ⟨1, by simp [machines, block],
          by simp [machines, block]⟩ (by simp [duration, block]; omega) hp
    | false =>
      have hcut : i * d.width + 5 * d.scale ≤ tr.time 2 (4 * i) := by
        simpa using ha.symm
      simp only [Bool.false_eq_true, ↓reduceIte]
      fin_cases r
      · apply before_disjoint
        change Before (tr.time 1 (4 * k)) (4 * d.scale)
          (tr.time 2 (4 * i + 1)) (d.weights.getD i 0)
        unfold Before
        simp [offset] at hd₁
        rcases lt_trichotomy k i with h | rfl | h
        · have := hprevious h
          omega
        · omega
        · have := hfuture h
          omega
      · apply before_disjoint
        exact tr.apart 1 2 k i 1 1 (by decide) hk hi ⟨2, by simp [machines, block],
          by simp [machines, block]⟩ (by simp [duration, block]; omega) hp
      · simp [duration, block]
      · apply before_disjoint
        exact tr.apart 1 2 k i 3 1 (by decide) hk hi ⟨2, by simp [machines, block],
          by simp [machines, block]⟩ (by simp [duration, block]; omega) hp
  · rw [show d.weights.getD i 0 = 0 by omega]
    simp

private theorem sum_busy (d : Data) (j : Fin 3) (hj : j ≠ 2) (m : ℕ) :
    (∑ k ∈ Finset.range m, lengthAt d j k) = nominal d j m := by
  induction m with
  | zero => simp [nominal_zero]
  | succ m ih => rw [Finset.sum_range_succ, ih, ← nominal_next d j hj]

-- For each worker, count its processing intervals and the clock intervals charged
-- to it inside the common deadline. The processing intervals already use n * width.
private theorem Trace.budget_le {d : Data} (tr : Trace d) (hs : d.weights.sum = 2 * d.budget)
    (a : Bool) :
    selected d.weights (fun i => decide
      (a = decide (tr.time 2 (4 * i) < i * d.width + 5 * d.scale))) ≤ d.budget := by
  let j : Fin 3 := if a then 0 else 1
  let r : Fin 4 := if a then 0 else 1
  let busy k := Finset.Ico (tr.time j k) (tr.time j k + lengthAt d j k)
  let clock i := tr.time 2 (4 * i + r.val)
  let cost i := if a = decide (tr.time 2 (4 * i) < i * d.width + 5 * d.scale)
    then d.weights.getD i 0 else 0
  let used i := Finset.Ico (clock i) (clock i + cost i)
  have hj : j ≠ 2 := by cases a <;> decide
  have hr (i : ℕ) : duration d 2 i r = d.weights.getD i 0 := by
    cases a <;> rfl
  have hc (i : ℕ) : cost i ≤ d.weights.getD i 0 := by dsimp [cost]; split <;> simp
  have hdB : (Finset.range (4 * d.n) : Set ℕ).PairwiseDisjoint busy := by
    intro k hk l hl hne
    simp only [Finset.mem_coe, Finset.mem_range] at hk hl
    rcases lt_or_gt_of_ne hne with h | h
    · exact before_disjoint (Or.inl (tr.end_le j h (by omega)))
    · exact before_disjoint (Or.inr (tr.end_le j h (by omega)))
  have hdU : (Finset.range d.n : Set ℕ).PairwiseDisjoint used := by
    have h (i l : ℕ) (hl : l < d.n) (hil : i < l) : clock i + cost i ≤ clock l := by
      have he := tr.end_le 2 (a := 4 * i + r.val) (b := 4 * l + r.val)
        (by omega) (by have := r.isLt; omega)
      rw [lengthAt_index, hr] at he
      dsimp [clock]
      have := hc i
      omega
    intro i hi l hl hne
    simp only [Finset.mem_coe, Finset.mem_range] at hi hl
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact before_disjoint (Or.inl (h i l hl h'))
    · exact before_disjoint (Or.inr (h l i hi h'))
  let workers := (Finset.range (4 * d.n)).biUnion busy
  let charges := (Finset.range d.n).biUnion used
  have hd : Disjoint workers charges := by
    rw [Finset.disjoint_left]
    intro t ht hu
    obtain ⟨k, hk, ht⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨i, hi, hu⟩ := Finset.mem_biUnion.mp hu
    simp only [Finset.mem_range] at hk hi
    obtain ⟨l, s, rfl⟩ := exists_slot k
    by_cases ha : a = decide (tr.time 2 (4 * i) < i * d.width + 5 * d.scale)
    · have hd' := tr.charge hs a hi (show l < d.n by omega) s ha
      have he : Finset.Ico (clock i) (clock i + cost i) =
          Finset.Ico (clock i) (clock i + d.weights.getD i 0) := by simp [cost, ha]
      simp only [used, he] at hu
      simp only [busy, lengthAt_index] at ht
      cases a <;> exact Finset.disjoint_left.mp hd' ht hu
    · simp [used, cost, ha] at hu
  have hsub : workers ∪ charges ⊆ Finset.range d.bound := by
    intro t ht
    rcases Finset.mem_union.mp ht with h | h
    · obtain ⟨k, hk, hk'⟩ := Finset.mem_biUnion.mp h
      have he := tr.end_le j (Finset.mem_range.mp hk) le_rfl
      exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hk').2.trans_le (he.trans (tr.deadline j)))
    · obtain ⟨i, hi, hi'⟩ := Finset.mem_biUnion.mp h
      have he := tr.end_le 2 (a := 4 * i + r.val) (b := 4 * d.n)
        (by have := r.isLt; have := Finset.mem_range.mp hi; omega) le_rfl
      rw [lengthAt_index, hr] at he
      have hle : clock i + cost i ≤ d.bound :=
        (Nat.add_le_add_left (hc i) _).trans (he.trans (tr.deadline 2))
      exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hi').2.trans_le hle)
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at h
  dsimp [workers, charges] at h
  rw [Finset.card_biUnion hdB, Finset.card_biUnion hdU, Finset.card_range] at h
  simp only [busy, used, Nat.card_Ico, Nat.add_sub_cancel_left] at h
  rw [sum_busy d j hj, nominal_boundary] at h
  unfold Data.bound at h
  simpa only [selected, decide_eq_true_eq, cost, Data.n] using Nat.le_of_add_le_add_left h

private theorem sublist_of_trace {d : Data} (tr : Trace d) (hs : d.weights.sum = 2 * d.budget) :
    ∃ bs : List ℕ, bs.Sublist d.weights ∧ bs.sum = d.budget := by
  let c i := decide (tr.time 2 (4 * i) < i * d.width + 5 * d.scale)
  have h₀ : selected d.weights c ≤ d.budget := by
    simpa [c] using tr.budget_le hs true
  have h₁ : selected d.weights (fun i => !c i) ≤ d.budget := by
    have he (b : Bool) : decide (false = b) = !b := by cases b <;> rfl
    simpa only [he, c] using tr.budget_le hs false
  have hsum := selected_complement d.weights c
  obtain ⟨bs, hbs, h⟩ := sublist_of_color d.weights c
  exact ⟨bs, hbs, by omega⟩

private def prefixCost (d : Data) (c : ℕ → Bool) (a : Bool) (i : ℕ) : ℕ :=
  ∑ k ∈ Finset.range i, if a = c k then d.weights.getD k 0 else 0

private theorem prefixCost_succ (d : Data) (c : ℕ → Bool) (a : Bool) (i : ℕ) :
    prefixCost d c a (i + 1) =
      prefixCost d c a i + if a = c i then d.weights.getD i 0 else 0 :=
  Finset.sum_range_succ _ _

-- A true item delays worker 0 after its first task. A false item delays worker 1
-- before its last task. The prefix sums record the accumulated delays.
private def plannedSlot (d : Data) (c : ℕ → Bool) (j : Fin 3) (i : ℕ) (r : Fin 4) : ℕ :=
  i * d.width +
    match j.val, r.val with
    | 0, 0 => prefixCost d c true i
    | 0, _ => offset d.scale j r + prefixCost d c true (i + 1)
    | 1, 3 => 8 * d.scale + prefixCost d c false (i + 1)
    | 1, _ => offset d.scale j r + prefixCost d c false i
    | _, 0 =>
      if i < d.n then (if c i then 2 * d.scale + prefixCost d c true i else 7 * d.scale) else 0
    | _, 1 => if c i then 3 * d.scale else 8 * d.scale + prefixCost d c false i
    | _, 2 => 10 * d.scale
    | _, _ => 10 * d.scale + d.gap

private def planned (d : Data) (c : ℕ → Bool) (j : Fin 3) (k : ℕ) : ℕ :=
  plannedSlot d c j (k / 4) (slot k)

private theorem planned_index (d : Data) (c : ℕ → Bool) (j : Fin 3) (i : ℕ) (r : Fin 4) :
    planned d c j (4 * i + r.val) = plannedSlot d c j i r := by
  obtain ⟨hi, hr⟩ := slot_index i r
  simp [planned, hi, hr]

private theorem planned_zero (d : Data) (c : ℕ → Bool) (j : Fin 3) (i : ℕ) :
    planned d c j (4 * i) = plannedSlot d c j i 0 :=
  planned_index d c j i 0

private theorem planned_next (d : Data) (c : ℕ → Bool)
    (hc : ∀ a, prefixCost d c a d.n = d.budget)
    (hs : d.weights.sum = 2 * d.budget) (j : Fin 3) (k : ℕ) (hk : k < 4 * d.n) :
    planned d c j k + lengthAt d j k ≤ planned d c j (k + 1) := by
  obtain ⟨i, r, rfl⟩ := exists_slot k
  have hi : i < d.n := by have := r.isLt; omega
  have hprefix (a : Bool) : prefixCost d c a (i + 1) ≤ d.budget := by
    rw [← hc a]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have htrue := hprefix true
  have hfalse := hprefix false
  have ha := d.weight_lt hs hi
  have hb := d.slack_lt
  rw [List.getD_eq_getElem _ _ hi] at ha
  rw [lengthAt_index, planned_index]
  fin_cases r
  · change _ ≤ planned d c j (4 * i + (1 : Fin 4).val)
    rw [planned_index d c j i (1 : Fin 4)]
    fin_cases j <;> cases h : c i <;>
      simp [plannedSlot, offset, duration, block, prefixCost_succ, h, hi]
        at htrue hfalse ⊢ <;> omega
  · change _ ≤ planned d c j (4 * i + (2 : Fin 4).val)
    rw [planned_index d c j i (2 : Fin 4)]
    fin_cases j <;> cases h : c i <;>
      simp [plannedSlot, offset, duration, block, prefixCost_succ, h, hi]
        at htrue hfalse ⊢ <;> omega
  · change _ ≤ planned d c j (4 * i + (3 : Fin 4).val)
    rw [planned_index d c j i (3 : Fin 4)]
    fin_cases j <;>
      simp [plannedSlot, offset, duration, block, prefixCost_succ] <;> omega
  · change _ ≤ planned d c j (4 * (i + 1))
    rw [planned_zero]
    fin_cases j <;> cases h : c (i + 1) <;>
      simp [plannedSlot, offset, duration, block, h, Nat.add_mul, Data.width] <;>
      omega

private theorem Before.symm {s p t q : ℕ} : Before s p t q → Before t q s p :=
  Or.symm

private theorem planned_ab (d : Data) (c : ℕ → Bool)
    (hp : ∀ a i, i ≤ d.n → prefixCost d c a i ≤ d.budget)
    (i l : ℕ) (r s : Fin 4) (hi : i < d.n) (hl : l < d.n)
    (hm : ∃ m ∈ machines d 0 i r, m ∈ machines d 1 l s) :
    Before (plannedSlot d c 0 i r) (duration d 0 i r)
      (plannedSlot d c 1 l s) (duration d 1 l s) := by
  have h₁ := hp true (i + 1) (by omega)
  have h₂ := hp false l (by omega)
  have hslack := d.slack_lt
  have hslots : r = 2 ∧ s = 0 := by
    fin_cases r <;> fin_cases s <;> simp [machines, block] at hm ⊢
  obtain ⟨rfl, rfl⟩ := hslots
  change Before (i * d.width + (6 * d.scale + prefixCost d c true (i + 1))) (2 * d.scale)
    (l * d.width + (0 + prefixCost d c false l)) (4 * d.scale)
  unfold Before
  rcases lt_or_ge i l with h | h
  · have h' := Nat.mul_le_mul_right d.width (show i + 1 ≤ l by omega)
    rw [Nat.add_mul, Nat.one_mul] at h'
    change i * d.width + (d.gap + 12 * d.scale) ≤ l * d.width at h'
    omega
  · have h' := Nat.mul_le_mul_right d.width h
    omega

private theorem planned_worker_clock (d : Data) (c : ℕ → Bool)
    (hp : ∀ a i, i ≤ d.n → prefixCost d c a i ≤ d.budget)
    (hs : d.weights.sum = 2 * d.budget)
    (j : Fin 3) (hj : j ≠ 2) (i l : ℕ) (r s : Fin 4) (hi : i < d.n) (hl : l < d.n)
    (hm : ∃ m ∈ machines d j i r, m ∈ machines d 2 l s) (hpos : 0 < duration d j i r)
    (hpos' : 0 < duration d 2 l s) :
    Before (plannedSlot d c j i r) (duration d j i r)
      (plannedSlot d c 2 l s) (duration d 2 l s) := by
  have h₀ := hp true i (by omega)
  have h₁ := hp true (i + 1) (by omega)
  have h₂ := hp false i (by omega)
  have h₃ := hp false (i + 1) (by omega)
  have ha := d.weight_lt hs hl
  have hb := d.slack_lt
  have hmon₀ : i < l → i * d.width + d.width ≤ l * d.width := by
    intro h
    simpa [Nat.add_mul] using Nat.mul_le_mul_right d.width (show i + 1 ≤ l by omega)
  have hmon₁ : l < i → l * d.width + d.width ≤ i * d.width := by
    intro h
    simpa [Nat.add_mul] using Nat.mul_le_mul_right d.width (show l + 1 ≤ i by omega)
  rcases lt_trichotomy i l with h | rfl | h
  · have h' := hmon₀ h
    have h₄ := hp true l (by omega)
    have h₅ := hp false l (by omega)
    change i * d.width + (d.gap + 12 * d.scale) ≤ l * d.width at h'
    fin_cases j <;> fin_cases r <;> fin_cases s <;>
      simp [machines, duration, block] at hj hm hpos hpos' <;>
      cases hc : c l <;>
      simp [Before, plannedSlot, offset, duration, block, hc, hl] <;> omega
  · fin_cases j <;> fin_cases r <;> fin_cases s <;>
      simp [machines, duration, block] at hj hm hpos hpos' <;>
      cases hc : c i <;>
      simp [Before, plannedSlot, offset, duration, block, hc, hi, prefixCost_succ]
        at h₁ h₃ ⊢ <;> omega
  · have h' := hmon₁ h
    have h₄ := hp true l (by omega)
    have h₅ := hp false l (by omega)
    rw [List.getD_eq_getElem _ _ hl] at ha
    change l * d.width + (d.gap + 12 * d.scale) ≤ i * d.width at h'
    fin_cases j <;> fin_cases r <;> fin_cases s <;>
      simp [machines, duration, block] at hj hm hpos hpos' <;>
      cases hc : c l <;>
      simp [Before, plannedSlot, offset, duration, block, hc, hl] <;> omega

private theorem trace_of_sublist (d : Data) (hs : d.weights.sum = 2 * d.budget)
    {bs : List ℕ} (hbs : bs.Sublist d.weights) (he : bs.sum = d.budget) :
    Nonempty (Trace d) := by
  obtain ⟨c, hc⟩ := exists_color_of_sublist hbs
  rw [he] at hc
  have hcomp := selected_complement d.weights c
  have hc' : selected d.weights (fun i => !c i) = d.budget := by omega
  have htotal (a : Bool) : prefixCost d c a d.n = d.budget := by
    cases a
    · simpa [prefixCost, selected, Bool.false_eq] using hc'
    · simpa [prefixCost, selected] using hc
  have hp (a : Bool) (i : ℕ) (hi : i ≤ d.n) : prefixCost d c a i ≤ d.budget := by
    rw [← htotal a]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hi)
  refine ⟨⟨planned d c, planned_next d c htotal hs, ?_, ?_⟩⟩
  · intro j
    rw [planned_zero]
    fin_cases j <;> simp [plannedSlot, offset, htotal, Data.bound]
  · intro j j' i l r s hne hi hl hm hpos hpos'
    rw [planned_index, planned_index]
    have hm' : ∃ m ∈ machines d j' l s, m ∈ machines d j i r := by
      obtain ⟨m, h, h'⟩ := hm
      exact ⟨m, h', h⟩
    fin_cases j <;> fin_cases j'
    · exact (hne rfl).elim
    · exact planned_ab d c hp i l r s hi hl hm
    · exact planned_worker_clock d c hp hs 0 (by decide) i l r s hi hl hm hpos hpos'
    · exact (planned_ab d c hp l i s r hl hi hm').symm
    · exact (hne rfl).elim
    · exact planned_worker_clock d c hp hs 1 (by decide) i l r s hi hl hm hpos hpos'
    · exact (planned_worker_clock d c hp hs 0 (by decide) l i s r hl hi hm' hpos' hpos).symm
    · exact (planned_worker_clock d c hp hs 1 (by decide) l i s r hl hi hm' hpos' hpos).symm
    · exact (hne rfl).elim

private theorem instance_feasible_iff (d : Data) (hs : d.weights.sum = 2 * d.budget) :
    MultiprocessorTaskJobShopThreeJobsFeasible (instanceOf d) ↔
      ∃ bs : List ℕ, bs.Sublist d.weights ∧ bs.sum = d.budget := by
  constructor
  · intro h
    obtain ⟨tr⟩ := trace_of_feasible d h
    exact sublist_of_trace tr hs
  · rintro ⟨bs, hbs, he⟩
    obtain ⟨tr⟩ := trace_of_sublist d hs hbs he
    exact feasible_of_trace d tr

open ComplexityTheory Computability
open Function
open Cslib.Complexity.Karp
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open Cslib.Complexity.PolynomialEncoding (decoded_list_length_le)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyLengthLe polySize)

-- Mark each input frame with the code of one unit. The sum field of the PARTITION
-- transformation then gives the number of frames in binary.
private def countFrames (x : Bits) : Bits :=
  firstFrame (Partition.reduceToSubsetSum (marks (delimit (encodeNat 1)) x))

private theorem polyCountFrames : IsPolyTime countFrames :=
  ((polyBlocks [] (fun _ => []) (fun _ => delimit (encodeNat 1))).comp
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame

private theorem countFrames_encode (as : List ℕ) :
    countFrames (bitEncode as) = encodeNat as.length := by
  have units : marks (delimit (encodeNat 1)) (bitEncode as) =
      bitEncode (List.replicate as.length (1 : ℕ)) := by
    have h := marks_frames (as.map bitEncode) (delimit (encodeNat 1))
    simpa [bitEncode_eq_flatMap, List.flatMap_def, Function.comp_def] using h
  simp [countFrames, units, Partition.reduceToSubsetSum, encodeSS]

private def taskBits (m : ℕ) (p : Bits) : Bits :=
  delimit (delimit p ++ bitEncode ([m] : List ℕ))

private theorem taskBits_encode (m t : ℕ) :
    taskBits m (encodeNat t) = delimit (bitEncode ((t, [m]) : ℕ × List ℕ)) := rfl

private theorem polyTaskBits (m : ℕ) {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun x => taskBits m (f x)) :=
  (polyPack hf (polyConst (bitEncode ([m] : List ℕ)))).comp polyDelimit

private def emit (j : Fin 3) (fixed p : Bits) : Bits :=
  if j = 2 then taskBits 1 p ++ taskBits 2 p ++ fixed else fixed

private theorem polyEmit (j : Fin 3) {f p : Bits → Bits} (hf : IsPolyTime f) (hp : IsPolyTime p) :
    IsPolyTime (fun x => emit j (f x) (p x)) := by
  by_cases h : j = 2
  · simpa [emit, h] using polyAppend (polyAppend (polyTaskBits 1 hp) (polyTaskBits 2 hp)) hf
  · simpa [emit, h] using hf

private theorem emit_bound (j : Fin 3) (f p : Bits) :
    (emit j f p).length ≤ f.length + 8 * p.length + 24 := by
  have h₁ : (bitEncode ([1] : List ℕ)).length = 3 := by decide
  have h₂ : (bitEncode ([2] : List ℕ)).length = 5 := by decide
  by_cases h : j = 2
  · simp only [emit, h, ↓reduceIte, taskBits, length_delimit, List.length_append, h₁, h₂]
    omega
  · simp only [emit, h, ↓reduceIte]
    omega

-- Decreasing padding pays for the output copies in each bounded iteration.
private def capacity (f xs : Bits) : Bits :=
  List.replicate (128 * ((f ++ xs).length + 1) ^ 2) false

private def state (f xs out : Bits) : Bits :=
  delimit f ++ (delimit xs ++ (delimit out ++ capacity f xs))

private theorem polyCapacity : IsPolyTime (fun x : Bits =>
    List.replicate (128 * (x.length + 1) ^ 2) false) := by
  convert polySize (Polynomial.C 128 * (Polynomial.X + 1) ^ 2) using 2 with x
  simp

private theorem polyState {f xs out : Bits → Bits} (hf : IsPolyTime f) (hx : IsPolyTime xs)
    (ho : IsPolyTime out) : IsPolyTime (fun x => state (f x) (xs x) (out x)) :=
  polyPack hf (polyPack hx (polyPack ho ((polyAppend hf hx).comp polyCapacity)))

private def remaining (z : Bits) : Bits := firstFrame (afterFrame z)

private def extend (j : Fin 3) (z : Bits) : Bits :=
  if (remaining z).isEmpty then z
  else state (firstFrame z) (afterFrame (remaining z))
    (remaining (afterFrame z) ++ emit j (firstFrame z) (firstFrame (remaining z)))

private def step (j : Fin 3) (z : Bits) : Bits :=
  if (extend j z).length ≤ z.length then extend j z else z

private theorem polyStep (j : Fin 3) : IsPolyTime (step j) := by
  have identity : IsPolyTime (fun z : Bits => z) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hr : IsPolyTime remaining := polyAfterFrame.comp polyFirstFrame
  have ho := polyAfterFrame.comp hr
  have he : IsPolyTime (extend j) := by
    unfold extend
    exact polyIte (hr.comp polyIsEmpty) identity
      (polyState polyFirstFrame (hr.comp polyAfterFrame)
        (polyAppend ho (polyEmit j polyFirstFrame (hr.comp polyFirstFrame))))
  unfold step
  simpa only [Function.comp_def, decide_eq_true_eq] using
    polyIte ((polyPair identity he).comp polyLengthLe) he identity

private theorem step_nil (j : Fin 3) (f out : Bits) :
    step j (state f [] out) = state f [] out := by simp [step, extend, state, remaining]

private theorem step_cons (j : Fin 3) (f p xs out : Bits) :
    step j (state f (delimit p ++ xs) out) = state f xs (out ++ emit j f p) := by
  have hne : (delimit p ++ xs).isEmpty = false := by cases p <;> rfl
  have he : extend j (state f (delimit p ++ xs) out) = state f xs (out ++ emit j f p) := by
    simp [extend, state, remaining, hne]
  rw [step, he, ite_eq_left]
  simp only [state, capacity, length_delimit, List.length_append, List.length_replicate]
  have he' := emit_bound j f p
  let u := f.length + xs.length + 1
  let q := 2 * p.length + 1
  have hlarge : f.length + 8 * p.length + 24 ≤ 32 * (2 * u + q) := by
    dsimp [u, q]
    omega
  have hmul := Nat.le_mul_of_pos_left (32 * (2 * u + q)) (show 0 < q by simp [q])
  dsimp [u, q] at hlarge hmul
  nlinarith

private def writeBlocks (j : Fin 3) (f xs : Bits) : Bits :=
  let init := state f xs []
  remaining (afterFrame ((step j)^[(bitEncode init).length + 1] init))

private theorem polyWriteBlocks (j : Fin 3) {f xs : Bits → Bits} (hf : IsPolyTime f)
    (hx : IsPolyTime xs) : IsPolyTime (fun x => writeBlocks j (f x) (xs x)) := by
  have hloop := IsPolyTime.iterate (polyStep j) 0 (by
    intro x
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold step
    split <;> omega)
  exact ((polyState hf hx (polyConst [])).comp hloop).comp
    ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)

private theorem run_steps (j : Fin 3) (f : Bits) (as : List ℕ) (k : ℕ) (out : Bits)
    (hk : as.length ≤ k) :
    remaining (afterFrame ((step j)^[k] (state f (bitEncode as) out))) =
      out ++ as.flatMap (fun a => emit j f (encodeNat a)) := by
  induction as generalizing k out with
  | nil =>
    change remaining (afterFrame ((step j)^[k] (state f [] out))) = out ++ []
    rw [Function.iterate_fixed (step_nil j f out)]
    simp [remaining, state]
  | cons a as ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply, bitEncode_cons, step_cons, ih _ _ (by simpa using hk)]
      simp [List.append_assoc]

private theorem writeBlocks_encode (j : Fin 3) (f : Bits) (as : List ℕ) :
    writeBlocks j f (bitEncode as) = as.flatMap (fun a => emit j f (encodeNat a)) := by
  rw [writeBlocks, run_steps, List.nil_append]
  have h := decoded_list_length_le (bitDecode_bitEncode as)
  simp only [length_bitEncode_bits, state, length_delimit, List.length_append]
  omega

private def template (j : Fin 3) (s gap last : Bits) : Bits :=
  if j = 0 then
    taskBits 1 s ++ taskBits 1 (false :: s) ++ taskBits 3 s ++ taskBits 1 last
  else if j = 1 then
    taskBits 3 (false :: s) ++ taskBits 2 (false :: s) ++ taskBits 2 [] ++ taskBits 2 last
  else taskBits 3 gap ++ taskBits 3 []

private theorem polyTemplate (j : Fin 3) {s g l : Bits → Bits}
    (hs : IsPolyTime s) (hg : IsPolyTime g) (hl : IsPolyTime l) :
    IsPolyTime (fun x => template j (s x) (g x) (l x)) := by
  have ht := polyAppend (polyConst [false]) hs
  fin_cases j
  · exact polyAppend (polyAppend (polyAppend (polyTaskBits 1 hs) (polyTaskBits 1 ht))
      (polyTaskBits 3 hs)) (polyTaskBits 1 hl)
  · exact polyAppend (polyAppend (polyAppend (polyTaskBits 3 ht) (polyTaskBits 2 ht))
      (polyTaskBits 2 (polyConst []))) (polyTaskBits 2 hl)
  · exact polyAppend (polyTaskBits 3 hg) (polyTaskBits 3 (polyConst []))

private def rawWeights (x : Bits) : Bits := afterFrame x
private def rawCount (x : Bits) : Bits := countFrames (rawWeights x)
private def rawScale (x : Bits) : Bits :=
  encodeNat (2 * decodeNat (firstFrame x) + 1)

private def rawGap (x : Bits) : Bits :=
  encodeNat ((decodeNat (rawCount x) + 1) * (12 * decodeNat (rawScale x)))

private def rawLast (x : Bits) : Bits :=
  encodeNat (decodeNat (rawGap x) + 4 * decodeNat (rawScale x))

private def rawBound (x : Bits) : Bits :=
  let width := decodeNat (rawGap x) + 12 * decodeNat (rawScale x)
  encodeNat (decodeNat (rawCount x) * width + decodeNat (firstFrame x))

private theorem polyRawFields :
    IsPolyTime (fun x => encodeNat (2 * (2 * decodeNat (firstFrame x) + 1))) ∧
    IsPolyTime rawGap ∧ IsPolyTime rawLast ∧ IsPolyTime rawBound := by
  have hn : IsPolyTime rawCount := polyAfterFrame.comp polyCountFrames
  have scale₀ := polyEncodeMul (polyConst (encodeNat 2)) polyFirstFrame
  have hscale : IsPolyTime rawScale := by
    unfold rawScale
    simpa only [decode_encodeNat] using polyEncodeAdd scale₀ (polyConst (encodeNat 1))
  have hs := polyEncodeMul (polyConst (encodeNat 2)) hscale
  have h₁₂ := polyEncodeMul (polyConst (encodeNat 12)) hscale
  have hgap : IsPolyTime rawGap := by
    unfold rawGap
    simpa only [decode_encodeNat] using
      polyEncodeMul (polyEncodeAdd hn (polyConst (encodeNat 1))) h₁₂
  have hlast := polyEncodeAdd hgap (polyEncodeMul (polyConst (encodeNat 4)) hscale)
  have hbound := polyEncodeAdd (polyEncodeMul hn (polyEncodeAdd hgap h₁₂)) polyFirstFrame
  refine ⟨?_, hgap, ?_, ?_⟩
  · simpa only [rawScale, decode_encodeNat] using hs
  · unfold rawLast
    simpa only [decode_encodeNat] using hlast
  · unfold rawBound
    simpa only [decode_encodeNat] using hbound

private def rawJob (j : Fin 3) (x : Bits) : Bits :=
  writeBlocks j (template j (encodeNat (2 * (2 * decodeNat (firstFrame x) + 1)))
    (rawGap x) (rawLast x)) (rawWeights x) ++ delimit (bitEncode terminal)

private def encodeShop (x : Bits) : Bits :=
  let jobs := delimit (rawJob 0 x) ++ (delimit (rawJob 1 x) ++ delimit (rawJob 2 x))
  (delimit (encodeNat 3) ++ delimit jobs) ++ rawBound x

private theorem polyEncodeShop : IsPolyTime encodeShop := by
  obtain ⟨hs, hg, hl, hb⟩ := polyRawFields
  have hw : IsPolyTime rawWeights := polyAfterFrame
  have h (j : Fin 3) : IsPolyTime (rawJob j) := by
    unfold rawJob
    exact polyAppend (polyWriteBlocks j (polyTemplate j hs hg hl) hw)
      (polyConst (delimit (bitEncode terminal)))
  have hj := polyPack (h 0) (polyPack (h 1) ((h 2).comp polyDelimit))
  unfold encodeShop
  simpa only [Function.comp_def, List.append_assoc] using
    polyPack (polyConst (encodeNat 3)) (polyPack hj hb)

private theorem encodeSS_fields (d : Data) :
    firstFrame (encodeSS d.weights d.budget) = encodeNat d.budget ∧
    rawWeights (encodeSS d.weights d.budget) = bitEncode d.weights := by
  simp [encodeSS, rawWeights, bitEncode_eq_flatMap]

private theorem emit_encode (d : Data) (j : Fin 3) (a : ℕ) :
    emit j (template j (encodeNat (2 * d.scale)) (encodeNat d.gap)
      (encodeNat (d.gap + 4 * d.scale))) (encodeNat a) =
      bitEncode (List.ofFn (block d.scale d.gap a j)) := by
  have he : false :: encodeNat (2 * d.scale) = encodeNat (4 * d.scale) := by
    have hn : 0 < 2 * d.scale := by simp [Data.scale]
    rw [← Emit3.encodeNat_bit0 (2 * d.scale) hn]
    congr 1
    omega
  have hz (m : ℕ) : taskBits m [] = delimit (bitEncode ((0, [m]) : ℕ × List ℕ)) := rfl
  have hn : bitEncode ([] : List (ℕ × List ℕ)) = [] := rfl
  fin_cases j <;>
    simp [emit, template, he, taskBits_encode, hz, block, List.ofFn_succ, bitEncode_cons, hn,
      List.append_assoc]

private theorem bitEncode_append_tasks (as bs : List (ℕ × List ℕ)) :
    bitEncode (as ++ bs) = bitEncode as ++ bitEncode bs := by
  simp [bitEncode_eq_flatMap, List.flatMap_append]

private theorem rawJob_encode (d : Data) (j : Fin 3) :
    rawJob j (encodeSS d.weights d.budget) =
      bitEncode (chain d.scale d.gap j d.weights) := by
  obtain ⟨hbudget, hweights⟩ := encodeSS_fields d
  have hcount : rawCount (encodeSS d.weights d.budget) = encodeNat d.n := by
    simp [rawCount, hweights, countFrames_encode]
  have hgap : rawGap (encodeSS d.weights d.budget) = encodeNat d.gap := by
    simp [rawGap, hcount, rawScale, hbudget, Data.gap, Data.scale]
  have hlast : rawLast (encodeSS d.weights d.budget) = encodeNat (d.gap + 4 * d.scale) := by
    simp [rawLast, hgap, rawScale, hbudget, Data.scale]
  rw [rawJob, hbudget, hgap, hlast, hweights, writeBlocks_encode, chain,
    bitEncode_append_tasks, bitEncode_cons]
  have hn : bitEncode ([] : List (ℕ × List ℕ)) = [] := rfl
  rw [decode_encodeNat, hn, List.append_nil]
  change d.weights.flatMap (fun a => emit j (template j (encodeNat (2 * d.scale))
    (encodeNat d.gap) (encodeNat (d.gap + 4 * d.scale))) (encodeNat a)) ++ _ = _
  simp only [emit_encode]
  simp only [bitEncode_eq_flatMap, List.flatMap_assoc]

private theorem encodeShop_encodeSS (d : Data) :
    encodeShop (encodeSS d.weights d.budget) = bitEncode (instanceOf d) := by
  obtain ⟨hbudget, hweights⟩ := encodeSS_fields d
  have hcount : rawCount (encodeSS d.weights d.budget) = encodeNat d.n := by
    simp [rawCount, hweights, countFrames_encode]
  have hb : rawBound (encodeSS d.weights d.budget) = encodeNat d.bound := by
    simp [rawBound, rawGap, rawScale, hbudget, hcount, Data.bound, Data.gap, Data.width, Data.scale]
  rw [encodeShop, hb, rawJob_encode, rawJob_encode, rawJob_encode]
  have hp (x : MPMJobShopInstance) : bitEncode x =
      delimit (bitEncode x.1) ++ (delimit (bitEncode x.2.1) ++ bitEncode x.2.2) := rfl
  rw [hp]
  have hn : bitEncode ([] : List (List (ℕ × List ℕ))) = [] := rfl
  simp [instanceOf, bitEncode_cons, hn, List.append_assoc]

open Partition (partitionDec reduceToSubsetSum
  feasible_iff_doubled_sublist partition_npComplete)

private def reduce (x : Bits) : Bits :=
  if (bitDecode (α := List ℕ) x).isSome then encodeShop (reduceToSubsetSum x) else [true]

private theorem reduce_correct (x : Bits) :
    multiprocessorTaskJobShopThreeJobsDec (reduce x) = partitionDec x := by
  cases h : bitDecode (α := List ℕ) x with
  | none =>
    simp only [reduce, h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, partitionDec]
    rfl
  | some as =>
    let d : Data := ⟨as.map (· * 2), as.sum⟩
    have hsum : d.weights.sum = 2 * d.budget := by
      simpa [d, Nat.mul_comm] using List.sum_map_mul_right as id 2
    have hcode : reduce x = bitEncode (instanceOf d) := by
      simpa [reduce, reduceToSubsetSum, h, d] using encodeShop_encodeSS d
    have hfeas := (instance_feasible_iff d hsum).trans (feasible_iff_doubled_sublist as).symm
    simp [hcode, multiprocessorTaskJobShopThreeJobsDec, instance_wf, hfeas, partitionDec, h]

/-- **SAT reduces to MULTIPROCESSOR-TASK JOB SHOP JMPT3|n=3|Cmax.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification, citing Sotskov and
Shakhlevich (1995); Brucker (2004), Chapter 11 (the model). -/
public theorem satDec_polyManyOneRed_multiprocessorTaskJobShopThreeJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiprocessorTaskJobShopThreeJobsDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans
    (partition_npComplete.2 _ MetaMathlibExt.cook_levin_SAT_np_complete.1)
    ⟨reduce, ?_, fun x => (reduce_correct x).symm⟩
  apply polyIte
  · exact polyDecodable_list polyDecodable_nat id ⟨Turing.idComputableInPolyTime bitEncode⟩
  · exact Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyEncodeShop
  · exact polyConst [true]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobs
