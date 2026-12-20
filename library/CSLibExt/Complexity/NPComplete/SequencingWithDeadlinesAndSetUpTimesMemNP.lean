/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SequencingWithDeadlinesAndSetUpTimesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-!
# SEQUENCING WITH DEADLINES AND SET-UP TIMES belongs to NP

A certificate lists the tasks in the order in which they run, one entry `(t, c, g)` per task: the
task `t` completes at time `c`, and `g` is the idle time between the completion of `t`, followed by
the set-up time that the next task needs, and the start of the next task. The check `check i C`
asks that the instance is well formed, that there are as many entries as tasks, that each entry
names a task and completes it no earlier than its length and no later than its deadline, that two
entries naming the same task give the same completion time, and that each entry after the first
completes exactly the length of its task after the completion time of the entry before it, the
set-up time due between the two tasks (that of the compiler of the later task when the compilers
differ, none otherwise) and the idle time of the entry before it. Times are only compared and
added, never enumerated, so the certificate stays short when the deadlines are large.

* `check_sound`: completion times increase strictly along a passing certificate, so its entries name
  distinct tasks, hence every task once; starting each task its length before its completion time
  gives a one-processor schedule that meets the deadlines, and two tasks that run consecutively in
  it are consecutive entries, which leave the set-up time between them.
* `check_complete`: the entries of the tasks sorted by the start times of a feasible schedule, with
  their completion times and the idle times before the next task (`entriesOf`), pass the check;
  their encoding has at most `10 (|x| + 1)²` bits on an encoding `x` of the instance
  (`length_bitEncode_le`).
* `checkRaw`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`, with the SUBSET-SUM verifier
  `Cslib.Complexity.Karp.SSVerify.ssCheck` and the full mask as the test of a sum of binary
  payloads; it also tests that both bit strings decode. `checkRaw_eq` relates it to `check`, and
  `polyCheckRaw` shows that it is polynomial-time.
* `sequencingWithDeadlinesAndSetUpTimes_mem_NP`: SEQUENCING WITH DEADLINES AND SET-UP TIMES
  belongs to NP.

The layout of the proof (a check on decoded values, its raw reading through `FrameLoop`, and the
verifier assembled from the raw check) follows `ConjunctiveBooleanQueryMemNP`; the test of a sum
with the SUBSET-SUM verifier on normalized payloads follows `KAnonymityMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndSetUpTimes

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

-- A certificate entry `(t, c, g)`: the task `t` completes at time `c`, and `g` is the idle time
-- before the task of the next entry starts, after `t` completes and the set-up time due.
local notation "Entry" => ℕ × ℕ × ℕ

-- A certificate: one entry per task, in the order in which the tasks run.
local notation "Certificate" => List (ℕ × ℕ × ℕ)

-- The triple `(l(t), d(t), k(t))` of the task `t` of the list `ts`, `(0, 0, 0)` past its end.
local notation "taskAt" ts:max t:max => List.getD ts t ((0, 0, 0) : ℕ × ℕ × ℕ)

/-- The set-up time due when the task `b` directly follows the task `a`: none when their compilers
agree, and otherwise the set-up time in `S` of the compiler of `b`, `0` past the end of `S`. -/
private def changeover (S : List ℕ) (ts : List (ℕ × ℕ × ℕ)) (a b : ℕ) : ℕ :=
  if (taskAt ts a).2.2 = (taskAt ts b).2.2 then 0 else S.getD (taskAt ts b).2.2 0

/-- An entry names a task and completes it no earlier than its length and no later than its
deadline. -/
private def entryFits (ts : List (ℕ × ℕ × ℕ)) (e : Entry) : Bool :=
  decide (e.1 < ts.length) && !decide (e.2.1 < (taskAt ts e.1).1) &&
    !decide ((taskAt ts e.1).2.1 < e.2.1)

/-- The entry `e'` directly follows the entry `e`: both name tasks, the compiler of the task of
`e'` has a set-up time in `S`, and that task completes its length after the completion time of
`e`, the set-up time due and the idle time of `e`. -/
private def follows (S : List ℕ) (ts : List (ℕ × ℕ × ℕ)) (e e' : Entry) : Bool :=
  decide (e.1 < ts.length) && decide (e'.1 < ts.length) &&
    decide ((taskAt ts e'.1).2.2 < S.length) &&
    decide (e.2.1 + changeover S ts e.1 e'.1 + (taskAt ts e'.1).1 + e.2.2 = e'.2.1)

/-- The check of a certificate against a decoded instance. -/
private def check (i : SequencingWithDeadlinesAndSetUpTimesInstance) (C : Certificate) : Bool :=
  i.2.all (fun τ => decide (0 < τ.1) && decide (0 < τ.2.1) && decide (τ.2.2 < i.1.length)) &&
    decide (C.length = i.2.length) && C.all (entryFits i.2) &&
    C.all (fun e => C.all fun e' => !decide (e.1 = e'.1) || decide (e.2.1 = e'.2.1)) &&
    decide (C.IsChain fun e e' => follows i.1 i.2 e e' = true)

private theorem task_fields (S : List ℕ) (ts : List (ℕ × ℕ × ℕ)) (t : Task (S, ts)) :
    taskLength (S, ts) t = (taskAt ts t).1 ∧ deadline (S, ts) t = (taskAt ts t).2.1 ∧
      compiler (S, ts) t = (taskAt ts t).2.2 := by
  simp [taskLength, deadline, compiler]

/-- **Soundness.** A passing certificate gives a well-formed instance with a feasible schedule. -/
private theorem check_sound {i : SequencingWithDeadlinesAndSetUpTimesInstance} {C : Certificate}
    (h : check i C = true) : WellFormed i ∧ SequencingWithDeadlinesAndSetUpTimesFeasible i := by
  classical
  obtain ⟨S, ts⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hwf, hlen⟩, hent⟩, hcons⟩, hchain⟩ := h
  have hW : WellFormed (S, ts) := fun x hx => by
    have := hwf x hx
    exact ⟨this.1.1, this.1.2, this.2⟩
  refine ⟨hW, ?_⟩
  have hpos : ∀ t < ts.length, 0 < (taskAt ts t).1 := fun t ht => by
    rw [List.getD_eq_getElem _ _ ht]
    exact (hW _ (List.getElem_mem ht)).1
  have hE : ∀ e ∈ C, e.1 < ts.length ∧ (taskAt ts e.1).1 ≤ e.2.1 ∧
      e.2.1 ≤ (taskAt ts e.1).2.1 := fun e he => by
    have := hent e he
    simp only [entryFits, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hstep : ∀ j (hj : j + 1 < C.length), (taskAt ts C[j + 1].1).2.2 < S.length ∧
      C[j].2.1 + changeover S ts C[j].1 C[j + 1].1 + (taskAt ts C[j + 1].1).1 + C[j].2.2 =
        C[j + 1].2.1 := by
    intro j hj
    have := List.isChain_iff_getElem.mp hchain j hj
    simp only [follows, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.2, this.2⟩
  -- An entry completes no later than any later entry starts.
  have hmono : ∀ b (hb : b < C.length) a (_ : a < b),
      C[a].2.1 + (taskAt ts C[b].1).1 ≤ C[b].2.1 := by
    intro b
    induction b with
    | zero => intro _ a ha; omega
    | succ b ih =>
      intro hb a ha
      have h₂ := (hstep b hb).2
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | rfl
      · have h₁ := ih (by omega) a ha
        omega
      · omega
  have hlt : ∀ a b (ha : a < C.length) (hb : b < C.length) (_ : a < b), C[a].2.1 < C[b].2.1 := by
    intro a b ha hb hab
    have h₁ := hmono b hb a hab
    have h₂ := hpos _ (hE _ (List.getElem_mem hb)).1
    omega
  -- The entries name distinct tasks.
  have hinj : ∀ a b (ha : a < C.length) (hb : b < C.length), C[a].1 = C[b].1 → a = b := by
    intro a b ha hb hab
    have hc := hcons _ (List.getElem_mem ha) _ (List.getElem_mem hb)
    simp only [hab, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hc (hlt a b ha hb h).ne
    · exact h
    · exact absurd hc (hlt b a hb ha h).ne'
  -- Hence every task has exactly one entry.
  let f : Fin C.length → Fin ts.length := fun j => ⟨C[j].1, (hE _ (List.getElem_mem j.2)).1⟩
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun a b hab => Fin.ext (hinj a b a.2 b.2 (congrArg Fin.val hab)), by simp [hlen]⟩
  let pos := (Equiv.ofBijective f hbij).symm
  have hpt : ∀ t, C[(pos t : ℕ)].1 = t := fun t =>
    congrArg Fin.val ((Equiv.ofBijective f hbij).apply_symm_apply t)
  have hpf : ∀ j, pos (f j) = j := fun j => (Equiv.ofBijective f hbij).symm_apply_apply j
  let σ : Task (S, ts) → ℕ := fun t => C[(pos t : ℕ)].2.1 - (taskAt ts t).1
  have hcomp : ∀ t, σ t + (taskAt ts t).1 = C[(pos t : ℕ)].2.1 := fun t => by
    have := (hE _ (List.getElem_mem (pos t).2)).2.1
    rw [hpt] at this
    simp only [σ]
    omega
  have hord : ∀ t t', pos t < pos t' → σ t + (taskAt ts t).1 ≤ σ t' := fun t t' htt => by
    have := hmono _ (pos t').2 _ htt
    rw [hpt t'] at this
    have h₁ := hcomp t
    have h₂ := hcomp t'
    omega
  have hl : ∀ t : Task (S, ts), 0 < (taskAt ts t).1 := fun t => hpos t t.2
  have hne : ∀ t t', pos t = pos t' → t = t' := fun t t' h => pos.injective h
  refine ⟨σ, ⟨fun t t' hσ => ?_, fun t t' hσ => ?_⟩, fun t => ?_, fun t t' hσ hno hk => ?_⟩
  · rcases lt_trichotomy (pos t) (pos t') with h | h | h
    · have := hord t t' h
      have := hl t
      omega
    · exact hne t t' h
    · have := hord t' t h
      have := hl t'
      omega
  · rw [(task_fields S ts t').1]
    rcases lt_trichotomy (pos t') (pos t) with h | h | h
    · exact hord t' t h
    · exact absurd hσ (by rw [hne t' t h]; exact lt_irrefl _)
    · have := hord t t' h
      omega
  · rw [(task_fields S ts t).1, (task_fields S ts t).2.1]
    have := (hE _ (List.getElem_mem (pos t).2)).2.2
    rw [hpt] at this
    rw [hcomp]
    exact this
  · rw [(task_fields S ts t).2.2, (task_fields S ts t').2.2] at hk
    rw [(task_fields S ts t).1, (task_fields S ts t').2.2, setUpTime]
    dsimp only
    have hpp : pos t < pos t' := by
      rcases lt_trichotomy (pos t) (pos t') with h | h | h
      · exact h
      · exact absurd hσ (by rw [hne t t' h]; exact lt_irrefl _)
      · have := hord t' t h
        omega
    have hpp' : (pos t : ℕ) < pos t' := hpp
    have hj : (pos t : ℕ) + 1 < C.length := by have := (pos t').2; omega
    have hsucc : (pos t' : ℕ) = pos t + 1 := by
      by_contra hnot
      let t'' := f ⟨pos t + 1, hj⟩
      have hp'' : pos t'' = ⟨pos t + 1, hj⟩ := hpf _
      have h₁ := hord t t'' (by rw [hp'']; exact Fin.lt_def.mpr (Nat.lt_succ_self _))
      have h₂ := hord t'' t' (by
        rw [hp'']
        exact Fin.lt_def.mpr (show (pos t : ℕ) + 1 < pos t' by omega))
      exact hno t'' ⟨by have := hl t; omega, by have := hl t''; omega⟩
    obtain ⟨-, hs⟩ := hstep _ hj
    have he' : C[(pos t : ℕ) + 1] = C[(pos t' : ℕ)] := by simp only [hsucc]
    rw [he', hpt t', hpt t, changeover] at hs
    simp only [hk, ↓reduceIte] at hs
    have h₁ := hcomp t
    have h₂ := hcomp t'
    omega

/-! ### Completeness -/

/-- The entries of the tasks `M` in the order listed, for start times `σ`: each task completes
its length after its start, and its idle time is what is left before the next task starts after
the set-up time due (`0` for the last task). -/
private def entriesOf (S : List ℕ) (ts : List (ℕ × ℕ × ℕ)) (σ : ℕ → ℕ) : List ℕ → Certificate
  | [] => []
  | a :: l => (a, σ a + (taskAt ts a).1,
      l.head?.elim 0 fun b => σ b - (σ a + (taskAt ts a).1 + changeover S ts a b)) ::
      entriesOf S ts σ l

private theorem map_fst_entriesOf (S : List ℕ) (ts : List (ℕ × ℕ × ℕ)) (σ : ℕ → ℕ) :
    ∀ M : List ℕ, (entriesOf S ts σ M).map Prod.fst = M
  | [] => rfl
  | a :: l => by simp [entriesOf, map_fst_entriesOf S ts σ l]

private theorem mem_entriesOf {S : List ℕ} {ts : List (ℕ × ℕ × ℕ)} {σ : ℕ → ℕ} :
    ∀ {M : List ℕ} {e : Entry}, e ∈ entriesOf S ts σ M →
      e.1 ∈ M ∧ e.2.1 = σ e.1 + (taskAt ts e.1).1 ∧ (e.2.2 = 0 ∨ ∃ b ∈ M, e.2.2 ≤ σ b)
  | [], e, h => by simp [entriesOf] at h
  | a :: l, e, h => by
    simp only [entriesOf, List.mem_cons] at h
    rcases h with rfl | h
    · refine ⟨List.mem_cons_self, rfl, ?_⟩
      cases l with
      | nil => exact Or.inl rfl
      | cons b l => exact Or.inr ⟨b, by simp, by simp⟩
    · obtain ⟨h₁, h₂, h₃⟩ := mem_entriesOf h
      refine ⟨List.mem_cons_of_mem _ h₁, h₂, h₃.imp_right fun ⟨b, hb, hb'⟩ => ?_⟩
      exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

private theorem isChain_entriesOf {S : List ℕ} {ts : List (ℕ × ℕ × ℕ)} {σ : ℕ → ℕ} :
    ∀ {M : List ℕ}, (∀ a ∈ M, a < ts.length ∧ (taskAt ts a).2.2 < S.length) →
      M.IsChain (fun a b => σ a + (taskAt ts a).1 + changeover S ts a b ≤ σ b) →
      (entriesOf S ts σ M).IsChain fun e e' => follows S ts e e' = true
  | [], _, _ => by simp [entriesOf]
  | [a], _, _ => by simp [entriesOf]
  | a :: b :: l, hM, hc => by
    have hab := (List.isChain_cons_cons.mp hc).1
    have ih := isChain_entriesOf (M := b :: l) (fun x hx => hM x (List.mem_cons_of_mem _ hx))
      (List.isChain_cons_cons.mp hc).2
    simp only [entriesOf] at ih ⊢
    refine List.IsChain.cons_cons ?_ ih
    have ha := hM a (by simp)
    have hb := hM b (by simp)
    simp only [follows, List.head?_cons, Option.elim_some, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨ha.1, hb.1⟩, hb.2⟩, decide_eq_true (by omega)⟩

/-- **Completeness.** A well-formed instance with a feasible schedule has a passing certificate,
whose entries name tasks and whose times are bounded by deadlines. -/
private theorem check_complete {i : SequencingWithDeadlinesAndSetUpTimesInstance}
    (hw : WellFormed i) (hf : SequencingWithDeadlinesAndSetUpTimesFeasible i) :
    ∃ C : Certificate, check i C = true ∧ C.length = i.2.length ∧ ∀ e ∈ C, e.1 < i.2.length ∧
      (∃ τ ∈ i.2, e.2.1 ≤ τ.2.1) ∧ (e.2.2 = 0 ∨ ∃ τ ∈ i.2, e.2.2 ≤ τ.2.1) := by
  classical
  obtain ⟨S, ts⟩ := i
  obtain ⟨σ, ⟨hσi, hσ⟩, hdl, hsu⟩ := hf
  let σ' : ℕ → ℕ := fun t => if h : t < ts.length then σ ⟨t, h⟩ else 0
  have hσ' : ∀ t : Fin ts.length, σ' t = σ t := fun t => by simp [σ', t.2]
  have hdl' : ∀ t (ht : t < ts.length), σ' t + (taskAt ts t).1 ≤ (taskAt ts t).2.1 :=
    fun t ht => by
      have := hdl ⟨t, ht⟩
      rw [(task_fields S ts _).1, (task_fields S ts _).2.1] at this
      rw [hσ' ⟨t, ht⟩]
      exact this
  let L : List (Fin ts.length) :=
    (List.finRange ts.length).mergeSort fun a b => decide (σ a ≤ σ b)
  have hLperm : L.Perm (List.finRange ts.length) := List.mergeSort_perm _ _
  have hLnd : L.Nodup := hLperm.nodup_iff.mpr (List.nodup_finRange _)
  have hLmem : ∀ t, t ∈ L := fun t => hLperm.mem_iff.mpr (List.mem_finRange t)
  have hLsort : L.Pairwise fun a b => σ a < σ b := by
    have hs := List.pairwise_mergeSort (le := fun a b : Fin ts.length => decide (σ a ≤ σ b))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      (List.finRange ts.length)
    refine (hs.and hLnd).imp fun {a b} ⟨hab, hne⟩ => ?_
    simp only [decide_eq_true_eq] at hab
    exact lt_of_le_of_ne hab fun h => hne (hσi h)
  have hLlt : ∀ a b (hb : b < L.length) (_ : a < b), σ L[a] < σ L[b] := fun a b hb hab =>
    List.pairwise_iff_getElem.mp hLsort a b (by omega) hb hab
  -- Two tasks in consecutive places of `L` run consecutively.
  have hgap : ∀ j (hj : j + 1 < L.length),
      σ L[j] + (taskAt ts L[j]).1 + changeover S ts L[j] L[j + 1] ≤ σ L[j + 1] := by
    intro j hj
    have h₀ := hLlt j (j + 1) hj (Nat.lt_succ_self j)
    have hlen := (task_fields S ts L[j]).1
    unfold changeover
    split_ifs with hk
    · have := hσ L[j + 1] L[j] h₀
      rw [hlen] at this
      simpa using this
    · have hno : ∀ t'', ¬(σ L[j] < σ t'' ∧ σ t'' < σ L[j + 1]) := by
        rintro t'' ⟨h₁, h₂⟩
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem (hLmem t'')
        rcases lt_trichotomy m j with h | rfl | h
        · exact absurd (hLlt m j (by omega) h) (by omega)
        · exact lt_irrefl _ h₁
        · rcases Nat.lt_or_ge m (j + 2) with h' | h'
          · have : m = j + 1 := by omega
            subst this
            exact lt_irrefl _ h₂
          · exact absurd (hLlt (j + 1) m hm (by omega)) (by omega)
      have hk' : compiler (S, ts) L[j] ≠ compiler (S, ts) L[j + 1] := by
        rwa [(task_fields S ts _).2.2, (task_fields S ts _).2.2]
      have := hsu L[j] L[j + 1] h₀ hno hk'
      rw [hlen, (task_fields S ts L[j + 1]).2.2, setUpTime] at this
      exact this
  let M := L.map Fin.val
  have hMlt : ∀ a ∈ M, a < ts.length := fun a ha => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp ha
    exact t.2
  have hmem : ∀ b, b < ts.length → taskAt ts b ∈ ts := fun b hb => by
    rw [List.getD_eq_getElem _ _ hb]
    exact List.getElem_mem hb
  have hlenC : (entriesOf S ts σ' M).length = ts.length := by
    rw [← List.length_map Prod.fst, map_fst_entriesOf]
    simp [M, L]
  refine ⟨entriesOf S ts σ' M, ?_, hlenC, fun e he => ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨fun τ hτ => ?_, hlenC⟩, fun e he => ?_⟩, fun e he e' he' => ?_⟩, ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ := hw τ hτ
      simp [h₁, h₂, h₃]
    · obtain ⟨h₁, h₂, -⟩ := mem_entriesOf he
      have ht := hMlt _ h₁
      have hd := hdl' _ ht
      simp only [entryFits, ht, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, not_lt]
      exact ⟨by omega, by omega⟩
    · obtain ⟨-, h₂, -⟩ := mem_entriesOf he
      obtain ⟨-, h₂', -⟩ := mem_entriesOf he'
      by_cases h : e.1 = e'.1
      · simp [h₂, h₂', h]
      · simp [h]
    · refine isChain_entriesOf (fun a ha => ⟨hMlt a ha, ?_⟩) ?_
      · have ht := hMlt a ha
        have := (hw _ (List.getElem_mem ht)).2.2
        rwa [List.getD_eq_getElem _ _ ht]
      · refine List.isChain_iff_getElem.mpr fun j hj => ?_
        have hj' : j + 1 < L.length := by simpa [M] using hj
        have := hgap j hj'
        simp only [M, List.getElem_map, hσ']
        exact this
  · obtain ⟨h₁, h₂, h₃⟩ := mem_entriesOf he
    have ht := hMlt _ h₁
    refine ⟨ht, ⟨_, hmem _ ht, ?_⟩, h₃.imp_right fun ⟨b, hbM, hb'⟩ => ⟨_, hmem _ (hMlt _ hbM),
      ?_⟩⟩
    · have := hdl' _ ht
      omega
    · have := hdl' _ (hMlt _ hbM)
      omega

/-! ### The certificate is short -/

/-- **The certificate is short.** A certificate with one entry per task, whose entries name tasks
and whose times are `0` or at most a deadline, has at most `10 (|x| + 1)²` bits on an encoding
`x` of the instance. -/
private theorem length_bitEncode_le {x : List Bool}
    {i : SequencingWithDeadlinesAndSetUpTimesInstance} (hx : bitDecode x = some i)
    {C : Certificate} (hlen : C.length = i.2.length)
    (hC : ∀ e ∈ C, e.1 < i.2.length ∧ (∃ τ ∈ i.2, e.2.1 ≤ τ.2.1) ∧
      (e.2.2 = 0 ∨ ∃ τ ∈ i.2, e.2.2 ≤ τ.2.1)) :
    (bitEncode C).length ≤ 10 * (x.length + 1) ^ 2 := by
  obtain ⟨S, ts⟩ := i
  have hn : ts.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hx
  -- Every deadline has at most `|x|` bits.
  have hd : ∀ τ ∈ ts, τ.2.1.size ≤ x.length := by
    have hT := (decode_pair_fields hx).2
    have hsum := sum_le_of_decode (fun τ : ℕ × ℕ × ℕ => τ.2.1.size) (fun b a hb => by
      obtain ⟨l, d, k⟩ := a
      obtain ⟨p, r, rfl, -, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hb
      obtain ⟨q, r', rfl, hq, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
      have hdq : decodeNat q = d := Option.some.inj hq
      have h₁ := Cslib.Complexity.FramedCNF.length_normalizeNat_le q
      rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hdq,
        BinaryNatEncoding.length_encodeNat] at h₁
      simp only [List.length_append, length_delimit]
      omega) hT
    have hT' := length_afterFrame_le x
    intro τ hτ
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun τ : ℕ × ℕ × ℕ => τ.2.1.size) hτ)
    omega
  have hsz : ∀ v, (v = 0 ∨ ∃ τ ∈ ts, v ≤ τ.2.1) → v.size ≤ x.length := by
    rintro v (rfl | ⟨τ, hτ, hv⟩)
    · simp
    · exact (Nat.size_le_size hv).trans (hd τ hτ)
  have hentry : ∀ e ∈ C, (bitEncode e).length ≤ 5 * x.length + 2 := by
    intro e he
    obtain ⟨h₁, ⟨τ, hτ, h₂⟩, h₃⟩ := hC e he
    have h₁' : e.1 < ts.length := h₁
    have ht : e.1.size ≤ x.length :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
    have hc := hsz e.2.1 (Or.inr ⟨τ, hτ, h₂⟩)
    have hg := hsz e.2.2 h₃
    change (delimit (bitEncode e.1) ++ bitEncode e.2).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.length_flatMap]
  have hle := List.sum_le_length_nsmul (C.map fun e => (delimit (bitEncode e)).length)
    (2 * (5 * x.length + 2) + 1) (fun v hv => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
      have := hentry e he
      rw [length_delimit]
      omega)
  simp only [List.length_map, smul_eq_mul] at hle
  rw [hlen] at hle
  have : ts.length * (2 * (5 * x.length + 2) + 1) ≤ x.length * (10 * x.length + 5) :=
    Nat.mul_le_mul hn (by omega)
  nlinarith

/-! ### The check on raw bit strings -/

/-- A raw entry `e`, read against the raw tasks `T`. -/
private def entryFitsRaw (T e : List Bool) : Bool :=
  let c := decodeNat (firstFrame (afterFrame e))
  let τ := frameAt (firstFrame e) T
  frameLt (firstFrame e) T && !decide (c < decodeNat (firstFrame τ)) &&
    !decide (decodeNat (firstFrame (afterFrame τ)) < c)

/-- The raw entry `e'` directly follows the raw entry `e`, read on `delimit T ++ S` for the raw
tasks `T` and set-up times `S`. The sum is tested by the SUBSET-SUM verifier with the full mask on
the instance whose target is the completion time of `e'` and whose numbers are the completion time
of `e`, the set-up time due, the length of the task of `e'` and the idle time of `e`. -/
private def followsRaw (c e e' : List Bool) : Bool :=
  let T := firstFrame c
  let S := afterFrame c
  let τ' := frameAt (firstFrame e') T
  let k' := afterFrame (afterFrame τ')
  let su := if decide (decodeNat (afterFrame (afterFrame (frameAt (firstFrame e) T))) =
    decodeNat k') then [] else frameAt k' S
  frameLt (firstFrame e) T && frameLt (firstFrame e') T && frameLt k' S &&
    Cslib.Complexity.Karp.SSVerify.ssCheck
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame (afterFrame e'))) ++
        (delimit (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame (afterFrame e))) ++
          (delimit (Cslib.Complexity.FramedCNF.normalizeNat su) ++
            (delimit (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame τ')) ++
              delimit (Cslib.Complexity.FramedCNF.normalizeNat (afterFrame (afterFrame e)))))))
      [true, true, true, true]

/-- The check on a raw instance `x` and a raw certificate `w`: both decode, and the check passes,
read on the raw input. -/
private def checkRaw (x w : List Bool) : Bool :=
  (bitDecode (α := SequencingWithDeadlinesAndSetUpTimesInstance) x).isSome &&
    (bitDecode (α := Certificate) w).isSome &&
    allF (fun S τ => frameLt (afterFrame (afterFrame τ)) S && !(firstFrame τ).isEmpty &&
      !(firstFrame (afterFrame τ)).isEmpty) (firstFrame x) (afterFrame x) &&
    all2 (fun _ _ _ => true) [] w (afterFrame x) &&
    allF entryFitsRaw (afterFrame x) w &&
    allF (fun W e => allF (fun e e' =>
      !decide (decodeNat (firstFrame e) = decodeNat (firstFrame e')) ||
        decide (decodeNat (firstFrame (afterFrame e)) = decodeNat (firstFrame (afterFrame e'))))
      e W) w w &&
    (w.isEmpty || all2 (fun c e e' => e'.isEmpty || followsRaw c e e')
      (delimit (afterFrame x) ++ firstFrame x) w (afterFrame w ++ delimit []))

/-! ### The raw check reads the decoded instance -/

/-- The fields of the task that a payload `p` names, read in the raw tasks `T`. -/
private theorem raw_task_fields {T p : List Bool} {ts : List (ℕ × ℕ × ℕ)}
    (hT : bitDecode T = some ts) (hp : decodeNat p < ts.length) :
    decodeNat (firstFrame (frameAt p T)) = (taskAt ts (decodeNat p)).1 ∧
      decodeNat (firstFrame (afterFrame (frameAt p T))) = (taskAt ts (decodeNat p)).2.1 ∧
      decodeNat (afterFrame (afterFrame (frameAt p T))) = (taskAt ts (decodeNat p)).2.2 := by
  have h := frameAt_decode hT hp
  rw [List.getD_eq_getElem _ _ hp]
  generalize ts[decodeNat p] = τ at h ⊢
  obtain ⟨l, d, k⟩ := τ
  obtain ⟨hl, hdk⟩ := decode_pair_fields h
  obtain ⟨hd, hk⟩ := decode_pair_fields hdk
  exact ⟨Option.some.inj hl, Option.some.inj hd, Option.some.inj hk⟩

/-- A raw task `τ`, read against the raw set-up times `S`: a positive length, a positive deadline,
and a compiler below the number of set-up times. -/
private theorem taskOkRaw_eq {S τ : List Bool} {Sl : List ℕ} {a : ℕ × ℕ × ℕ}
    (hS : bitDecode S = some Sl) (hτ : bitDecode τ = some a) :
    (frameLt (afterFrame (afterFrame τ)) S && !(firstFrame τ).isEmpty &&
      !(firstFrame (afterFrame τ)).isEmpty) =
      (decide (0 < a.1) && decide (0 < a.2.1) && decide (a.2.2 < Sl.length)) := by
  obtain ⟨l, d, k⟩ := a
  obtain ⟨hl, hdk⟩ := decode_pair_fields hτ
  obtain ⟨hd, hk⟩ := decode_pair_fields hdk
  have el : decodeNat (firstFrame τ) = l := Option.some.inj hl
  have ed : decodeNat (firstFrame (afterFrame τ)) = d := Option.some.inj hd
  have ek : decodeNat (afterFrame (afterFrame τ)) = k := Option.some.inj hk
  have pos (p : List Bool) : (!p.isEmpty) = decide (0 < decodeNat p) := by
    cases p with
    | nil => rfl
    | cons b p => simp [Nat.pos_iff_ne_zero, decodeNat_eq_zero_iff]
  simp only [frameLt_decode hS, pos, el, ed, ek]
  cases decide (0 < l) <;> cases decide (0 < d) <;> cases decide (k < Sl.length) <;> rfl

private theorem entryFitsRaw_eq {T e : List Bool} {ts : List (ℕ × ℕ × ℕ)} {a : Entry}
    (hT : bitDecode T = some ts) (he : bitDecode e = some a) :
    entryFitsRaw T e = entryFits ts a := by
  obtain ⟨t, c, g⟩ := a
  obtain ⟨ht, hcg⟩ := decode_pair_fields he
  obtain ⟨hc, -⟩ := decode_pair_fields hcg
  have et : decodeNat (firstFrame e) = t := Option.some.inj ht
  have ec : decodeNat (firstFrame (afterFrame e)) = c := Option.some.inj hc
  simp only [entryFitsRaw, entryFits, frameLt_decode hT, et, ec]
  by_cases hlt : t < ts.length
  · obtain ⟨h₁, h₂, -⟩ := raw_task_fields hT (p := firstFrame e) (by rw [et]; exact hlt)
    rw [h₁, h₂, et]
  · simp [hlt]

/-- The SUBSET-SUM verifier with the full mask, on the normalized payloads `q` (the target) and
`p₁`, …, `p₄` (the numbers), tests `p₁ + p₂ + p₃ + p₄ = q` on the values of the payloads. -/
private theorem ssCheck_four (q p₁ p₂ p₃ p₄ : List Bool) :
    Cslib.Complexity.Karp.SSVerify.ssCheck
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat q) ++
        (delimit (Cslib.Complexity.FramedCNF.normalizeNat p₁) ++
          (delimit (Cslib.Complexity.FramedCNF.normalizeNat p₂) ++
            (delimit (Cslib.Complexity.FramedCNF.normalizeNat p₃) ++
              delimit (Cslib.Complexity.FramedCNF.normalizeNat p₄))))) [true, true, true, true] =
      decide (decodeNat p₁ + decodeNat p₂ + decodeNat p₃ + decodeNat p₄ = decodeNat q) := by
  have h := Cslib.Complexity.Karp.SSVerify.ssCheck_encode
    [decodeNat p₁, decodeNat p₂, decodeNat p₃, decodeNat p₄] (decodeNat q) [true, true, true, true]
  simp only [Cslib.Complexity.Karp.encodeSS, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode] at h
  rw [Bool.eq_iff_iff, h, decide_eq_true_iff]
  simp only [Cslib.Complexity.Karp.SSVerify.pick, List.headD_cons, List.tail_cons, ↓reduceIte,
    List.sum_cons, List.sum_nil]
  omega

private theorem followsRaw_eq {T Sr e e' : List Bool} {Sl : List ℕ} {ts : List (ℕ × ℕ × ℕ)}
    {a b : Entry} (hS : bitDecode Sr = some Sl) (hT : bitDecode T = some ts)
    (he : bitDecode e = some a) (he' : bitDecode e' = some b) :
    followsRaw (delimit T ++ Sr) e e' = follows Sl ts a b := by
  obtain ⟨t, c, g⟩ := a
  obtain ⟨t', c', g'⟩ := b
  obtain ⟨ht, hcg⟩ := decode_pair_fields he
  obtain ⟨hc, hg⟩ := decode_pair_fields hcg
  obtain ⟨ht', hcg'⟩ := decode_pair_fields he'
  obtain ⟨hc', -⟩ := decode_pair_fields hcg'
  have et : decodeNat (firstFrame e) = t := Option.some.inj ht
  have ec : decodeNat (firstFrame (afterFrame e)) = c := Option.some.inj hc
  have eg : decodeNat (afterFrame (afterFrame e)) = g := Option.some.inj hg
  have et' : decodeNat (firstFrame e') = t' := Option.some.inj ht'
  have ec' : decodeNat (firstFrame (afterFrame e')) = c' := Option.some.inj hc'
  simp only [followsRaw, follows, firstFrame_delimit, afterFrame_delimit, ssCheck_four]
  by_cases hlt : t < ts.length
  · by_cases hlt' : t' < ts.length
    · obtain ⟨-, -, hk⟩ := raw_task_fields hT (p := firstFrame e) (by rw [et]; exact hlt)
      obtain ⟨hl', -, hk'⟩ := raw_task_fields hT (p := firstFrame e') (by rw [et']; exact hlt')
      rw [et] at hk
      rw [et'] at hl' hk'
      by_cases hks : (taskAt ts t').2.2 < Sl.length
      · have hsu : decodeNat (if decide (decodeNat (afterFrame (afterFrame
              (frameAt (firstFrame e) T))) = decodeNat (afterFrame (afterFrame
              (frameAt (firstFrame e') T)))) then [] else
              frameAt (afterFrame (afterFrame (frameAt (firstFrame e') T))) Sr) =
            changeover Sl ts t t' := by
          rw [hk, hk', changeover]
          by_cases h : (taskAt ts t).2.2 = (taskAt ts t').2.2
          · simp only [h, decide_true, ↓reduceIte]
            rfl
          · have hf := frameAt_decode hS
              (j := afterFrame (afterFrame (frameAt (firstFrame e') T))) (by rw [hk']; exact hks)
            simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [List.getD_eq_getElem _ _ hks]
            simpa [hk'] using Option.some.inj hf
        rw [hsu]
        simp only [frameLt_decode hT, frameLt_decode hS, et, et', ec, ec', eg, hl', hk', hlt, hlt',
          hks, decide_true, Bool.true_and]
      · simp only [frameLt_decode hT, frameLt_decode hS, et, et', hk', hks, decide_false,
          Bool.and_false, Bool.false_and]
    · simp [frameLt_decode hT, et', hlt']
  · simp [frameLt_decode hT, et, hlt]

/-- The chain of raw entries: on a certificate `w` that decodes, the test that each entry is
followed directly by the next reads as the chain condition of the decoded entries. -/
private theorem chainRaw_eq {c w : List Bool} {C : Certificate} {R : Entry → Entry → Bool}
    (hw : bitDecode w = some C)
    (hR : ∀ e e' a b, bitDecode e = some a → bitDecode e' = some b → followsRaw c e e' = R a b) :
    (w.isEmpty || all2 (fun c e e' => e'.isEmpty || followsRaw c e e') c w
      (afterFrame w ++ delimit [])) = decide (C.IsChain fun a b => R a b = true) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some C at hw
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp hw
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps]
  clear hw hps hm
  cases hf with
  | nil => simp
  | @cons p a ps C hpa hf =>
    have hne : ((p :: ps).map delimit).flatten.isEmpty = false := by
      simp [Cslib.Complexity.Karp.SSVerify.delimit_ne_nil]
    have htail : afterFrame ((p :: ps).map delimit).flatten ++ delimit [] =
        ((ps ++ [[]]).map delimit).flatten := by
      simp
    rw [hne, Bool.false_or, htail, all2_frames]
    simp only [List.length_cons, List.length_append, List.length_nil, Nat.zero_add, decide_true,
      Bool.true_and]
    clear hne htail
    induction hf generalizing p a with
    | nil => simp
    | @cons p' a' ps C' hpa' hf ih =>
      have hne' : p'.isEmpty = false := by
        obtain ⟨q, r, rfl, -, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hpa'
        simp [Cslib.Complexity.Karp.SSVerify.delimit_ne_nil]
      simp only [List.cons_append, List.zip_cons_cons, List.all_cons, hne', Bool.false_or,
        hR _ _ _ _ hpa hpa', ih hpa', List.isChain_cons_cons, Bool.decide_and]
      cases R a a' <;> simp

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : SequencingWithDeadlinesAndSetUpTimesInstance}
    {C : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    checkRaw x w = check i C := by
  obtain ⟨S, ts⟩ := i
  obtain ⟨hS, hT⟩ := decode_pair_fields hx
  simp only [checkRaw, check, hx, hw, Option.isSome_some, Bool.true_and]
  rw [allF_decode hT (fun τ a hτ => taskOkRaw_eq hS hτ),
    all2_decode hw hT (fun _ _ _ _ _ _ => rfl),
    allF_decode hw (fun e a he => entryFitsRaw_eq hT he),
    allF_decode hw (fun e a he => by
      rw [allF_decode hw (fun e' b he' => by
        obtain ⟨ht, hcg⟩ := decode_pair_fields he
        obtain ⟨hc, -⟩ := decode_pair_fields hcg
        obtain ⟨ht', hcg'⟩ := decode_pair_fields he'
        obtain ⟨hc', -⟩ := decode_pair_fields hcg'
        have e₁ : decodeNat (firstFrame e) = a.1 := Option.some.inj ht
        have e₂ : decodeNat (firstFrame (afterFrame e)) = a.2.1 := Option.some.inj hc
        have e₃ : decodeNat (firstFrame e') = b.1 := Option.some.inj ht'
        have e₄ : decodeNat (firstFrame (afterFrame e')) = b.2.1 := Option.some.inj hc'
        rw [e₁, e₂, e₃, e₄])]),
    chainRaw_eq hw (fun e e' a b he he' => followsRaw_eq hS hT he he')]
  have hz : ((C.zip ts).all fun _ => true) = true := List.all_eq_true.mpr fun _ _ => rfl
  rw [hz, Bool.and_true]

/-! ### The raw check is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hN := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hE := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  have hinst : PolyDecodable SequencingWithDeadlinesAndSetUpTimesInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hTask : IsPolyTime fun s =>
      frameLt (afterFrame (afterFrame (afterFrame s))) (firstFrame s) &&
        !(firstFrame (afterFrame s)).isEmpty && !(firstFrame (afterFrame (afterFrame s))).isEmpty :=
    combine Bool.and (combine Bool.and (polyFrameLt ((hA.comp hA).comp hA) hF)
      (polyNotB ((hA.comp hF).comp polyIsEmpty)))
      (polyNotB (((hA.comp hA).comp hF).comp polyIsEmpty))
  have hτ := polyFrameAt (hA.comp hF) hF
  have hEnt : IsPolyTime fun s => entryFitsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyFrameLt (hA.comp hF) hF)
      (polyNotB (polyNatLt ((hA.comp hA).comp hF) (hτ.comp hF))))
      (polyNotB (polyNatLt ((hτ.comp hA).comp hF) ((hA.comp hA).comp hF)))
  have hCons : IsPolyTime fun s =>
      (!decide (decodeNat (firstFrame (firstFrame s)) = decodeNat (firstFrame (afterFrame s))) ||
        decide (decodeNat (firstFrame (afterFrame (firstFrame s))) =
          decodeNat (firstFrame (afterFrame (afterFrame s))))) :=
    combine Bool.or (polyNotB (polyNatEq (hF.comp hF) (hA.comp hF)))
      (polyNatEq ((hF.comp hA).comp hF) ((hA.comp hA).comp hF))
  have hRow := polyAllF (P := fun e e' =>
      !decide (decodeNat (firstFrame e) = decodeNat (firstFrame e')) ||
        decide (decodeNat (firstFrame (afterFrame e)) = decodeNat (firstFrame (afterFrame e'))))
    hCons hA hF
  -- The step between consecutive entries, on `delimit c ++ delimit e ++ e'`.
  have hT := hF.comp hF
  have hSr := hF.comp hA
  have hte := (hA.comp hF).comp hF
  have hte' := (hA.comp hA).comp hF
  have hτe := polyFrameAt hte hT
  have hτe' := polyFrameAt hte' hT
  have hk := (hτe.comp hA).comp hA
  have hk' := (hτe'.comp hA).comp hA
  have hsu := polyIte (polyNatEq hk hk') hE (polyFrameAt hk' hSr)
  have hss := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (polyPack ((((hA.comp hA).comp hA).comp hF).comp hN)
      (polyPack ((((hA.comp hF).comp hA).comp hF).comp hN)
        (polyPack (hsu.comp hN)
          (polyPack ((hτe'.comp hF).comp hN)
            (((((hA.comp hF).comp hA).comp hA).comp hN).comp
              Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit)))))
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true, true, true])).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck
  have hFol : IsPolyTime fun s =>
      followsRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyFrameLt hte hT)
      (polyFrameLt hte' hT)) (polyFrameLt hk' hSr)) hss
  have hStep := combine Bool.or ((hA.comp hA).comp polyIsEmpty) hFol
  have hchain := combine Bool.or (hW.comp polyIsEmpty)
    (polyAll2 (P := fun c e e' => e'.isEmpty || followsRaw c e e') hStep
      (polyPack (hX.comp hA) (hX.comp hF)) hW
      (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend (hW.comp hA)
        (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst (delimit []))))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW))
      (polyAllF (P := fun S τ => frameLt (afterFrame (afterFrame τ)) S &&
        !(firstFrame τ).isEmpty && !(firstFrame (afterFrame τ)).isEmpty) hTask
        (hX.comp hF) (hX.comp hA)))
      (polyAll2 (P := fun _ _ _ => true)
        (Cslib.Complexity.isPolyTime_const (α := List Bool) true)
        (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hW (hX.comp hA)))
      (polyAllF hEnt (hX.comp hA) hW))
      (polyAllF hRow hW hW)) hchain

/-! ### Membership in NP -/

/-- **SEQUENCING WITH DEADLINES AND SET-UP TIMES belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem sequencingWithDeadlinesAndSetUpTimes_mem_NP :
    sequencingWithDeadlinesAndSetUpTimesDec ∈ Cslib.Complexity.NP := by
  classical
  have hv : IsPolyTime fun q : List Bool × List Bool => checkRaw q.1 q.2 := by
    have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
      Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
    refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
      (polyCheckRaw (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)) fun q => ?_
    obtain ⟨x, w⟩ := q
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode]
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 2, fun q => checkRaw q.1 q.2, hv, fun x => ?_⟩
  cases hx : bitDecode (α := SequencingWithDeadlinesAndSetUpTimesInstance) x with
  | none => simp [sequencingWithDeadlinesAndSetUpTimesDec, hx, checkRaw]
  | some i =>
    simp only [sequencingWithDeadlinesAndSetUpTimesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, hC, hlen, hb⟩ := check_complete hw hf
      refine ⟨bitEncode C, ?_, ?_⟩
      · simpa using length_bitEncode_le hx hlen hb
      · rw [checkRaw_eq hx (bitDecode_bitEncode C)]
        exact hC
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [checkRaw, hw] at hv
      | some C =>
        rw [checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndSetUpTimes
