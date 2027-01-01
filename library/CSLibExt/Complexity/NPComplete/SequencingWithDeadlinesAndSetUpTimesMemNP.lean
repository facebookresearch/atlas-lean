/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SequencingWithDeadlinesAndSetUpTimesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# SEQUENCING WITH DEADLINES AND SET-UP TIMES belongs to NP

A witness for a feasible schedule lists the tasks in execution order, one entry `(t, c, g)` per
task. Task `t` completes at time `c`, and `g` is the idle time left before the next task starts
after accounting for its set-up time. The check ignores the last entry's `g`; the witness built
by `entriesOf` sets it to zero.

`check i C` requires a well-formed instance and as many entries as tasks. Each entry must name
a task and give a completion time between its length and its deadline, inclusive. Entries naming
the same task must agree on its completion time. For consecutive entries the check adds the
first completion time, the set-up time (that of the later compiler if the compilers differ,
zero otherwise), the first entry's idle time and the next task's length, and compares the result
with the next completion time. It never enumerates the time slots.

* `check_sound`: completion times increase strictly along a passing certificate, so its entries name
  distinct tasks, hence every task once; starting each task its length before its completion time
  gives a one-processor schedule that meets the deadlines, and two tasks that run consecutively in
  it are consecutive entries, which leave the set-up time between them.
* `check_complete`: given a well-formed instance and a feasible schedule, sort the tasks by
  start time and use `entriesOf` to supply the completion and idle times. The resulting list
  passes the check. Its encoding has at most `n (10 n + 5)` bits, where `n` is the length of
  the canonical instance encoding (`length_bitEncode_le`).
* `polyCheck`: the check runs in polynomial time on encoded pairs. Zipping the list with its tail
  gives exactly the consecutive entries needed for the set-up test.
* `sequencingWithDeadlinesAndSetUpTimes_mem_NP`: `mem_NP_of_polyRaw` turns this check on decoded
  values into an NP verifier, rejecting inputs that fail to decode.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndSetUpTimes

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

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

/-! ### Encoded length of the witness from completeness -/

private theorem length_bitEncode_le {i : SequencingWithDeadlinesAndSetUpTimesInstance}
    {C : Certificate} (hlen : C.length = i.2.length)
    (hC : ∀ e ∈ C, e.1 < i.2.length ∧ (∃ τ ∈ i.2, e.2.1 ≤ τ.2.1) ∧
      (e.2.2 = 0 ∨ ∃ τ ∈ i.2, e.2.2 ≤ τ.2.1)) :
    (bitEncode C).length ≤ (bitEncode i).length * (10 * (bitEncode i).length + 5) := by
  let n := (bitEncode i).length
  have hn : i.2.length ≤ n :=
    (PolyRaw.length_le_encode_list i.2).trans (PolyRaw.length_encode_snd_le i)
  -- Each nonzero time in the constructed witness is bounded by a listed deadline.
  have htime (v : ℕ) (hv : v = 0 ∨ ∃ τ ∈ i.2, v ≤ τ.2.1) : (bitEncode v).length ≤ n := by
    rcases hv with rfl | ⟨τ, hτ, hv⟩
    · simp
    · have hτ' := (PolyRaw.length_encode_mem_le hτ).trans (PolyRaw.length_encode_snd_le i)
      exact (PolyRaw.length_encode_nat_mono hv).trans <|
        (PolyRaw.length_encode_fst_le τ.2).trans ((PolyRaw.length_encode_snd_le τ).trans hτ')
  refine (PolyRaw.length_encode_list_le C (5 * n + 2) ?_).trans
    (Nat.mul_le_mul (hlen.le.trans hn) (by omega))
  intro e he
  obtain ⟨ht, hc, hg⟩ := hC e he
  have ht' : e.1.size ≤ n := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (ht.le.trans hn)
  have hc' := htime _ (.inr hc)
  have hg' := htime _ hg
  rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  omega

/-! ### Polynomial time on decoded values -/

private theorem polyCheck :
    PolyRaw (fun z : SequencingWithDeadlinesAndSetUpTimesInstance × Certificate =>
      check z.1 z.2) := by
  have hchain (i : SequencingWithDeadlinesAndSetUpTimesInstance) (C : Certificate) :
      decide (C.IsChain fun e e' => follows i.1 i.2 e e' = true) =
        (C.zip C.tail).all (fun p => follows i.1 i.2 p.1 p.2) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    induction C using List.twoStepInduction <;> simp_all
  have hz : PolyRaw (fun z : SequencingWithDeadlinesAndSetUpTimesInstance × Certificate =>
      z.2.zip z.2.tail) :=
    PolyRaw.comp (PolyRaw.pair PolyRaw.snd (PolyRaw.comp PolyRaw.snd PolyRaw.tail)) PolyRaw.zip
  simp only [check, hchain]
  unfold entryFits follows changeover
  fun_prop

/-! ### Membership in NP -/

/-- **SEQUENCING WITH DEADLINES AND SET-UP TIMES belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem sequencingWithDeadlinesAndSetUpTimes_mem_NP :
    sequencingWithDeadlinesAndSetUpTimesDec ∈ Cslib.Complexity.NP := by
  have hcan : PolyCanonical Certificate :=
    polyCanonical_list (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have hdec : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ SequencingWithDeadlinesAndSetUpTimesFeasible i)
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat) hcan)
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) hdec)
    hcan hdec ?_ polyCheck (fun _ _ => check_sound)
    (Polynomial.X * (Polynomial.C 10 * Polynomial.X + Polynomial.C 5)) ?_
  · intro x
    cases hx : bitDecode (α := SequencingWithDeadlinesAndSetUpTimesInstance) x <;>
      simp [sequencingWithDeadlinesAndSetUpTimesDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨C, hC, hlen, hb⟩ := check_complete hw hf
    exact ⟨C, hC, by simpa using length_bitEncode_le (i := i) hlen hb⟩

end MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndSetUpTimes
