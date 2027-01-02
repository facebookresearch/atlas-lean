/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.JobShopFixedJobsWeightedTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# SAT reduces to job shop with `k` jobs and total weighted tardiness

For every fixed `k ≥ 3` this module reduces SAT to `J|prec;r_i;n=k|Σw_iT_i` in polynomial time, by
way of PARTITION (`Partition.partition_npComplete`).

A list of numbers with sum `S` goes to a shop with three jobs, `k - 3` further jobs of one
operation of length `1` and due date `k`, no precedence pairs, weights `1` and bound `0`. Put
`U = S + 1`. The doubled numbers, with a `0` in front of them, are the items. Each item `v` has a
round of `10 * U + 1` time units and two machines `M` and `M'` of its own, and in this round

* the first job has operations of lengths `3 * U`, `1` and `7 * U`, the outer ones on `M`;
* the second job has operations of lengths `7 * U`, `1` and `3 * U`, the outer ones on `M'`;
* the third job has operations of lengths `v + 1` on `M'`, `v + 1` on `M` and `4 * U`.

The release dates of the three jobs are `9 * U`, `0` and `7 * U`, and each due date leaves `S` time
units to spare after all rounds.

The reduction is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedTardiness

open JobShopScheduling (Task taskLength taskProcessor)

/-! ### Shops whose jobs keep to windows -/

/-- Jobs `(r, d, [(p₁, μ₁), …])` with a release date `r`, a due date `d` and operations of length
`pₗ` on machine `μₗ`. -/
private abbrev Jobs := List (ℕ × ℕ × List (ℕ × ℕ))

variable {m k S U : ℕ} {J : Jobs} {w : List ℕ}

/-- The instance with `m` machines, the jobs `J` with weight `1`, no precedence pairs and bound
`0`. -/
private def shop (m : ℕ) (J : Jobs) : JobShopFixedJobsWeightedTardinessInstance :=
  ((m, J.map fun q => q.2.2, 0), J.map fun q => (q.1, q.2.1, 1), [])

/-- Job `j`, without operations if `J` has at most `j` jobs. -/
private def job (J : Jobs) (j : ℕ) : ℕ × ℕ × List (ℕ × ℕ) := J.getD j (0, 0, [])

/-- Length and machine of operation `l` of job `j`. -/
private def op (J : Jobs) (j l : ℕ) : ℕ × ℕ := (job J j).2.2.getD l (0, 0)

/-- `s j l` is the start of operation `l` of job `j`, or a time from which job `j` is completed if
`l` is its number of operations. Every job keeps to its window, and operations of different jobs on
the same machine do not overlap. -/
private def Plan (J : Jobs) (s : ℕ → ℕ → ℕ) : Prop :=
  (∀ j < J.length, (job J j).1 ≤ s j 0 ∧ s j (job J j).2.2.length ≤ (job J j).2.1 ∧
    ∀ l < (job J j).2.2.length, s j l + (op J j l).1 ≤ s j (l + 1)) ∧
  ∀ j j', j < j' → j' < J.length → ∀ l < (job J j).2.2.length, ∀ l' < (job J j').2.2.length,
    (op J j l).2 = (op J j' l').2 →
      s j l + (op J j l).1 ≤ s j' l' ∨ s j' l' + (op J j' l').1 ≤ s j l

private theorem Plan.after {s : ℕ → ℕ → ℕ} (h : Plan J s) {j l l' : ℕ} (hj : j < J.length)
    (hl : l < l') (hl' : l' ≤ (job J j).2.2.length) : s j l + (op J j l).1 ≤ s j l' := by
  induction l', hl using Nat.le_induction with
  | base => exact (h.1 j hj).2.2 l (by omega)
  | succ l' hl ih =>
    have := (h.1 j hj).2.2 l' (by omega)
    have := ih (by omega)
    omega

private theorem job_eq {j : ℕ} (hj : j < J.length) : job J j = J[j] := List.getD_eq_getElem _ _ hj

private theorem ops_eq (j : Job (shop m J)) : (shop m J).1.2.1.get j = (job J j).2.2 := by
  have hj : j.val < J.length := by simpa [shop] using j.isLt
  rw [job_eq hj, List.get_eq_getElem]
  exact List.getElem_map _

private theorem task_eq (t : Task (shop m J).1) :
    ((shop m J).1.2.1.get t.1).get t.2 = op J t.1 t.2 := by
  rw [List.get_eq_getElem, ← List.getD_eq_getElem _ (0, 0) t.2.isLt]
  exact congrArg (fun l => l.getD t.2.val (0, 0)) (ops_eq t.1)

private theorem triple_eq (j : Job (shop m J)) :
    (shop m J).2.1.getD j (0, 0, 0) = ((job J j).1, (job J j).2.1, 1) := by
  have hj : j.val < J.length := by simpa [shop] using j.isLt
  rw [job_eq hj, List.getD_eq_getElem _ _ (by simpa [shop] using hj)]
  exact List.getElem_map _

/-- If every job has an operation and all operations take time, then the shop is feasible exactly
when its jobs have a plan. -/
private theorem feasible_iff (hJ : ∀ q ∈ J, q.2.2 ≠ [] ∧ ∀ t ∈ q.2.2, 0 < t.1) :
    JobShopFixedJobsWeightedTardinessFeasible (shop m J) ↔ ∃ s, Plan J s := by
  have pos {j l : ℕ} (hj : j < J.length) (hl : l < (job J j).2.2.length) : 0 < (op J j l).1 := by
    rw [job_eq hj] at hl
    rw [op, job_eq hj, List.getD_eq_getElem _ _ hl]
    exact (hJ _ (List.getElem_mem hj)).2 _ (List.getElem_mem hl)
  have ne {j : ℕ} (hj : j < J.length) : 0 < (job J j).2.2.length := by
    rw [job_eq hj]
    exact List.length_pos_of_ne_nil (hJ _ (List.getElem_mem hj)).1
  have lt (j : Job (shop m J)) : j.val < J.length := by simpa [shop] using j.isLt
  have len (j : Job (shop m J)) : ((shop m J).1.2.1.get j).length = (job J j).2.2.length :=
    congrArg List.length (ops_eq j)
  have lt' (t : Task (shop m J).1) : t.2.val < (job J t.1).2.2.length :=
    t.2.isLt.trans_eq (len t.1)
  have hp (t : Task (shop m J).1) : taskProcessor (shop m J).1 t = (op J t.1 t.2).2 :=
    congrArg Prod.snd (task_eq t)
  have hl (t : Task (shop m J).1) : taskLength (shop m J).1 t = (op J t.1 t.2).1 :=
    congrArg Prod.fst (task_eq t)
  have hr (j : Job (shop m J)) : releaseDate (shop m J) j = (job J j).1 :=
    congrArg (fun q => q.1) (triple_eq j)
  have hd (j : Job (shop m J)) : dueDate (shop m J) j = (job J j).2.1 :=
    congrArg (fun q => q.2.1) (triple_eq j)
  have hw (j : Job (shop m J)) : weight (shop m J) j = 1 :=
    congrArg (fun q => q.2.2) (triple_eq j)
  constructor
  · rintro ⟨σ, C, ⟨inj, mach, chain, rel, last, -⟩, cost⟩
    let idx (j : ℕ) (hj : j < J.length) : Job (shop m J) := ⟨j, by simpa [shop] using hj⟩
    let task (j l : ℕ) (hj : j < J.length) (h : l < (job J j).2.2.length) : Task (shop m J).1 :=
      ⟨idx j hj, ⟨l, h.trans_eq (len (idx j hj)).symm⟩⟩
    let s (j l : ℕ) : ℕ := if hj : j < J.length then
      if h : l < (job J j).2.2.length then σ (task j l hj h) else C (idx j hj) else 0
    have s_lt {j l : ℕ} (hj : j < J.length) (h : l < (job J j).2.2.length) :
        s j l = σ (task j l hj h) := by simp only [s, hj, h, dite_true]
    have s_end {j : ℕ} (hj : j < J.length) : s j (job J j).2.2.length = C (idx j hj) := by
      simp only [s, hj, lt_irrefl, dite_true, dite_false]
    refine ⟨s, fun j hj => ⟨?_, ?_, fun l h => ?_⟩, fun j j' hjj hj' l h l' h' he => ?_⟩
    · rw [s_lt hj (ne hj), ← hr (idx j hj)]
      exact rel _ _ rfl
    · have := Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp cost) (idx j hj) (Finset.mem_univ _)
      rw [hw, hd, one_mul, Nat.sub_eq_zero_iff_le] at this
      rwa [s_end hj]
    · rw [s_lt hj h, ← hl (task j l hj h)]
      by_cases h' : l + 1 < (job J j).2.2.length
      · rw [s_lt hj h']
        exact chain _ _ _ rfl
      · have h' : l + 1 = (job J j).2.2.length := by omega
        rw [h', s_end hj]
        exact (last (idx j hj) (task j l hj h).2 (h'.trans (len (idx j hj)).symm)).ge
    · have hj : j < J.length := hjj.trans hj'
      rw [s_lt hj h, s_lt hj' h', ← hl (task j l hj h), ← hl (task j' l' hj' h')]
      replace he : taskProcessor (shop m J).1 (task j l hj h) =
          taskProcessor (shop m J).1 (task j' l' hj' h') := by rwa [hp, hp]
      rcases lt_trichotomy (σ (task j l hj h)) (σ (task j' l' hj' h')) with hlt | heq | hgt
      · exact .inl (mach _ _ he.symm hlt)
      · exact absurd (congrArg (fun t => t.1.val) (inj _ _ he heq)) hjj.ne
      · exact .inr (mach _ _ he hgt)
  · rintro ⟨s, hs⟩
    have apart {t t' : Task (shop m J).1} (hm : taskProcessor (shop m J).1 t =
        taskProcessor (shop m J).1 t') (hne : t ≠ t') :
        s t.1 t.2 + (op J t.1 t.2).1 ≤ s t'.1 t'.2 ∨
          s t'.1 t'.2 + (op J t'.1 t'.2).1 ≤ s t.1 t.2 := by
      rw [hp, hp] at hm
      have hl := lt' t
      have hl' := lt' t'
      obtain ⟨j, l⟩ := t
      obtain ⟨j', l'⟩ := t'
      rcases lt_trichotomy j j' with h | rfl | h
      · exact hs.2 _ _ h (lt j') _ hl _ hl' hm
      · rcases lt_trichotomy l l' with h | rfl | h
        · exact .inl (hs.after (lt j) h hl'.le)
        · exact absurd rfl hne
        · exact .inr (hs.after (lt j) h hl.le)
      · exact (hs.2 _ _ h (lt j) _ hl' _ hl hm.symm).symm
    refine ⟨fun t => s t.1 t.2, fun j => s j ((job J j).2.2.length - 1) +
      (op J j ((job J j).2.2.length - 1)).1, ⟨fun t t' hm he => ?_, fun t t' hm hlt => ?_,
      fun j l l' h => ?_, fun j l h => ?_, fun j l h => ?_, fun a b h => ?_⟩, ?_⟩
    · by_contra hne
      have := apart hm hne
      have := pos (lt t.1) (lt' t)
      have := pos (lt t'.1) (lt' t')
      dsimp only at he
      omega
    · rw [hl]
      dsimp only at hlt ⊢
      have := apart hm (by rintro rfl; exact lt_irrefl _ hlt)
      omega
    · rw [hl]
      exact hs.after (lt j) (show l.val < l'.val by omega) (lt' ⟨j, l'⟩).le
    · rw [hr]
      dsimp only
      rw [h]
      exact (hs.1 j (lt j)).1
    · rw [hl]
      dsimp only
      rw [← h.trans (len j)]
      rfl
    · exact absurd h List.not_mem_nil
    · refine (Finset.sum_eq_zero fun j _ => ?_).le
      rw [hw, hd, one_mul, Nat.sub_eq_zero_iff_le]
      exact (hs.after (lt j) (Nat.sub_lt (ne (lt j)) one_pos) le_rfl).trans (hs.1 j (lt j)).2.1

/-! ### Sums of sublists along two sequences -/

/-- Let two sequences grow by at least `L` in every round, and one of them by the item of the round
on top. Then some of the items fit into the first sequence and the others into the second. -/
private theorem exists_split {L : ℕ} (w : List ℕ) (a b : ℕ → ℕ)
    (h : ∀ i < w.length, a i + L ≤ a (i + 1) ∧ b i + L ≤ b (i + 1) ∧
      (a i + L + w.getD i 0 ≤ a (i + 1) ∨ b i + L + w.getD i 0 ≤ b (i + 1))) :
    ∃ t : List ℕ, t.Sublist w ∧ a 0 + w.length * L + t.sum ≤ a w.length ∧
      b 0 + w.length * L + w.sum ≤ b w.length + t.sum := by
  induction w generalizing a b with
  | nil => exact ⟨[], .slnil, by simp, by simp⟩
  | cons v w ih =>
    obtain ⟨t, ht, ha, hb⟩ := ih (fun i => a (i + 1)) (fun i => b (i + 1)) fun i hi => by
      simpa using h (i + 1) (by simpa using hi)
    have h₀ := h 0 (by simp)
    simp only [List.getD_cons_zero, zero_add] at h₀ ha hb
    rcases h₀.2.2 with hv | hv
    · refine ⟨v :: t, ht.cons_cons v, ?_, ?_⟩ <;>
        simp only [List.length_cons, List.sum_cons, Nat.succ_mul] <;> omega
    · refine ⟨t, ht.cons v, ?_, ?_⟩ <;>
        simp only [List.length_cons, List.sum_cons, Nat.succ_mul] <;> omega

/-- The sums `x i` of the items of a sublist `t` of `w` and `y i` of the other items among the first
`i` items of `w`, shifted by `p` and `q`. -/
private theorem exists_steps {t w : List ℕ} (h : t.Sublist w) (p q : ℕ) :
    ∃ x y : ℕ → ℕ, x 0 = p ∧ y 0 = q ∧ ∀ i, x i ≤ p + t.sum ∧ y i + t.sum ≤ q + w.sum ∧
      (y (i + 1) = y i + w.getD i 0 ∧ x (i + 1) = x i ∨
        y (i + 1) = y i ∧ x (i + 1) = x i + w.getD i 0) := by
  induction h generalizing p q with
  | slnil => exact ⟨fun _ => p, fun _ => q, rfl, rfl, by simp⟩
  | @cons t w v _ ih =>
    obtain ⟨x, y, hx, hy, hs⟩ := ih p (q + v)
    refine ⟨fun | 0 => p | i + 1 => x i, fun | 0 => q | i + 1 => y i, rfl, rfl, fun i => ?_⟩
    have := hs 0
    have := hs (i - 1)
    rcases i with _ | i <;> simp only [List.getD_cons_zero, List.getD_cons_succ, List.sum_cons,
      Nat.add_sub_cancel] at * <;> omega
  | @cons_cons t w v _ ih =>
    obtain ⟨x, y, hx, hy, hs⟩ := ih (p + v) q
    refine ⟨fun | 0 => p | i + 1 => x i, fun | 0 => q | i + 1 => y i, rfl, rfl, fun i => ?_⟩
    have := hs 0
    have := hs (i - 1)
    rcases i with _ | i <;> simp only [List.getD_cons_zero, List.getD_cons_succ, List.sum_cons,
      Nat.add_sub_cancel] at * <;> omega

/-! ### Three jobs in rounds -/

/-- Start times for three jobs in rounds of `10 * U + 1` time units, one round per item `v`. In
round `i` the first job starts operations of lengths `3 * U` and `7 * U` at `a i` and `a' i`, and
the second job starts operations of lengths `7 * U` and `3 * U` at `b i` and `b' i`, each with at
least one time unit in between. The third job starts operations of length `v + 1` at `c i` and
`e i`, the first of which overlaps none of the second job and the second none of the first job, and
is then busy for `4 * U` time units. Each job has `S` time units to spare. -/
private structure Timetable (S U : ℕ) (w : List ℕ) (a a' b b' c e : ℕ → ℕ) : Prop where
  first : 9 * U ≤ a 0 ∧ 7 * U ≤ c 0
  last : a w.length ≤ 9 * U + w.length * (10 * U + 1) + S ∧
    b w.length ≤ 0 + w.length * (10 * U + 1) + S ∧
    c w.length ≤ 7 * U + w.length * (10 * U + 1) + S
  round : ∀ i < w.length, a i + 3 * U < a' i ∧ a' i + 7 * U ≤ a (i + 1) ∧
    b i + 7 * U < b' i ∧ b' i + 3 * U ≤ b (i + 1) ∧
    c i + w.getD i 0 < e i ∧ e i + w.getD i 0 + 1 + 4 * U ≤ c (i + 1) ∧
    (b i + 7 * U ≤ c i ∨ c i + w.getD i 0 < b i) ∧
    (b' i + 3 * U ≤ c i ∨ c i + w.getD i 0 < b' i) ∧
    (a i + 3 * U ≤ e i ∨ e i + w.getD i 0 < a i) ∧
    (a' i + 7 * U ≤ e i ∨ e i + w.getD i 0 < a' i)

/-- If the items have total `2 * S`, a timetable gives items of sum `S`: those of the rounds in
which the first job waits. -/
private theorem Timetable.split (hU : S < U) (hw : w.sum = 2 * S) {a a' b b' c e : ℕ → ℕ}
    (h : Timetable S U w a a' b b' c e) : ∃ t : List ℕ, t.Sublist w ∧ t.sum = S := by
  obtain ⟨⟨ha, hc⟩, ⟨hA, hB, hC⟩, h⟩ := h
  have mul (i : ℕ) : (i + 1) * (10 * U + 1) = i * (10 * U + 1) + (10 * U + 1) := Nat.succ_mul _ _
  have low : ∀ i ≤ w.length, 9 * U + i * (10 * U + 1) ≤ a i ∧ i * (10 * U + 1) ≤ b i := by
    intro i hi
    induction i with
    | zero => omega
    | succ i ih =>
      have := ih (by omega)
      have := h i hi
      have := mul i
      omega
  have high : ∀ i ≤ w.length, a i ≤ 9 * U + i * (10 * U + 1) + S ∧ b i ≤ i * (10 * U + 1) + S ∧
      c i ≤ 12 * U + i * (10 * U + 1) + S := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => omega
    | of_succ i hi ih =>
      have := low i hi.le
      have := h i hi
      have := mul i
      omega
  have lowC : ∀ i < w.length, 7 * U + i * (10 * U + 1) ≤ c i := by
    intro i hi
    induction i with
    | zero => omega
    | succ i ih =>
      have := ih (by omega)
      have := h i (by omega)
      have := h (i + 1) hi
      have := low (i + 1) hi.le
      have := high (i + 1) hi.le
      have := mul i
      omega
  obtain ⟨t, ht, h₀, h₁⟩ := exists_split (L := 10 * U + 1) w a b fun i hi => by
    have := h i hi
    have := low i hi.le
    have := lowC i hi
    have := high i hi.le
    have := high (i + 1) hi
    have := mul i
    omega
  exact ⟨t, ht, by omega⟩

/-- Items of sum `S`, half of the total, give a timetable: the first job waits in their rounds, and
the second job waits in the other rounds. -/
private theorem exists_timetable (hU : S < U) (hw : w.sum = 2 * S) {t : List ℕ}
    (ht : t.Sublist w) (hS : t.sum = S) : ∃ a a' b b' c e, Timetable S U w a a' b b' c e := by
  obtain ⟨x, y, hx, hy, h⟩ := exists_steps ht 0 0
  have (i : ℕ) : ∃ c e, y (i + 1) = y i + w.getD i 0 ∧ x (i + 1) = x i ∧
        c = i * (10 * U + 1) + 7 * U + y i ∧ e = c + w.getD i 0 + 1 ∨
      y (i + 1) = y i ∧ x (i + 1) = x i + w.getD i 0 ∧ 0 < w.getD i 0 ∧
        c = i * (10 * U + 1) + 10 * U + 1 + y i ∧ e = i * (10 * U + 1) + 12 * U + x i := by
    have := (h i).2.2
    by_cases hi : 0 < w.getD i 0 ∧ y (i + 1) = y i
    · exact ⟨_, _, .inr ⟨hi.2, by omega, hi.1, rfl, rfl⟩⟩
    · exact ⟨_, _, .inl ⟨by omega, by omega, rfl, rfl⟩⟩
  choose c e hc using this
  refine ⟨fun i => i * (10 * U + 1) + 9 * U + x i,
    fun i => i * (10 * U + 1) + 12 * U + 1 + x (i + 1), fun i => i * (10 * U + 1) + y i,
    fun i => i * (10 * U + 1) + 7 * U + 1 + y (i + 1), c, e,
    ⟨by omega, by have := hc 0; omega⟩, ?_, fun i _ => ?_⟩
  · have := h w.length
    have := hc w.length
    have : w.getD w.length 0 = 0 := by simp
    omega
  · have := h i
    have := h (i + 1)
    have := hc i
    have := hc (i + 1)
    have : (i + 1) * (10 * U + 1) = i * (10 * U + 1) + (10 * U + 1) := Nat.succ_mul _ _
    omega

/-! ### The jobs of the reduction -/

/-- The operations of job `j` in round `p.2`, whose item is `p.1`. Machines `1`, `2` and `3` serve
one job each, and machines `2 * p.2 + 5` and `2 * p.2 + 6` belong to the round. -/
private def row (U : ℕ) : ℕ → ℕ × ℕ → List (ℕ × ℕ)
  | 0, p => [(3 * U, 2 * p.2 + 5), (1, 1), (7 * U, 2 * p.2 + 5)]
  | 1, p => [(7 * U, 2 * p.2 + 6), (1, 2), (3 * U, 2 * p.2 + 6)]
  | _, p => [(p.1 + 1, 2 * p.2 + 6), (p.1 + 1, 2 * p.2 + 5), (4 * U, 3)]

/-- Job `j < 3` with release date `r`: all rounds in order, and `S` time units to spare. -/
private def line (S U : ℕ) (w : List ℕ) (r j : ℕ) : ℕ × ℕ × List (ℕ × ℕ) :=
  (r, r + w.length * (10 * U + 1) + S, w.zipIdx.flatMap (row U j))

/-- The three jobs for the items `w`, and `k - 3` jobs of one operation on machine `4`. -/
private def jobs (k S U : ℕ) (w : List ℕ) : Jobs :=
  line S U w (9 * U) 0 :: line S U w 0 1 :: line S U w (7 * U) 2 ::
    List.replicate (k - 3) (0, k, [(1, 4)])

private theorem length_row (U j : ℕ) (p : ℕ × ℕ) : (row U j p).length = 3 := by
  match j with
  | 0 | 1 | _ + 2 => rfl

private theorem length_rows (U j : ℕ) (w : List ℕ) :
    (w.zipIdx.flatMap (row U j)).length = 3 * w.length := by
  simp [List.length_flatMap, length_row, mul_comm]

private theorem getD_rows (U j : ℕ) (w : List ℕ) (m : ℕ) {i r : ℕ} (hi : i < w.length)
    (hr : r < 3) : ((w.zipIdx m).flatMap (row U j)).getD (3 * i + r) (0, 0) =
      (row U j (w.getD i 0, m + i)).getD r (0, 0) := by
  induction w generalizing m i with
  | nil => simp at hi
  | cons a w ih =>
    rw [List.zipIdx_cons, List.flatMap_cons]
    cases i with
    | zero => rw [List.getD_append _ _ _ _ (by rw [length_row]; omega)]; simp
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by rw [length_row]; omega), length_row,
        show 3 * (i + 1) + r - 3 = 3 * i + r by omega, ih (m + 1) (by simpa using hi),
        List.getD_cons_succ, show m + 1 + i = m + (i + 1) by omega]

/-- The first two jobs share no machine, and each shares one machine per round with the third. -/
private theorem same_machine {j j' r r' : ℕ} {p p' : ℕ × ℕ} (hj : j < j') (hj' : j' < 3)
    (hr : r < 3) (hr' : r' < 3) (h : ((row U j p).getD r (0, 0)).2 =
      ((row U j' p').getD r' (0, 0)).2) :
    p.2 = p'.2 ∧ j' = 2 ∧ (j = 0 ∧ r' = 1 ∨ j = 1 ∧ r' = 0) ∧ (r = 0 ∨ r = 2) := by
  interval_cases j' <;> interval_cases j <;> interval_cases r <;> interval_cases r' <;>
    simp [row] at h ⊢ <;> omega

private theorem machine_ne_four {j r : ℕ} {p : ℕ × ℕ} (hj : j < 3) (hr : r < 3) :
    ((row U j p).getD r (0, 0)).2 ≠ 4 := by
  interval_cases j <;> interval_cases r <;> simp [row]

private theorem length_jobs (hk : 3 ≤ k) : (jobs k S U w).length = k := by
  simp only [jobs, List.length_cons, List.length_replicate]
  omega

private theorem job_line {j : ℕ} (hj : j < 3) :
    (job (jobs k S U w) j).2.2 = w.zipIdx.flatMap (row U j) := by
  interval_cases j <;> rfl

private theorem length_line {j : ℕ} (hj : j < 3) :
    (job (jobs k S U w) j).2.2.length = 3 * w.length := by rw [job_line hj, length_rows]

private theorem op_line {j i r : ℕ} (hj : j < 3) (hi : i < w.length) (hr : r < 3) :
    op (jobs k S U w) j (3 * i + r) = (row U j (w.getD i 0, i)).getD r (0, 0) := by
  rw [op, job_line hj, getD_rows _ _ _ _ hi hr, zero_add]

private theorem job_pad {j : ℕ} (hj : j + 3 < k) :
    job (jobs k S U w) (j + 3) = (0, k, [(1, 4)]) :=
  List.getD_replicate _ (by omega)

private theorem op_pad {j l : ℕ} (hj : j + 3 < k)
    (hl : l < (job (jobs k S U w) (j + 3)).2.2.length) :
    l = 0 ∧ op (jobs k S U w) (j + 3) l = (1, 4) := by
  rw [job_pad hj] at hl
  obtain rfl : l = 0 := by simpa using hl
  exact ⟨rfl, by rw [op, job_pad hj]; rfl⟩

/-- The start times of the first three jobs in a plan form a timetable. -/
private theorem exists_timetable_of_plan (hk : 3 ≤ k) {s : ℕ → ℕ → ℕ}
    (h : Plan (jobs k S U w) s) : ∃ a a' b b' c e, Timetable S U w a a' b b' c e := by
  obtain ⟨win, sep⟩ := h
  rw [length_jobs hk] at win sep
  have stop {j : ℕ} (hj : j < 3) := length_line (k := k) (S := S) (U := U) (w := w) hj ▸
    (win j (by omega)).2.1
  refine ⟨fun i => s 0 (3 * i), fun i => s 0 (3 * i + 2), fun i => s 1 (3 * i),
    fun i => s 1 (3 * i + 2), fun i => s 2 (3 * i), fun i => s 2 (3 * i + 1),
    ⟨(win 0 (by omega)).1, (win 2 (by omega)).1⟩,
    ⟨stop (by omega), stop (by omega), stop (by omega)⟩, fun i hi => ?_⟩
  have next (j r : Fin 3) : s j (3 * i + r) + ((row U j (w.getD i 0, i)).getD r (0, 0)).1 ≤
      s j (3 * i + r + 1) := by
    rw [← op_line (k := k) (S := S) j.isLt hi r.isLt]
    exact (win j (by omega)).2.2 _ (by rw [length_line j.isLt]; omega)
  have apart (j : Fin 2) (r r' : Fin 3) (he : ((row U j (w.getD i 0, i)).getD r (0, 0)).2 =
      ((row U 2 (w.getD i 0, i)).getD r' (0, 0)).2) :
      s j (3 * i + r) + ((row U j (w.getD i 0, i)).getD r (0, 0)).1 ≤ s 2 (3 * i + r') ∨
        s 2 (3 * i + r') + ((row U 2 (w.getD i 0, i)).getD r' (0, 0)).1 ≤ s j (3 * i + r) := by
    have hj : j.val < 3 := by omega
    rw [← op_line (k := k) (S := S) hj hi r.isLt,
      ← op_line (k := k) (S := S) (by omega) hi r'.isLt] at he ⊢
    exact sep _ _ j.isLt (by omega) _ (by rw [length_line hj]; omega) _
      (by rw [length_line (by omega)]; omega) he
  exact ⟨(next 0 0).trans_lt (next 0 1), next 0 2, (next 1 0).trans_lt (next 1 1), next 1 2,
    next 2 0, (Nat.add_le_add_right (next 2 1) _).trans (next 2 2), apart 1 0 0 rfl,
    apart 1 2 0 rfl, apart 0 0 1 rfl, apart 0 2 1 rfl⟩

/-- A timetable extends to a plan for all `k` jobs, in which the further jobs run one after the
other. -/
private theorem exists_plan_of_timetable (hk : 3 ≤ k) {a a' b b' c e : ℕ → ℕ}
    (h : Timetable S U w a a' b b' c e) : ∃ s, Plan (jobs k S U w) s := by
  obtain ⟨s, hs, pad⟩ : ∃ s : ℕ → ℕ → ℕ, (∀ i,
      (s 0 (3 * i) = a i ∧ s 0 (3 * i + 1) = a i + 3 * U ∧ s 0 (3 * i + 2) = a' i) ∧
      (s 1 (3 * i) = b i ∧ s 1 (3 * i + 1) = b i + 7 * U ∧ s 1 (3 * i + 2) = b' i) ∧
      s 2 (3 * i) = c i ∧ s 2 (3 * i + 1) = e i ∧ s 2 (3 * i + 2) = e i + w.getD i 0 + 1) ∧
      ∀ j l, s (j + 3) l = j + 3 + l :=
    ⟨fun j l => match j, l % 3 with
      | 0, 0 => a (l / 3)
      | 0, 1 => a (l / 3) + 3 * U
      | 0, _ => a' (l / 3)
      | 1, 0 => b (l / 3)
      | 1, 1 => b (l / 3) + 7 * U
      | 1, _ => b' (l / 3)
      | 2, 0 => c (l / 3)
      | 2, 1 => e (l / 3)
      | 2, _ => e (l / 3) + w.getD (l / 3) 0 + 1
      | _, _ => j + l, fun i => by simp [Nat.mul_add_div], fun _ _ => rfl⟩
  have split (l : ℕ) : ∃ i r, r < 3 ∧ l = 3 * i + r := ⟨l / 3, l % 3, by omega, by omega⟩
  refine ⟨s, fun j hj => ?_, fun j j' hjj hj' l hl l' hl' he => ?_⟩
  · by_cases hj3 : j < 3
    · refine length_line (k := k) hj3 ▸ ⟨?_, ?_, fun l hl => ?_⟩
      · obtain ⟨⟨ha, -⟩, -, hc, -⟩ := hs 0
        interval_cases j
        exacts [h.first.1.trans_eq ha.symm, Nat.zero_le _, h.first.2.trans_eq hc.symm]
      · obtain ⟨⟨ha, -⟩, ⟨hb, -⟩, hc, -⟩ := hs w.length
        interval_cases j
        exacts [ha.trans_le h.last.1, hb.trans_le h.last.2.1, hc.trans_le h.last.2.2]
      · obtain ⟨i, r, hr, rfl⟩ := split l
        have hi : i < w.length := by omega
        rw [op_line hj3 hi hr]
        have := h.round i hi
        have := hs i
        have := hs (i + 1)
        rw [show 3 * (i + 1) = 3 * i + 3 from rfl] at this
        interval_cases j <;> interval_cases r <;>
          simp only [row, List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc, Nat.reduceAdd,
            Nat.add_zero] <;> omega
    · obtain ⟨j, rfl⟩ : ∃ q, j = q + 3 := ⟨j - 3, by omega⟩
      rw [length_jobs hk] at hj
      simp only [op, job_pad hj, pad, List.length_cons, List.length_nil]
      refine ⟨Nat.zero_le _, by omega, fun l hl => ?_⟩
      obtain rfl : l = 0 := by omega
      exact le_rfl
  · rw [length_jobs hk] at hj'
    obtain ⟨i, r, hr, rfl⟩ := split l
    by_cases hj3' : j' < 3
    · have hj3 := hjj.trans hj3'
      obtain ⟨i', r', hr', rfl⟩ := split l'
      rw [length_line hj3] at hl
      rw [length_line hj3'] at hl'
      have hi : i < w.length := by omega
      rw [op_line hj3 hi hr, op_line hj3' (by omega) hr'] at he ⊢
      obtain ⟨-, -, -, -, -, -, h₁, h₂, h₃, h₄⟩ := h.round i hi
      obtain ⟨⟨ha, -, ha'⟩, ⟨hb, -, hb'⟩, hc, he', -⟩ := hs i
      rw [← hb, ← hc] at h₁
      rw [← hb', ← hc] at h₂
      rw [← ha, ← he'] at h₃
      rw [← ha', ← he'] at h₄
      obtain ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl | rfl⟩ := same_machine hjj hj3' hr hr' he
      exacts [h₃, h₄, h₁, h₂]
    · obtain ⟨j', rfl⟩ : ∃ q, j' = q + 3 := ⟨j' - 3, by omega⟩
      rw [(op_pad hj' hl').2] at he ⊢
      by_cases hj3 : j < 3
      · rw [length_line hj3] at hl
        rw [op_line hj3 (by omega) hr] at he
        exact absurd he (machine_ne_four hj3 hr)
      · obtain ⟨j, rfl⟩ : ∃ q, j = q + 3 := ⟨j - 3, by omega⟩
        obtain ⟨h, h'⟩ := op_pad (by omega) hl
        rw [h', pad, pad]
        exact .inl (by omega)

private theorem chain_rows (U j : ℕ) (w : List ℕ) (m : ℕ) :
    ((w.zipIdx m).flatMap (row U j)).IsChain fun t t' => t.2 ≠ t'.2 := by
  induction w generalizing m with
  | nil => exact .nil
  | cons a w ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, List.isChain_append]
    refine ⟨?_, ih _, ?_⟩
    · match j with
      | 0 | 1 | _ + 2 => simp [row]
    · match j, w with
      | _, [] => simp
      | 0, _ :: _ | 1, _ :: _ | _ + 2, _ :: _ => simp [row]

/-- The jobs have operations, each of these takes time on one of `2 * w.length + 4` machines, and
consecutive ones use different machines. -/
private theorem jobs_spec (hU : 0 < U) (hw : w ≠ []) : ∀ q ∈ jobs k S U w, q.2.2 ≠ [] ∧
    (∀ t ∈ q.2.2, 0 < t.1 ∧ 1 ≤ t.2 ∧ t.2 ≤ 2 * w.length + 4) ∧
      q.2.2.IsChain fun t t' => t.2 ≠ t'.2 := by
  have rows (j : ℕ) : ∀ t ∈ w.zipIdx.flatMap (row U j),
      0 < t.1 ∧ 1 ≤ t.2 ∧ t.2 ≤ 2 * w.length + 4 := by
    intro t ht
    obtain ⟨p, hp, ht⟩ := List.mem_flatMap.mp ht
    have := List.snd_lt_of_mem_zipIdx hp
    match j with
    | 0 | 1 | _ + 2 =>
      simp only [row, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> dsimp only <;> omega
  have ne (j : ℕ) : w.zipIdx.flatMap (row U j) ≠ [] := by
    have := List.length_pos_of_ne_nil hw
    exact List.ne_nil_of_length_pos (by rw [length_rows]; omega)
  simp only [jobs, List.mem_cons, List.mem_replicate]
  rintro q (rfl | rfl | rfl | ⟨-, rfl⟩)
  exacts [⟨ne 0, rows 0, chain_rows _ _ _ _⟩, ⟨ne 1, rows 1, chain_rows _ _ _ _⟩,
    ⟨ne 2, rows 2, chain_rows _ _ _ _⟩, by simp]

/-- The instance for `k` jobs and the items `w`. -/
private def instanceOf (k S : ℕ) (w : List ℕ) : JobShopFixedJobsWeightedTardinessInstance :=
  shop (2 * w.length + 4) (jobs k S (S + 1) w)

private theorem instanceOf_iff (hk : 3 ≤ k) (hw : w ≠ []) (hS : w.sum = 2 * S) :
    (WellFormed k (instanceOf k S w) ∧
      JobShopFixedJobsWeightedTardinessFeasible (instanceOf k S w)) ↔
      ∃ t : List ℕ, t.Sublist w ∧ t.sum = S := by
  have ok := jobs_spec (k := k) (S := S) (Nat.succ_pos S) hw
  have wf : WellFormed k (instanceOf k S w) :=
    ⟨by simp [instanceOf, shop, length_jobs hk], by simp [instanceOf, shop],
      List.forall_mem_map.mpr fun q hq => (ok q hq).1,
      List.forall_mem_map.mpr fun q hq t ht => ((ok q hq).2.1 t ht).2,
      List.forall_mem_map.mpr fun q hq => (ok q hq).2.2, by simp [instanceOf, shop],
      fun _ h => absurd h List.not_mem_nil,
      { irrefl := fun _ => List.not_mem_nil, trans := fun _ _ _ h => absurd h List.not_mem_nil }⟩
  rw [and_iff_right wf, instanceOf,
    feasible_iff fun q hq => ⟨(ok q hq).1, fun t ht => ((ok q hq).2.1 t ht).1⟩]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨_, _, _, _, _, _, h⟩ := exists_timetable_of_plan hk hs
    exact h.split (Nat.lt_succ_self S) hS
  · rintro ⟨t, ht, h⟩
    obtain ⟨_, _, _, _, _, _, h⟩ := exists_timetable (Nat.lt_succ_self S) hS ht h
    exact exists_plan_of_timetable hk h

/-! ### Polynomial time -/

open BitstringEncoding ComplexityTheory Partition
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open PolyRaw (pair fst snd snd_fst snd_snd natAdd natMul const cons singleton listMap
  listFlatMapIdx)

private theorem polyRow (j : ℕ) :
    PolyRaw fun q : (ℕ × List ℕ) × (ℕ × ℕ) => row (q.1.1 + 1) j q.2 := by
  have hU (c : ℕ) : PolyRaw fun q : (ℕ × List ℕ) × (ℕ × ℕ) => c * (q.1.1 + 1) :=
    natMul (const c) (natAdd (fst.comp fst) (const 1))
  have hμ (c : ℕ) : PolyRaw fun q : (ℕ × List ℕ) × (ℕ × ℕ) => 2 * q.2.2 + c :=
    natAdd (natMul (const 2) snd_snd) (const c)
  have hv : PolyRaw fun q : (ℕ × List ℕ) × (ℕ × ℕ) => q.2.1 + 1 := natAdd snd_fst (const 1)
  match j with
  | 0 => exact cons (pair (hU 3) (hμ 5)) (cons (const (1, 1)) (singleton (pair (hU 7) (hμ 5))))
  | 1 => exact cons (pair (hU 7) (hμ 6)) (cons (const (1, 2)) (singleton (pair (hU 3) (hμ 6))))
  | _ + 2 => exact cons (pair hv (hμ 6)) (cons (pair hv (hμ 5)) (singleton (pair (hU 4) (const 3))))

private theorem polyJobs (k : ℕ) : PolyRaw fun p : ℕ × List ℕ => jobs k p.1 (p.1 + 1) p.2 := by
  have hU (c : ℕ) : PolyRaw fun p : ℕ × List ℕ => c * (p.1 + 1) :=
    natMul (const c) (natAdd fst (const 1))
  have hline {r : ℕ × List ℕ → ℕ} (hr : PolyRaw r) (j : ℕ) :
      PolyRaw fun p : ℕ × List ℕ => line p.1 (p.1 + 1) p.2 (r p) j :=
    pair hr (pair (natAdd (natAdd hr (natMul (snd.comp PolyRaw.length)
      (natAdd (hU 10) (const 1)))) fst) (listFlatMapIdx snd (polyRow j)))
  exact cons (hline (hU 9) 0) (cons (hline (const 0) 1) (cons (hline (hU 7) 2) (const _)))

private theorem polyInstance (k : ℕ) : PolyRaw fun p : ℕ × List ℕ => instanceOf k p.1 p.2 :=
  have ops := listMap (f := fun _ (q : ℕ × ℕ × List (ℕ × ℕ)) => q.2.2) (polyJobs k)
    (snd.comp snd_snd)
  have triples := listMap (f := fun _ (q : ℕ × ℕ × List (ℕ × ℕ)) => (q.1, q.2.1, 1)) (polyJobs k)
    (pair snd_fst (pair (snd.comp snd_fst) (const 1)))
  pair (pair (natAdd (natMul (const 2) (snd.comp PolyRaw.length)) (const 4))
    (pair ops (const 0))) (pair triples (const []))

/-- The instance for a list of numbers: its items are a `0` and the doubled numbers. -/
private def shopOf (k : ℕ) (xs : List ℕ) : JobShopFixedJobsWeightedTardinessInstance :=
  instanceOf k xs.sum (0 :: xs.map (· * 2))

private theorem polyShopOf (k : ℕ) : PolyRaw (shopOf k) := by
  have h : PolyRaw fun xs : List ℕ => (xs.sum, xs.map (· * 2)) :=
    ⟨reduceToSubsetSum, MembershipMachine.isPolyTime_reduceToSubsetSum, fun xs => by
      rw [reduceToSubsetSum, bitDecode_bitEncode, PolyRaw.encode_pair, bitEncode_eq_flatMap]
      rfl⟩
  exact (h.comp (pair fst (cons (const 0) snd))).comp (polyInstance k)

private theorem shopOf_iff (hk : 3 ≤ k) (xs : List ℕ) :
    (WellFormed k (shopOf k xs) ∧ JobShopFixedJobsWeightedTardinessFeasible (shopOf k xs)) ↔
      PartitionFeasible xs := by
  have hS : (0 :: xs.map (· * 2)).sum = 2 * xs.sum := by
    simpa [mul_comm] using List.sum_map_mul_right xs id 2
  rw [shopOf, instanceOf_iff hk (List.cons_ne_nil _ _) hS, feasible_iff_doubled_sublist]
  constructor
  · rintro ⟨t, ht, h⟩
    rcases List.sublist_cons_iff.mp ht with ht | ⟨r, rfl, hr⟩
    · exact ⟨t, ht, h⟩
    · exact ⟨r, hr, by simpa using h⟩
  · exact fun ⟨t, ht, h⟩ => ⟨t, ht.cons 0, h⟩

/-- **SAT reduces to JOB SHOP WITH `k` JOBS, TOTAL WEIGHTED TARDINESS `J|prec;r_i;n=k|Σw_iT_i` for
every fixed `k ≥ 3`.** The reduction is polynomial-time and preserves the decision on every bit
string.

For the underlying NP-hardness result: per Brucker and Knust, *Complexity results for scheduling
problems*, class "Job-shop problems without preemption", $J3|n = 3|C_{\max}$ is NP-hard, citing
Sotskov and Shakhlevich (1995) (the special case with $m = 3$ machines and $k = 3$ jobs, common due
dates, unit weights and bound $K = 0$). -/
public theorem satDec_polyManyOneRed_jobShopFixedJobsWeightedTardiness (k : ℕ)
    (_hk : 3 ≤ k) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (jobShopFixedJobsWeightedTardinessDec k) := by
  classical
  refine (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨fun x => bitEncode ((bitDecode (α := List ℕ) x).elim ((0, [], 0), [], []) (shopOf k)),
      (PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
        (polyDecodable_list polyDecodable_nat) (polyShopOf k) _).comp polyEncode, fun x => ?_⟩
  rw [Bool.eq_iff_iff, partitionDec, jobShopFixedJobsWeightedTardinessDec, bitDecode_bitEncode]
  cases bitDecode (α := List ℕ) x with
  | none => simp [WellFormed]
  | some xs =>
    rw [decide_eq_true_eq, decide_eq_true_eq]
    exact (shopOf_iff _hk xs).symm

end MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedTardiness
