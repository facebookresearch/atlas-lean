/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTimeDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.FlowShop.Hardness
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to TWO-PROCESSOR JOB-SHOP MEAN FLOW TIME

The reduction goes through PARTITION. Let `as` be a list of `n` numbers with sum `T`. Append
`n + 2` zeros to it, so that it has `2 * m` entries, where `m = n + 1`. Put `B = T + 1` and
`H = m * B + T`, take `q > 3 * m * H`, and put `R = m * (2 * m + 1) * q + 3 * m * H`. The shop has
the following jobs, each task written as its length and its processor.

* The gate has the tasks `(H, 2)`, `(m * q, 1)`, `(H, 2)` and `(R, 1)`.
* Each entry `a` of the padded list gives an item, with the tasks `(B + 2 * a, 1)` and `(q, 2)`.

In the intended schedule the gate never waits, and the items run in two batches of `m`, each task
on the processor that the gate leaves free:

| from            | until               | processor 1            | processor 2             |
| --------------- | ------------------- | ---------------------- | ----------------------- |
| `0`             | `H`                 | first tasks of batch 1 | gate                    |
| `H`             | `H + m * q`         | gate                   | second tasks of batch 1 |
| `H + m * q`     | `2 * H + m * q`     | first tasks of batch 2 | gate                    |
| `2 * H + m * q` | `2 * H + m * q + R` | gate                   | second tasks of batch 2 |

The first tasks of the items have total length `2 * H`, so this schedule exists exactly when those
of some `m` items have total length `H`, that is, when some entries of `as` have sum `T / 2`. The
second tasks all have length `q`, so the completion times of the items sum to `R`, in whatever order
they run. The bound is `R` plus the completion time `2 * H + m * q + R` of the gate. It leaves no
other schedule, because the second tasks do not overlap and `q` and `R` are large.

The construction is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTime

open Finset
open JobShopScheduling (JobShopSchedulingInstance Task taskLength taskProcessor)

/-! ### Tasks on one processor -/

section Separate

variable {n q l r : ℕ} {w s : Fin n → ℕ} {D E : Finset (Fin n)}

-- The tasks in `D`, of lengths `w` and started at the times `s`, do not overlap.
private def Separate (w s : Fin n → ℕ) (D : Finset (Fin n)) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, i ≠ j → s i + w i ≤ s j ∨ s j + w j ≤ s i

private lemma Separate.mono (hs : Separate w s D) (h : E ⊆ D) : Separate w s E :=
  fun i hi j hj => hs i (h hi) j (h hj)

-- Tasks that run between the times `l` and `r` have total length at most `r - l`.
private lemma Separate.add_sum_le (hs : Separate w s D) (hlr : l ≤ r)
    (h : ∀ i ∈ D, l ≤ s i ∧ s i + w i ≤ r) : l + ∑ i ∈ D, w i ≤ r := by
  let extend (f : Fin n → ℕ) (j : ℕ) := if h : j < n then f ⟨j, h⟩ else 0
  have he (f : Fin n → ℕ) (i : Fin n) : extend f i = f i := dite_eq_left i.isLt
  have hc := FlowShop.capacity (idx := D.map Fin.valEmbedding) (t := extend s) (a := extend w)
    (lo := l) (hi := r)
  simp only [forall_mem_map, Fin.valEmbedding_apply, he, sum_map] at hc
  have := hc (fun i hi => (h i hi).1) (fun i hi => (h i hi).2) fun i hi j hj hij =>
    hs i hi j hj (Fin.lt_def.mpr hij).ne
  omega

-- The completion times of `k` tasks of length `q` sum to at least `q + 2 * q + ⋯ + k * q`.
private lemma Separate.le_sum (hs : Separate (fun _ => q) s D) :
    #D * (#D + 1) * q ≤ 2 * ∑ i ∈ D, (s i + q) := by
  induction D using Finset.induction_on_max_value s with
  | empty => simp
  | insert i D hi hmax ih =>
    have hs' := hs.mono (subset_insert i D)
    have hlast := hs'.add_sum_le (Nat.zero_le (s i)) fun j hj => by
      have h : s j + q ≤ s i ∨ s i + q ≤ s j :=
        hs j (mem_insert_of_mem hj) i (mem_insert_self ..) (by rintro rfl; exact hi hj)
      have := hmax j hj
      exact ⟨Nat.zero_le _, by omega⟩
    rw [sum_const, smul_eq_mul] at hlast
    rw [card_insert_of_notMem hi, sum_insert hi]
    linarith [ih hs']

-- Run the tasks in `D` one after another from the time `l`. If their lengths are at most `b`, the
-- `k`-th one ends by `l + k * b`, which bounds the sum of their completion times.
private lemma exists_batch (w : Fin n → ℕ) (D : Finset (Fin n)) (l : ℕ) :
    ∃ t : Fin n → ℕ, Separate w t D ∧ (∀ i ∈ D, l ≤ t i ∧ t i + w i ≤ l + ∑ j ∈ D, w j) ∧
      ∀ b, (∀ i ∈ D, w i ≤ b) → 2 * ∑ i ∈ D, (t i + w i) ≤ #D * (#D + 1) * b + 2 * (#D * l) := by
  induction D using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [Separate]⟩
  | insert i D hi ih =>
    obtain ⟨u, hs, hu, hc⟩ := ih
    obtain ⟨t, hti, ht⟩ : ∃ t : Fin n → ℕ, t i = l + ∑ j ∈ D, w j ∧ ∀ j ∈ D, t j = u j :=
      ⟨Function.update u i _, Function.update_self .., fun j hj =>
        Function.update_of_ne (by rintro rfl; exact hi hj) ..⟩
    refine ⟨t, fun j hj k hk hjk => ?_, ?_, fun b hb => ?_⟩
    · rcases mem_insert.mp hj with rfl | hj' <;> rcases mem_insert.mp hk with rfl | hk'
      · exact absurd rfl hjk
      · rw [hti, ht k hk']
        exact .inr (hu k hk').2
      · rw [hti, ht j hj']
        exact .inl (hu j hj').2
      · rw [ht j hj', ht k hk']
        exact hs j hj' k hk' hjk
    · rw [forall_mem_insert, sum_insert hi, hti]
      exact ⟨by omega, fun j hj => by rw [ht j hj]; have := hu j hj; omega⟩
    · rw [forall_mem_insert] at hb
      have h₁ := hc b hb.2
      have h₂ := sum_le_card_nsmul D (fun j => w j) b hb.2
      have h₃ : ∑ j ∈ D, (t j + w j) = ∑ j ∈ D, (u j + w j) :=
        sum_congr rfl fun j hj => by rw [ht j hj]
      rw [smul_eq_mul] at h₂
      rw [sum_insert hi, card_insert_of_notMem hi, h₃, hti]
      linarith [hb.1]

-- Run the tasks in `A` one after another from the time `l`, and the others from the time `r`.
private lemma exists_batches (w : Fin n → ℕ) (A : Finset (Fin n)) (hlr : l + ∑ i ∈ A, w i ≤ r) :
    ∃ t : Fin n → ℕ, Separate w t univ ∧ (∀ i ∈ A, l ≤ t i ∧ t i + w i ≤ l + ∑ j ∈ A, w j) ∧
      (∀ i ∉ A, r ≤ t i ∧ t i + w i ≤ r + ∑ j ∈ Aᶜ, w j) ∧
      ∀ b, (∀ i, w i ≤ b) → 2 * ∑ i, (t i + w i) ≤
        (#A * (#A + 1) + #Aᶜ * (#Aᶜ + 1)) * b + 2 * (#A * l + #Aᶜ * r) := by
  obtain ⟨u, su, hu, cu⟩ := exists_batch w A l
  obtain ⟨v, sv, hv, cv⟩ := exists_batch w Aᶜ r
  simp only [mem_compl] at hv
  obtain ⟨t, tu, tv⟩ : ∃ t : Fin n → ℕ, (∀ i ∈ A, t i = u i) ∧ ∀ i ∉ A, t i = v i :=
    ⟨fun i => if i ∈ A then u i else v i, fun i hi => ite_eq_left hi, fun i hi => ite_eq_right hi⟩
  refine ⟨t, fun i _ j _ hij => ?_, fun i hi => tu i hi ▸ hu i hi, fun i hi => tv i hi ▸ hv i hi,
    fun b hb => ?_⟩
  · by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · rw [tu i hi, tu j hj]
      exact su i hi j hj hij
    · rw [tu i hi, tv j hj]
      exact .inl ((hu i hi).2.trans (hlr.trans (hv j hj).1))
    · rw [tv i hi, tu j hj]
      exact .inr ((hu j hj).2.trans (hlr.trans (hv i hi).1))
    · rw [tv i hi, tv j hj]
      exact sv i (mem_compl.mpr hi) j (mem_compl.mpr hj) hij
  · have h₁ := cu b fun i _ => hb i
    have h₂ := cv b fun i _ => hb i
    rw [← sum_add_sum_compl A, sum_congr rfl fun i hi => by rw [tu i hi],
      sum_congr (s₁ := Aᶜ) rfl fun i hi => by rw [tv i (mem_compl.mp hi)]]
    linarith

end Separate

/-! ### Timetables of the gate and the items -/

section Timetable

variable {n m B H q R : ℕ} {w : Fin n → ℕ}

-- A schedule of the gate `(H, 2), (M, 1), (H, 2), (R, 1)` and the items `(w i, 1), (q, 2)`, whose
-- completion times sum to at most `K`. The tasks of the gate start at the times `g 0`, `g 1`, `g 2`
-- and `g 3`. The first task of the item `i` starts at `f i`, and its second task at `s i`.
private structure Timetable (w : Fin n → ℕ) (H M q R K : ℕ) (g : ℕ → ℕ) (f s : Fin n → ℕ) :
    Prop where
  -- Every job runs its tasks in order.
  gate : g 0 + H ≤ g 1 ∧ g 1 + M ≤ g 2 ∧ g 2 + H ≤ g 3
  item : ∀ i, f i + w i ≤ s i
  -- On processor 1, the first tasks of the items overlap neither each other nor the gate.
  first : Separate w f univ
  gate_first : ∀ i, (f i + w i ≤ g 1 ∨ g 1 + M ≤ f i) ∧ (f i + w i ≤ g 3 ∨ g 3 + R ≤ f i)
  -- On processor 2, the second tasks of the items overlap neither each other nor the gate.
  second : Separate (fun _ => q) s univ
  gate_second : ∀ i, (s i + q ≤ g 0 ∨ g 0 + H ≤ s i) ∧ (s i + q ≤ g 2 ∨ g 2 + H ≤ s i)
  total : g 3 + R + ∑ i, (s i + q) ≤ K

-- In a timetable that meets the bound, the first tasks of `m` items fill a window of length `H`.
private lemma exists_half {g : ℕ → ℕ} {f s : Fin n → ℕ} (hn : n = 2 * m) (hw : ∀ i, B ≤ w i)
    (hsum : ∑ i, w i = 2 * H) (hB : H < (m + 1) * B) (hH : 0 < H) (hq : 3 * (m * H) < q)
    (hR : R = m * (2 * m + 1) * q + 3 * (m * H))
    (h : Timetable w H (m * q) q R (2 * R + 2 * H + m * q) g f s) :
    ∃ A : Finset (Fin n), #A = m ∧ ∑ i ∈ A, w i = H := by
  obtain ⟨⟨hg₁, hg₂, hg₃⟩, hfs, hf, hgf, hs, hgs, hK⟩ := h
  have hcard : #(univ : Finset (Fin n)) = 2 * m := (card_fin n).trans hn
  have htwo : 2 * m * (2 * m + 1) * q = 2 * (m * (2 * m + 1) * q) := by ring
  -- The third task of the gate starts before `H + (m + 1) * q`, so its first task runs before all
  -- second tasks of the items.
  have hall := hs.le_sum
  rw [hcard, htwo] at hall
  have hstart (i) : g 0 + H ≤ s i := by
    have := (hgs i).1
    omega
  -- At most `m` of these second tasks run before the third task of the gate.
  let A := univ.filter (s · < g 2)
  have hA (i) : i ∈ A ↔ s i < g 2 := by simp [A]
  have hle : #A ≤ m := by
    have := (hs.mono (subset_univ A)).add_sum_le (l := H) (r := g 2) (by omega) fun i hi => by
      have := hstart i
      have := (hgs i).2
      have := (hA i).mp hi
      omega
    rw [sum_const, smul_eq_mul] at this
    by_contra! hlt
    have := Nat.mul_le_mul_right q hlt
    rw [Nat.succ_mul] at this
    omega
  -- Cut the first and the third task of the gate out of the timetable.
  let c i := if s i < g 2 then H else 2 * H
  have hcs (i) : c i ≤ s i := by
    have := hstart i
    have := (hgs i).2
    simp only [c]
    split_ifs <;> omega
  have hcut : Separate (fun _ => q) (fun i => s i - c i) univ := fun i hi j hj hij => by
    have := hs i hi j hj hij
    have := hstart i
    have := hstart j
    have := (hgs i).2
    have := (hgs j).2
    simp only [c] at *
    split_ifs <;> omega
  have hrest := hcut.le_sum
  rw [hcard, htwo] at hrest
  have hsplit : ∑ i, (s i + q) = ∑ i, (s i - c i + q) + ∑ i, c i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by have := hcs i; omega
  have hc : ∑ i, c i + #A * H = 4 * (m * H) := by
    rw [← smul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib,
      show 4 * (m * H) = #(univ : Finset (Fin n)) • (2 * H) by rw [hcard, smul_eq_mul]; ring,
      ← sum_const]
    exact sum_congr rfl fun i _ => by simp only [c]; split_ifs <;> omega
  -- Hence exactly `m` second tasks run before the third task of the gate, which never waits.
  have hle' := Nat.mul_le_mul_right H hle
  have hAm : #A = m := Nat.eq_of_mul_eq_mul_right hH (by omega)
  have hin (i) (hi : i ∈ A) : 0 ≤ f i ∧ f i + w i ≤ H := by
    have := (hgf i).1
    have := hfs i
    have := (hA i).mp hi
    omega
  have hout (i) (hi : i ∉ A) : g 1 + m * q ≤ f i ∧ f i + w i ≤ g 3 := by
    have hlate : H < f i + w i := by
      by_contra! hle
      have h₁ := card_nsmul_le_sum (insert i A) (fun j => w j) B fun j _ => hw j
      have h₂ := (hf.mono (subset_univ (insert i A))).add_sum_le (Nat.zero_le H)
        ((forall_mem_insert ..).mpr ⟨⟨Nat.zero_le _, hle⟩, hin⟩)
      rw [card_insert_of_notMem hi, hAm, smul_eq_mul] at h₁
      omega
    have hend : s i + q ≤ ∑ i, (s i + q) :=
      single_le_sum (f := fun i => s i + q) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have := hfs i
    have := hgf i
    omega
  have h₁ := (hf.mono (subset_univ A)).add_sum_le (Nat.zero_le H) hin
  have h₂ := (hf.mono (subset_univ Aᶜ)).add_sum_le (by omega) fun i hi =>
    hout i (mem_compl.mp hi)
  have := sum_add_sum_compl A w
  exact ⟨A, hAm, by omega⟩

-- If the first tasks of `m` items have total length `H`, then the intended timetable exists.
private lemma exists_timetable (hn : n = 2 * m) (hsum : ∑ i, w i = 2 * H)
    (hR : R = m * (2 * m + 1) * q + 3 * (m * H)) {A : Finset (Fin n)} (hAm : #A = m)
    (hA : ∑ i ∈ A, w i = H) :
    ∃ g f s, Timetable w H (m * q) q R (2 * R + 2 * H + m * q) g f s := by
  have hcm : #Aᶜ = m := by rw [card_compl, Fintype.card_fin, hAm]; omega
  have hc : ∑ i ∈ Aᶜ, w i = H := by have := sum_add_sum_compl A w; omega
  obtain ⟨f, sf, hf, hf', -⟩ := exists_batches w A (l := 0) (r := H + m * q) (by omega)
  obtain ⟨s, ss, hs, hs', hsum'⟩ := exists_batches (fun _ => q) A (l := H) (r := 2 * H + m * q)
    (by rw [sum_const, smul_eq_mul, hAm]; omega)
  simp only [sum_const, smul_eq_mul, hAm, hcm, hA, hc] at hf hf' hs hs' hsum'
  have hsum' := hsum' q fun _ => le_rfl
  have key (i) : (f i + w i ≤ H ∧ H ≤ s i ∧ s i + q ≤ H + m * q) ∨
      (H + m * q ≤ f i ∧ f i + w i ≤ 2 * H + m * q ∧ 2 * H + m * q ≤ s i) := by
    by_cases hi : i ∈ A
    · have := hf i hi
      have := hs i hi
      omega
    · have := hf' i hi
      have := hs' i hi
      omega
  refine ⟨fun k => [0, H, H + m * q, 2 * H + m * q].getD k 0, f, s, ?_, fun i => ?_, sf,
    fun i => ?_, ss, fun i => ?_, ?_⟩
  · simp
    omega
  · have := key i
    omega
  · have := key i
    simp
    omega
  · have := key i
    simp
    omega
  · simp
    linarith

end Timetable

/-! ### Schedules of the shop -/

section Schedule

private abbrev Job := List (ℕ × ℕ)

variable {a b : Job} {s t g : ℕ → ℕ} {H M R q v w c : ℕ}

-- The tasks of the job `a` start at the times `s`, in order, and the last one ends at the time `c`.
private def Runs (a : Job) (s : ℕ → ℕ) (c : ℕ) : Prop :=
  (∀ k l : Fin a.length, l.val = k.val + 1 → s k + (a.get k).1 ≤ s l) ∧
    ∀ k : Fin a.length, k.val + 1 = a.length → c = s k + (a.get k).1

-- No task of the job `a`, started at the times `s`, overlaps a task of the job `b`, started at the
-- times `t`, on the same processor.
private def Apart (a b : Job) (s t : ℕ → ℕ) : Prop :=
  ∀ (k : Fin a.length) (l : Fin b.length), (a.get k).2 = (b.get l).2 →
    s k + (a.get k).1 ≤ t l ∨ t l + (b.get l).1 ≤ s k

-- A task of a job ends by the start of each later task of the job.
private lemma Runs.add_le (h : Runs a s c) {k l : Fin a.length} (hkl : k < l) :
    s k + (a.get k).1 ≤ s l := by
  obtain ⟨l, hl⟩ := l
  induction l with
  | zero => exact absurd hkl (Nat.not_lt_zero _)
  | succ l ih =>
    have hl' : l < a.length := by omega
    have hstep := h.1 ⟨l, hl'⟩ ⟨l + 1, hl⟩ rfl
    rcases (Nat.lt_succ_iff.mp hkl).eq_or_lt with he | hlt
    · rwa [show k = ⟨l, hl'⟩ from Fin.ext he]
    · exact (ih hl' hlt).trans ((Nat.le_add_right _ _).trans hstep)

-- When all tasks have positive length, a schedule is a choice of start times for each job. The
-- tasks of a job run in order, and tasks of different jobs do not overlap on a processor.
private lemma feasible_iff_runs {jobs : List Job} (hpos : ∀ a ∈ jobs, ∀ t ∈ a, 0 < t.1) (K : ℕ) :
    TwoProcessorJobShopMeanFlowTimeFeasible (2, jobs, K) ↔
      ∃ (s : Fin jobs.length → ℕ → ℕ) (c : Fin jobs.length → ℕ),
        (∀ j, Runs (jobs.get j) (s j) (c j)) ∧
        (∀ i j, i < j → Apart (jobs.get i) (jobs.get j) (s i) (s j)) ∧ ∑ j, c j ≤ K := by
  constructor
  · rintro ⟨σ, hinj, hsep, hrun, c, hc, hK⟩
    let s (j : Fin jobs.length) (k : ℕ) := if h : k < (jobs.get j).length then σ ⟨j, k, h⟩ else 0
    have hs (j) (k : Fin (jobs.get j).length) : s j k = σ ⟨j, k⟩ := dite_eq_left k.isLt
    refine ⟨s, c, fun j => ⟨fun k l h => ?_, fun k h => ?_⟩, fun i j hij k l hp => ?_, hK⟩
    · rw [hs, hs]
      exact hrun j k l h
    · rw [hs]
      exact hc j k h
    · rw [hs, hs]
      rcases lt_trichotomy (σ ⟨i, k⟩) (σ ⟨j, l⟩) with h | h | h
      · exact .inl (hsep ⟨j, l⟩ ⟨i, k⟩ hp.symm h)
      · exact absurd (congrArg Sigma.fst (hinj ⟨i, k⟩ ⟨j, l⟩ hp h)) hij.ne
      · exact .inr (hsep ⟨i, k⟩ ⟨j, l⟩ hp h)
  · rintro ⟨s, c, hrun, hapart, hK⟩
    let σ (x : Task (2, jobs, K)) := s x.1 x.2
    have key (x y : Task (2, jobs, K)) (hp : taskProcessor _ x = taskProcessor _ y) (hne : x ≠ y) :
        σ x + taskLength _ x ≤ σ y ∨ σ y + taskLength _ y ≤ σ x := by
      obtain ⟨i, k⟩ := x
      obtain ⟨j, l⟩ := y
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact hapart i j hij k l hp
      · rcases lt_or_gt_of_ne fun h : k = l => hne (h ▸ rfl) with hkl | hkl
        · exact .inl ((hrun i).add_le hkl)
        · exact .inr ((hrun i).add_le hkl)
      · exact (hapart j i hij l k hp.symm).symm
    have hlen (x : Task (2, jobs, K)) : 0 < taskLength _ x :=
      hpos _ (List.get_mem ..) _ (List.get_mem ..)
    refine ⟨σ, fun x y hp h => ?_, fun x y hp h => ?_, fun j => (hrun j).1, c,
      fun j => (hrun j).2, hK⟩
    · by_contra hne
      have := key x y hp hne
      have := hlen x
      have := hlen y
      omega
    · have := key x y hp fun e => (e ▸ h).false
      have := hlen x
      omega

private def gate (H M R : ℕ) : Job := [(H, 2), (M, 1), (H, 2), (R, 1)]

private def item (q w : ℕ) : Job := [(w, 1), (q, 2)]

private lemma runs_gate : Runs (gate H M R) g c ↔
    (g 0 + H ≤ g 1 ∧ g 1 + M ≤ g 2 ∧ g 2 + H ≤ g 3) ∧ c = g 3 + R := by
  simp [Runs, gate, Fin.forall_fin_succ]

private lemma runs_item : Runs (item q w) t c ↔ t 0 + w ≤ t 1 ∧ c = t 1 + q := by
  simp [Runs, item, Fin.forall_fin_succ]

private lemma apart_gate_item : Apart (gate H M R) (item q w) g t ↔
    ((t 0 + w ≤ g 1 ∨ g 1 + M ≤ t 0) ∧ (t 0 + w ≤ g 3 ∨ g 3 + R ≤ t 0)) ∧
      (t 1 + q ≤ g 0 ∨ g 0 + H ≤ t 1) ∧ (t 1 + q ≤ g 2 ∨ g 2 + H ≤ t 1) := by
  simp [Apart, gate, item, Fin.forall_fin_succ]
  tauto

private lemma apart_item_item : Apart (item q v) (item q w) s t ↔
    (s 0 + v ≤ t 0 ∨ t 0 + w ≤ s 0) ∧ (s 1 + q ≤ t 1 ∨ t 1 + q ≤ s 1) := by
  simp [Apart, item, Fin.forall_fin_succ]

-- For positive lengths, the schedules of the gate and the items `jobs` are the timetables.
private lemma feasible_iff_timetable {jobs : List Job} {w : Fin jobs.length → ℕ}
    (hj : ∀ i, jobs.get i = item q (w i)) (hw : ∀ i, 0 < w i) (hH : 0 < H) (hM : 0 < M)
    (hq : 0 < q) (hR : 0 < R) (K : ℕ) :
    TwoProcessorJobShopMeanFlowTimeFeasible (2, gate H M R :: jobs, K) ↔
      ∃ g f s, Timetable w H M q R K g f s := by
  have hpos : ∀ a ∈ gate H M R :: jobs, ∀ t ∈ a, 0 < t.1 := by
    refine List.forall_mem_cons.mpr ⟨by simp [gate, hH, hM, hR], fun a ha => ?_⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem ha
    rw [hj]
    simp [item, hw, hq]
  rw [feasible_iff_runs hpos]
  let a : Fin (jobs.length + 1) → Job := (gate H M R :: jobs).get
  have hz : a 0 = gate H M R := rfl
  have hs (i : Fin jobs.length) : a i.succ = item q (w i) := hj i
  change (∃ (s : Fin (jobs.length + 1) → ℕ → ℕ) (c : Fin (jobs.length + 1) → ℕ),
    (∀ j, Runs (a j) (s j) (c j)) ∧ (∀ i j, i < j → Apart (a i) (a j) (s i) (s j)) ∧
      ∑ j, c j ≤ K) ↔ _
  constructor
  · rintro ⟨s, c, hrun, hapart, hK⟩
    have h₁ := hrun 0
    have h₂ (i) := hrun (Fin.succ i)
    have h₃ (i) := hapart 0 (Fin.succ i) (Fin.succ_pos i)
    have h₄ (i j) (h : i < j) := hapart (Fin.succ i) (Fin.succ j) (Fin.succ_lt_succ_iff.mpr h)
    simp only [hz, hs, runs_gate, runs_item, apart_gate_item, apart_item_item] at h₁ h₂ h₃ h₄
    rw [Fin.sum_univ_succ, h₁.2, sum_congr rfl fun i _ => (h₂ i).2] at hK
    exact ⟨s 0, fun i => s i.succ 0, fun i => s i.succ 1, h₁.1, fun i => (h₂ i).1,
      fun i _ j _ h => h.lt_or_gt.elim (fun h => (h₄ i j h).1) fun h => (h₄ j i h).1.symm,
      fun i => (h₃ i).1,
      fun i _ j _ h => h.lt_or_gt.elim (fun h => (h₄ i j h).2) fun h => (h₄ j i h).2.symm,
      fun i => (h₃ i).2, hK⟩
  · rintro ⟨g, f, s, h⟩
    refine ⟨Fin.cons g fun i k => [f i, s i].getD k 0, Fin.cons (g 3 + R) fun i => s i + q,
      ?_, ?_, ?_⟩
    · simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, hz, hs, runs_gate, runs_item]
      exact ⟨⟨h.gate, trivial⟩, fun i => ⟨h.item i, rfl⟩⟩
    · simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, hz, hs, apart_gate_item,
        apart_item_item]
      exact ⟨⟨fun h => absurd h (lt_irrefl _), fun i _ => ⟨h.gate_first i, h.gate_second i⟩⟩,
        fun i => ⟨fun h => absurd h (Fin.not_lt_zero _), fun j hij =>
          have hij := (Fin.succ_lt_succ_iff.mp hij).ne
          ⟨h.first i (mem_univ i) j (mem_univ j) hij,
            h.second i (mem_univ i) j (mem_univ j) hij⟩⟩⟩
    · simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using h.total

end Schedule

/-! ### The shop of a PARTITION instance -/

-- Append zeros, so that every sublist of `as` extends to one of half the length.
private def pad (as : List ℕ) : List ℕ := as ++ List.replicate (as.length + 2) 0

-- The shop described at the top, with the least `q` allowed there.
private def shop (as : List ℕ) : JobShopSchedulingInstance :=
  let m := as.length + 1
  let B := as.sum + 1
  let H := m * B + as.sum
  let q := 3 * (m * H) + 1
  let R := m * (2 * m + 1) * q + 3 * (m * H)
  (2, gate H (m * q) R :: (pad as).map fun a => item q (B + 2 * a), 2 * R + 2 * H + m * q)

private lemma shop_wellFormed (as : List ℕ) : WellFormed (shop as) := by
  simp only [WellFormed, JobShopScheduling.WellFormed, shop, gate, item, List.forall_mem_cons,
    List.forall_mem_map]
  simp [List.isChain_cons_cons]

private lemma shop_feasible_iff (as : List ℕ) :
    TwoProcessorJobShopMeanFlowTimeFeasible (shop as) ↔ Partition.PartitionFeasible as := by
  let m := as.length + 1
  let B := as.sum + 1
  let H := m * B + as.sum
  let q := 3 * (m * H) + 1
  let R := m * (2 * m + 1) * q + 3 * (m * H)
  let jobs := (pad as).map fun a => item q (B + 2 * a)
  have hlen : jobs.length = (pad as).length := List.length_map _
  have hn : jobs.length = 2 * m := by
    simp only [hlen, pad, List.length_append, List.length_replicate, m]
    omega
  -- The entries of the padded list, indexed by the items.
  let x (i : Fin jobs.length) : ℕ := (pad as).get (i.cast hlen)
  have hx : (List.finRange jobs.length).map x = pad as :=
    List.ext_getElem (by simp [hlen]) fun i _ _ => by simp [x]
  have hsum : ∑ i, x i = as.sum := by
    rw [Fin.sum_univ_def, hx]
    simp [pad]
  have hw : ∑ i, (B + 2 * x i) = 2 * H := by
    rw [sum_add_distrib, sum_const, (card_fin _).trans hn, smul_eq_mul, ← mul_sum, hsum]
    simp only [H]
    ring
  have hmH : 0 < m * H := by positivity
  have hH : 0 < H := Nat.pos_of_mul_pos_left hmH
  change TwoProcessorJobShopMeanFlowTimeFeasible
    (2, gate H (m * q) R :: jobs, 2 * R + 2 * H + m * q) ↔ _
  rw [feasible_iff_timetable (q := q) (w := fun i => B + 2 * x i) (fun i => by simp [jobs, x])
    (fun i => by omega) hH (by positivity) (by omega) (by omega)]
  constructor
  · rintro ⟨g, f, s, h⟩
    obtain ⟨A, hAm, hA⟩ := exists_half hn (fun i => Nat.le_add_right B _) hw
      (by simp only [H, B]; linarith) hH (Nat.lt_succ_self _) rfl h
    rw [sum_add_distrib, sum_const, hAm, smul_eq_mul, ← mul_sum] at hA
    obtain ⟨ys, hys, he⟩ := (List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange _) x
      (∑ i ∈ A, x i)).mpr ⟨A, by simp, rfl⟩
    rw [hx] at hys
    obtain ⟨a, b, rfl, ha, hb⟩ := List.sublist_append_iff.mp hys
    obtain ⟨k, -, rfl⟩ := List.sublist_replicate_iff.mp hb
    simp only [List.sum_append, List.sum_replicate, smul_zero, add_zero] at he
    exact ⟨a, ha, by simp only [H] at hA; omega⟩
  · rintro ⟨a, ha, he⟩
    have hz := ha.append ((List.replicate_sublist_replicate (0 : ℕ)).mpr
      (show m - a.length ≤ as.length + 2 by omega))
    rw [← pad, ← hx] at hz
    obtain ⟨l, hl, hz⟩ := List.sublist_map_iff.mp hz
    have hnodup := (List.nodup_finRange _).sublist hl
    have hlength := congrArg List.length hz
    have hsum' := congrArg List.sum hz
    simp only [List.length_append, List.length_replicate, List.length_map, List.sum_append,
      List.sum_replicate, smul_zero, add_zero] at hlength hsum'
    have := ha.length_le
    have hAm : #l.toFinset = m := by
      rw [List.toFinset_card_of_nodup hnodup]
      omega
    refine exists_timetable hn hw rfl hAm ?_
    rw [sum_add_distrib, sum_const, hAm, smul_eq_mul, ← mul_sum, List.sum_toFinset _ hnodup,
      ← hsum']
    simp only [H]
    omega

/-! ### The reduction takes polynomial time -/

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.PolyRaw (cons const fst listMap nil pair snd succ)

-- The reduction from PARTITION to SUBSET-SUM writes this sum in its first frame.
private lemma polySum : PolyRaw fun as : List ℕ => as.sum := by
  refine ⟨_, Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp
    FrameLoop.polyFirstFrame, fun as => ?_⟩
  simp [Partition.reduceToSubsetSum, Cslib.Complexity.Karp.encodeSS,
    BinaryNatEncoding.bitEncode_nat]

private lemma polyShop : PolyRaw shop := by
  let m (as : List ℕ) := as.length + 1
  let B (as : List ℕ) := as.sum + 1
  let H (as : List ℕ) := m as * B as + as.sum
  let q (as : List ℕ) := 3 * (m as * H as) + 1
  have hm : PolyRaw m := PolyRaw.length.comp succ
  have hB : PolyRaw B := polySum.comp succ
  have hH : PolyRaw H := (hm.natMul hB).natAdd polySum
  have hW : PolyRaw fun as => 3 * (m as * H as) := (const 3).natMul (hm.natMul hH)
  have hq : PolyRaw q := hW.comp succ
  have hM : PolyRaw fun as => m as * q as := hm.natMul hq
  have hR : PolyRaw fun as => m as * (2 * m as + 1) * q as + 3 * (m as * H as) :=
    ((hm.natMul (((const 2).natMul hm).comp succ)).natMul hq).natAdd hW
  have hpad : PolyRaw pad := by
    refine (PolyRaw.id.append (cons (const 0) (cons (const 0)
      (listMap (f := fun _ _ => 0) PolyRaw.id (const 0))))).congr fun as => ?_
    simp [pad, List.replicate_succ]
  have hitems : PolyRaw fun as => (pad as).map fun a => item (q as) (B as + 2 * a) :=
    listMap (f := fun as a => item (q as) (B as + 2 * a)) hpad
      (cons (pair ((fst.comp hB).natAdd ((const 2).natMul snd)) (const 1))
        (cons (pair (fst.comp hq) (const 2)) nil))
  exact pair (const 2) (pair (cons (cons (pair hH (const 2)) (cons (pair hM (const 1))
    (cons (pair hH (const 2)) (cons (pair hR (const 1)) nil)))) hitems)
    ((((const 2).natMul hR).natAdd ((const 2).natMul hH)).natAdd hM))

-- A bit string that encodes no list goes to a malformed instance, without processors.
private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := List ℕ) x).elim (0, [], 0) shop)

private lemma polyReduce : IsPolyTime reduce :=
  (polyShop.decodeElim (polyCanonical_list polyCanonical_nat)
    (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat) _).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private lemma reduce_correct (x : List Bool) :
    Partition.partitionDec x = twoProcessorJobShopMeanFlowTimeDec (reduce x) := by
  have hdec (i : JobShopSchedulingInstance) : twoProcessorJobShopMeanFlowTimeDec (bitEncode i) =
      true ↔ WellFormed i ∧ TwoProcessorJobShopMeanFlowTimeFeasible i := by
    simp [twoProcessorJobShopMeanFlowTimeDec, bitDecode_bitEncode]
  rw [Bool.eq_iff_iff, reduce, hdec, Partition.partitionDec]
  cases bitDecode (α := List ℕ) x with
  | none => simp [WellFormed]
  | some as => simp [shop_wellFormed, shop_feasible_iff]

/-- **SAT reduces to TWO-PROCESSOR JOB-SHOP MEAN FLOW TIME (`J2||ΣC_i`).** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS18] and [SS15], comment;
Garey, Johnson and Sethi (1976); Brucker and Knust's classification. -/
public theorem satDec_polyManyOneRed_twoProcessorJobShopMeanFlowTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorJobShopMeanFlowTimeDec :=
  (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTime
