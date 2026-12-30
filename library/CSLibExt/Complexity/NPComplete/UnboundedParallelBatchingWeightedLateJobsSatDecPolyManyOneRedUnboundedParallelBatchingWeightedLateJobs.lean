/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedLateJobsDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Computability.TuringMachine.Computable
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to unbounded parallel-batching weighted late jobs

`satDec_polyManyOneRed_unboundedParallelBatchingWeightedLateJobs` factors the reduction
through PARTITION. Each doubled entry gives a mandatory job and an optional job with the
same deadline. The mandatory jobs force successive batches. Adding an optional job to its
batch extends the batch and saves late weight by the value of the entry. A binary encoder
constructs the job list in polynomial time.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedLateJobs

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp
open BoundedParallelBatchingReleaseCompletion (batchLength IsBatchSequence completion)
open UnboundedParallelBatchingReleaseWeightedLateJobs
  (UnboundedParallelBatchingReleaseWeightedLateJobsFeasible)
open UnboundedParallelBatchingReleaseWeightedTardiness (Job proc release dueDate weight)
open UnboundedParallelBatchingWeightedTardiness (WellFormed)

private abbrev Instance := List (ℕ × ℕ × ℕ × ℕ) × ℕ

private def duration (M k : ℕ) : ℕ := M * 2 ^ k

private def baseline (M k : ℕ) : ℕ := ∑ i ∈ Finset.range k, duration M i

private theorem baseline_succ (M k : ℕ) :
    baseline M (k + 1) = baseline M k + duration M k :=
  Finset.sum_range_succ _ _

private theorem baseline_add (M k : ℕ) : baseline M k + M = duration M k := by
  induction k with
  | zero => simp [baseline, duration]
  | succ k ih =>
    have h : duration M (k + 1) = duration M k + duration M k := by
      simp [duration, pow_succ, Nat.mul_two, Nat.mul_add]
    rw [baseline_succ, h]
    omega

private def deadline (M t k : ℕ) : ℕ := baseline M (k + 1) + t

private theorem deadline_lt {M t i j : ℕ} (hM : t < M) (hij : i < j) :
    deadline M t i < duration M j := by
  have hd := baseline_add M (i + 1)
  have hm : duration M (i + 1) ≤ duration M j :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hij)
  unfold deadline
  omega

private def row (p d t a : ℕ) (optional : Bool) : ℕ × ℕ × ℕ × ℕ :=
  if optional then (p + a, 0, d, a) else (p, 0, d, t + 1)

private def jobs (M t k : ℕ) (as : List ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  List.ofFn fun j : Fin (2 * as.length) =>
    row (duration M (k + j.val / 2)) (deadline M t (k + j.val / 2)) t
      (as.getD (j.val / 2) 0) (decide (j.val % 2 = 1))

private def instanceOf (M t : ℕ) (as : List ℕ) : Instance := (jobs M t 0 as, t)

private def slot (M t : ℕ) (as : List ℕ) : (Fin as.length × Bool) ≃ Job (instanceOf M t as) where
  toFun u := ⟨2 * u.1.val + u.2.toNat, by
    have hb : u.2.toNat ≤ 1 := by cases u.2 <;> decide
    simpa [instanceOf, jobs] using (show 2 * u.1.val + u.2.toNat < 2 * as.length from by omega)⟩
  invFun j := (⟨j.val / 2, by
    have hj : j.val < 2 * as.length := by simpa [instanceOf, jobs] using j.isLt
    omega⟩, decide (j.val % 2 = 1))
  left_inv := by
    rintro ⟨i, b⟩
    apply Prod.ext
    · apply Fin.ext
      change (2 * i.val + b.toNat) / 2 = i.val
      cases b <;> simp
      omega
    · change decide ((2 * i.val + b.toNat) % 2 = 1) = b
      cases b <;> simp
  right_inv := by
    intro j
    apply Fin.ext
    change 2 * (j.val / 2) + (decide (j.val % 2 = 1)).toNat = j.val
    by_cases h : j.val % 2 = 1 <;> simp [h] <;> omega

private def entry (as : List ℕ) (i : Fin as.length) : ℕ := as[i]

private theorem row_at (M t : ℕ) (as : List ℕ) (i : Fin as.length) (b : Bool) :
    (jobs M t 0 as).get (slot M t as (i, b)) =
      row (duration M i) (deadline M t i) t (entry as i) b := by
  have hdiv : (2 * i.val + b.toNat) / 2 = i.val := by
    cases b <;> simp
    omega
  have hmod : decide ((2 * i.val + b.toNat) % 2 = 1) = b := by
    cases b <;> simp
  let f (j : Fin (2 * as.length)) :=
    row (duration M (0 + j.val / 2)) (deadline M t (0 + j.val / 2)) t
      (as.getD (j.val / 2) 0) (decide (j.val % 2 = 1))
  have hj : 2 * i.val + b.toNat < (List.ofFn f).length := by
    rw [List.length_ofFn]
    cases b <;> simp
    omega
  change (List.ofFn f)[2 * i.val + b.toNat]'hj = _
  rw [List.getElem_ofFn]
  change row (duration M (0 + (2 * i.val + b.toNat) / 2))
    (deadline M t (0 + (2 * i.val + b.toNat) / 2)) t
    (as.getD ((2 * i.val + b.toNat) / 2) 0) (decide ((2 * i.val + b.toNat) % 2 = 1)) = _
  simp only [hdiv, hmod, Nat.zero_add, List.getD_eq_getElem _ _ i.isLt, entry, Fin.getElem_fin]

private theorem proc_at (M t : ℕ) (as : List ℕ) (i : Fin as.length) (b : Bool) :
    proc (instanceOf M t as) (slot M t as (i, b)) =
      duration M i + if b then entry as i else 0 := by
  change ((jobs M t 0 as).get _).1 = _
  rw [row_at]
  cases b <;> simp [row]

private theorem due_at (M t : ℕ) (as : List ℕ) (i : Fin as.length) (b : Bool) :
    dueDate (instanceOf M t as) (slot M t as (i, b)) = deadline M t i := by
  change ((jobs M t 0 as).get _).2.2.1 = _
  rw [row_at]
  cases b <;> rfl

private theorem weight_at (M t : ℕ) (as : List ℕ) (i : Fin as.length) (b : Bool) :
    weight (instanceOf M t as) (slot M t as (i, b)) = if b then entry as i else t + 1 := by
  change ((jobs M t 0 as).get _).2.2.2 = _
  rw [row_at]
  cases b <;> rfl

private theorem release_at (M t : ℕ) (as : List ℕ) (j : Job (instanceOf M t as)) :
    release (instanceOf M t as) j = 0 := by
  obtain ⟨⟨i, b⟩, rfl⟩ := (slot M t as).surjective j
  change ((jobs M t 0 as).get _).2.1 = _
  rw [row_at]
  cases b <;> rfl

private theorem wellFormed_instance {M t : ℕ} (hM : 0 < M) (as : List ℕ) :
    WellFormed (instanceOf M t as) := by
  have hp (j : Job (instanceOf M t as)) : 0 < proc (instanceOf M t as) j := by
    obtain ⟨⟨i, b⟩, rfl⟩ := (slot M t as).surjective j
    rw [proc_at]
    exact Nat.add_pos_left (Nat.mul_pos hM (by positivity)) _
  constructor
  · intro a ha
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ha
    exact hj ▸ hp j
  · intro a ha
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ha
    exact hj ▸ release_at M t as j

private theorem own_length {n : ℕ} (p : Fin n → ℕ) (B : Fin n → ℕ) (j : Fin n) :
    p j ≤ batchLength p B (B j) :=
  Finset.le_sup (f := p) (by simp)

private theorem selected_sublist (as : List ℕ) (s : List ℕ) :
    s.Sublist as ↔ ∃ f : Fin as.length → Bool,
      s = (List.ofFn fun i => if f i then [entry as i] else []).flatten := by
  induction as generalizing s with
  | nil => simp [List.sublist_nil]
  | cons a as ih =>
    constructor
    · intro hs
      rcases List.sublist_cons_iff.mp hs with htail | ⟨r, hr, htail⟩
      · obtain ⟨f, rfl⟩ := (ih _).mp htail
        exact ⟨Fin.cons false f, by simp [List.ofFn_succ, entry]⟩
      · subst s
        obtain ⟨f, rfl⟩ := (ih _).mp htail
        exact ⟨Fin.cons true f, by simp [List.ofFn_succ, entry]⟩
    · rintro ⟨f, rfl⟩
      have h := (ih _).mpr ⟨fun i => f i.succ, rfl⟩
      rw [List.ofFn_succ]
      cases hf : f 0
      · simpa [hf, entry] using h.cons a
      · simpa [hf, entry] using h.cons_cons a

private def selected (as : List ℕ) (f : Fin as.length → Bool) : ℕ :=
  ∑ i, if f i then entry as i else 0

private theorem sublist_sum_iff (as : List ℕ) (t : ℕ) :
    (∃ s : List ℕ, s.Sublist as ∧ s.sum = t) ↔
      ∃ f : Fin as.length → Bool, selected as f = t := by
  have hv (f : Fin as.length → Bool) :
      ((List.ofFn fun i => if f i then [entry as i] else []).flatten).sum =
        selected as f := by
    rw [List.sum_flatten, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl (fun i _ => by cases h : f i <;> simp [h])
  simp only [selected_sublist]
  constructor
  · rintro ⟨s, ⟨f, rfl⟩, h⟩
    exact ⟨f, (hv f).symm.trans h⟩
  · rintro ⟨f, h⟩
    exact ⟨_, ⟨f, rfl⟩, (hv f).trans h⟩

private theorem total_entry (as : List ℕ) : ∑ i, entry as i = as.sum := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum List.ofFn_getElem

private theorem selected_compl (as : List ℕ) (f : Fin as.length → Bool) :
    selected as f + selected as (fun i => !f i) = as.sum := by
  unfold selected
  rw [← Finset.sum_add_distrib, ← total_entry]
  exact Finset.sum_congr rfl fun i _ => by cases h : f i <;> simp [h]

private theorem late_sum {M t : ℕ} {as : List ℕ}
    (late : Job (instanceOf M t as) → Prop) [DecidablePred late]
    (f : Fin as.length → Bool)
    (hm : ∀ i, ¬late (slot M t as (i, false)))
    (hf : ∀ i, f i = true → ¬late (slot M t as (i, true))) :
    (∑ j ∈ Finset.univ.filter late, weight (instanceOf M t as) j) ≤
      selected as (fun i => !f i) := by
  rw [Finset.sum_filter]
  rw [← (slot M t as).sum_comp (fun j =>
    if late j then weight (instanceOf M t as) j else 0), Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  rw [Fintype.sum_bool]
  cases h : f i
  · by_cases hl : late (slot M t as (i, true)) <;> simp [h, hm i, hl, weight_at]
  · simp [h, hm i, hf i h]

private theorem late_sum_eq {M t : ℕ} {as : List ℕ}
    (late : Job (instanceOf M t as) → Prop) [DecidablePred late]
    (f : Fin as.length → Bool)
    (hm : ∀ i, ¬late (slot M t as (i, false)))
    (hf : ∀ i, f i = true ↔ ¬late (slot M t as (i, true))) :
    (∑ j ∈ Finset.univ.filter late, weight (instanceOf M t as) j) =
      selected as (fun i => !f i) := by
  rw [Finset.sum_filter]
  rw [← (slot M t as).sum_comp (fun j =>
    if late j then weight (instanceOf M t as) j else 0), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  cases h : f i
  · have hl : late (slot M t as (i, true)) := by
      by_contra hn
      have := (hf i).mpr hn
      simp [h] at this
    simp [hl, h, hm i, weight_at]
  · simp [h, hm i, (hf i).mp h]

private def elapsed (M : ℕ) (as : List ℕ) (f : Fin as.length → Bool) (k : ℕ) : ℕ :=
  baseline M k + ∑ i ∈ Finset.univ.filter (fun i : Fin as.length => i.val < k),
    (if f i then entry as i else 0)

private theorem elapsed_succ (M : ℕ) (as : List ℕ) (f : Fin as.length → Bool) (i : Fin as.length) :
    elapsed M as f (i.val + 1) =
      elapsed M as f i.val + (duration M i + if f i then entry as i else 0) := by
  have h : Finset.univ.filter (fun j : Fin as.length => j.val < i.val + 1) =
      insert i (Finset.univ.filter (fun j : Fin as.length => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [← Fin.val_inj (a := j) (b := i)]
    omega
  have hmem : i ∉ Finset.univ.filter (fun j : Fin as.length => j.val < i.val) := by simp
  simp only [elapsed, baseline_succ, h, Finset.sum_insert hmem]
  omega

private theorem elapsed_mono (M : ℕ) (as : List ℕ) (f : Fin as.length → Bool) :
    Monotone (elapsed M as f) := by
  intro i j h
  apply Nat.add_le_add
  · exact Finset.sum_le_sum_of_subset (Finset.range_mono h)
  · exact Finset.sum_le_sum_of_subset (by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      omega)

private theorem elapsed_final (M : ℕ) (as : List ℕ) (f : Fin as.length → Bool) :
    elapsed M as f as.length = baseline M as.length + selected as f := by
  simp [elapsed, selected]

private theorem feasible_instance {M t : ℕ} (as : List ℕ) (hM : t < M)
    (hsum : as.sum = 2 * t) :
    UnboundedParallelBatchingReleaseWeightedLateJobsFeasible (instanceOf M t as) ↔
      ∃ s : List ℕ, s.Sublist as ∧ s.sum = t := by
  rw [sublist_sum_iff]
  let e := slot M t as
  constructor
  · rintro ⟨B, S, hseq, _, hlate⟩
    let late (j : Job (instanceOf M t as)) :=
      dueDate (instanceOf M t as) j < completion (proc (instanceOf M t as)) B S j
    change (∑ j ∈ Finset.univ.filter late, weight (instanceOf M t as) j) ≤ t at hlate
    have hm (i : Fin as.length) : ¬ late (e (i, false)) := by
      intro h
      have hw := Finset.single_le_sum (f := weight (instanceOf M t as)) (fun _ _ => Nat.zero_le _)
        (a := e (i, false)) (s := Finset.univ.filter late) (by simpa using h)
      rw [weight_at] at hw
      change t + 1 ≤ _ at hw
      omega
    let f (i : Fin as.length) : Bool := decide (¬late (e (i, true)))
    have hcompl := selected_compl as f
    have hwt := late_sum_eq late f hm (fun i => by
      change decide (¬ late (slot M t as (i, true))) = true ↔ _
      simp)
    have hlow : t ≤ selected as f := by omega
    let r (i : Fin as.length) := e (i, f i)
    have hr (i : Fin as.length) :
        completion (proc (instanceOf M t as)) B S (r i) ≤ deadline M t i := by
      have hh : ¬ late (r i) := by
        cases hi : f i
        · simpa [r, hi] using hm i
        · change ¬ late (e (i, f i))
          rw [hi]
          exact of_decide_eq_true hi
      apply Nat.le_of_not_gt
      rw [← due_at M t as i (f i)]
      exact hh
    have hp (i : Fin as.length) :
        duration M i ≤ batchLength (proc (instanceOf M t as)) B (B (r i)) := by
      apply le_trans _ (own_length (proc (instanceOf M t as)) B (r i))
      change duration M i ≤ proc (instanceOf M t as) (slot M t as (i, f i))
      rw [proc_at]
      exact Nat.le_add_right _ _
    have hord (i j : Fin as.length) (h : i < j) : B (r i) < B (r j) := by
      have hh := deadline_lt hM (show i.val < j.val from h)
      rcases lt_trichotomy (B (r i)) (B (r j)) with hlt | heq | hgt
      · exact hlt
      · have hj := hp j
        rw [← heq] at hj
        have hi := hr i
        unfold completion at hi
        omega
      · have hj := hp j
        have hi := hr i
        have hji := hseq (r j) (r i) hgt
        unfold completion at hi
        omega
    have hstart (k : ℕ) (hk : k < as.length) : elapsed M as f k ≤ S (B (r ⟨k, hk⟩)) := by
      induction k with
      | zero => simp [elapsed, baseline]
      | succ k ih =>
        let j : Fin as.length := ⟨k, by omega⟩
        have hprev := ih j.isLt
        have hs := hseq (r j) (r ⟨k + 1, hk⟩) (hord j _ (by simp [j]))
        have hd := own_length (proc (instanceOf M t as)) B (r j)
        rw [proc_at] at hd
        have he := elapsed_succ M as f j
        change elapsed M as f (k + 1) =
          elapsed M as f k + (duration M j + if f j then entry as j else 0) at he
        rw [he]
        exact (Nat.add_le_add hprev hd).trans hs
    refine ⟨f, le_antisymm ?_ hlow⟩
    by_cases hn : as.length = 0
    · have he := List.eq_nil_of_length_eq_zero hn
      simp [he, selected]
    · let i : Fin as.length := ⟨as.length - 1, by omega⟩
      have hi : i.val + 1 = as.length := by dsimp [i]; omega
      have he := elapsed_succ M as f i
      rw [hi, elapsed_final] at he
      have hs := hstart i.val i.isLt
      change elapsed M as f i.val ≤ S (B (r i)) at hs
      have hd := own_length (proc (instanceOf M t as)) B (r i)
      rw [proc_at] at hd
      have hc := hr i
      unfold completion deadline at hc
      rw [hi] at hc
      omega
  · rintro ⟨f, hf⟩
    let B (j : Job (instanceOf M t as)) := let (i, b) := e.symm j
      if b && !f i then as.length else i.val
    let S := elapsed M as f
    have hB (i : Fin as.length) (b : Bool) :
        B (e (i, b)) = if b && !f i then as.length else i.val := by simp [B]
    have hlen (i : Fin as.length) :
        batchLength (proc (instanceOf M t as)) B i.val ≤
          duration M i + if f i then entry as i else 0 := by
      apply Finset.sup_le
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨⟨k, b⟩, rfl⟩ := e.surjective j
      rw [hB] at hj
      rw [proc_at]
      split at hj
      · exact (i.isLt.ne hj.symm).elim
      · have he : k = i := Fin.ext hj
        subst k
        cases b <;> simp_all
    have hC (i : Fin as.length) (b : Bool) (hb : b = true → f i = true) :
        completion (proc (instanceOf M t as)) B S (e (i, b)) ≤ S (i.val + 1) := by
      have hi : B (e (i, b)) = i.val := by
        rw [hB]
        cases b <;> simp_all
      rw [completion, hi]
      change _ ≤ elapsed M as f (i.val + 1)
      rw [elapsed_succ]
      exact Nat.add_le_add_left (hlen i) _
    have hD (i : Fin as.length) : S (i.val + 1) ≤ deadline M t i := by
      change baseline M (i.val + 1) + _ ≤ baseline M (i.val + 1) + t
      rw [← hf]
      exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) _
    refine ⟨B, S, ?_, fun j => by rw [release_at]; exact Nat.zero_le _, ?_⟩
    · intro j j' h
      obtain ⟨⟨i, b⟩, rfl⟩ := e.surjective j
      obtain ⟨⟨i', b'⟩, rfl⟩ := e.surjective j'
      have hb' : B (e (i', b')) ≤ as.length := by
        rw [hB]
        split <;> omega
      have hb : b = true → f i = true := by
        intro ht
        by_contra hn
        have hz : f i = false := Bool.eq_false_iff.mpr hn
        rw [hB, ht, hz] at h
        simp at h
        omega
      have he : B (e (i, b)) = i.val := by
        rw [hB]
        cases b <;> simp_all
      exact (hC i b hb).trans (elapsed_mono M as f (by omega))
    · let late (j : Job (instanceOf M t as)) :=
        dueDate (instanceOf M t as) j < completion (proc (instanceOf M t as)) B S j
      change (∑ j ∈ Finset.univ.filter late, weight (instanceOf M t as) j) ≤ t
      have hon (i : Fin as.length) (b : Bool) (hb : b = true → f i = true) :
          ¬ late (e (i, b)) := by
        apply Nat.not_lt.mpr
        change _ ≤ dueDate (instanceOf M t as) (slot M t as (i, b))
        rw [due_at]
        exact (hC i b hb).trans (hD i)
      have hw := late_sum late f (fun i => hon i false (by simp))
        (fun i hi => hon i true (fun _ => hi))
      have hc := selected_compl as f
      exact hw.trans (by omega)

/-! ## Polynomial-time encoding -/

open Computability Function
open Cslib.Complexity.FramedCNF (normalizeNat_eq_encode_decode length_normalizeNat_le)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool

private def numberFrames (as : List ℕ) : Bits :=
  as.flatMap fun a => delimit (encodeNat a)

private def frameJob (p d w : Bits) : Bits :=
  delimit (delimit p ++ delimit [] ++ delimit d ++ w)

private theorem frameJob_encode (p d w : ℕ) :
    frameJob (encodeNat p) (encodeNat d) (encodeNat w) =
      delimit (bitEncode (p, (0 : ℕ), d, w)) := by
  simp only [frameJob, List.append_assoc]
  rfl

-- The four fields carry the unread numbers, duration, deadline and mandatory weight.
-- The suffix holds the output job frames in their final order.
private def encoderState (r p d w out : Bits) : Bits :=
  delimit r ++ (delimit p ++ (delimit d ++ (delimit w ++ out)))

private def nextFrames (s : Bits) := firstFrame s
private def timeField (s : Bits) := firstFrame (afterFrame s)
private def dueField (s : Bits) := firstFrame (afterFrame (afterFrame s))
private def weightField (s : Bits) := firstFrame (afterFrame (afterFrame (afterFrame s)))
private def outputField (s : Bits) := afterFrame (afterFrame (afterFrame (afterFrame s)))

private def addBits (a b : Bits) : Bits := encodeNat (decodeNat a + decodeNat b)

private def encoderStep (s : Bits) : Bits :=
  let r := nextFrames s
  let p := timeField s
  let d := dueField s
  let w := weightField s
  let a := firstFrame r
  if r.isEmpty then s else
    encoderState (afterFrame r) (false :: p) (addBits d (false :: p)) w
      (outputField s ++ frameJob p d w ++ frameJob (addBits p a) d a)

private theorem polyFrameJob {p d w : Bits → Bits} (hp : IsPolyTime p) (hd : IsPolyTime d)
    (hw : IsPolyTime w) : IsPolyTime (fun s => frameJob (p s) (d s) (w s)) := by
  simpa [frameJob, Function.comp_def, List.append_assoc] using
    (polyPack hp (polyPack (polyConst []) (polyPack hd hw))).comp polyDelimit

private theorem polyEncoderStep : IsPolyTime encoderStep := by
  have hr : IsPolyTime nextFrames := polyFirstFrame
  have hp : IsPolyTime timeField := polyAfterFrame.comp polyFirstFrame
  have hd : IsPolyTime dueField := polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame)
  have hw : IsPolyTime weightField := polyAfterFrame.comp (polyAfterFrame.comp
    (polyAfterFrame.comp polyFirstFrame))
  have ho : IsPolyTime outputField := polyAfterFrame.comp (polyAfterFrame.comp
    (polyAfterFrame.comp polyAfterFrame))
  have hp' : IsPolyTime (fun s => false :: timeField s) := polyAppend (polyConst [false]) hp
  have ha := hr.comp polyFirstFrame
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩
  exact polyIte (hr.comp polyIsEmpty) hid (polyPack (hr.comp polyAfterFrame)
    (polyPack hp' (polyPack (polyEncodeAdd hd hp') (polyPack hw
      (polyAppend (polyAppend ho (polyFrameJob hp hd hw))
        (polyFrameJob (polyEncodeAdd hp ha) hd ha))))))

private theorem addBits_length {a b : Bits} {m : ℕ} (ha : a.length ≤ m) (hb : b.length ≤ m) :
    (addBits a b).length ≤ m + 2 := by
  have hv (x : Bits) (hx : x.length ≤ m) : decodeNat x < 2 ^ (m + 1) := by
    apply Nat.size_le.mp
    have h := length_normalizeNat_le x
    rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] at h
    omega
  rw [addBits, BinaryNatEncoding.length_encodeNat, Nat.size_le, pow_succ]
  have h₁ := hv a ha
  have h₂ := hv b hb
  omega

private def width (s : Bits) : ℕ :=
  max (nextFrames s).length (max (timeField s).length
    (max (dueField s).length (weightField s).length))

private theorem width_le {s : Bits} {n : ℕ} :
    width s ≤ n ↔ (nextFrames s).length ≤ n ∧ (timeField s).length ≤ n ∧
      (dueField s).length ≤ n ∧ (weightField s).length ≤ n := by
  simp only [width, max_le_iff]

private theorem firstFrame_length (s : Bits) : (firstFrame s).length ≤ s.length := by
  have := length_frames s
  omega

private theorem width_length (s : Bits) : width s ≤ s.length := by
  rw [width_le]
  exact ⟨firstFrame_length _, (firstFrame_length _).trans (length_afterFrame_le _),
    (firstFrame_length _).trans ((length_afterFrame_le _).trans (length_afterFrame_le _)),
    (firstFrame_length _).trans ((length_afterFrame_le _).trans
      ((length_afterFrame_le _).trans (length_afterFrame_le _)))⟩

private theorem encoderStep_bounds (s : Bits) :
    width (encoderStep s) ≤ width s + 3 ∧
      (encoderStep s).length ≤ s.length + 80 * (width s + 3) := by
  obtain ⟨hr, hp, hd, hw⟩ := width_le.mp (le_refl (width s))
  have ha := (firstFrame_length (nextFrames s)).trans hr
  have hp' : (false :: timeField s).length ≤ width s + 1 := by simp; omega
  have hd' := addBits_length (a := dueField s) (b := false :: timeField s)
    (m := width s + 1) (by omega) hp'
  have hpa := addBits_length hp ha
  have htail := (length_afterFrame_le (nextFrames s)).trans hr
  have hout : (outputField s).length ≤ s.length :=
    (length_afterFrame_le _).trans ((length_afterFrame_le _).trans
      ((length_afterFrame_le _).trans (length_afterFrame_le _)))
  dsimp only [encoderStep]
  split
  · omega
  · constructor
    · simp only [width_le, nextFrames, timeField, dueField, weightField, encoderState,
        firstFrame_delimit, afterFrame_delimit] at *
      omega
    · simp only [encoderState, frameJob, List.length_append, length_delimit, List.length_nil]
      omega

private theorem encoderIter_bounds (s : Bits) (i : ℕ) :
    width (encoderStep^[i] s) ≤ s.length + 3 * i ∧
      (encoderStep^[i] s).length ≤ s.length + 80 * i * (s.length + 3 * i + 3) := by
  induction i with
  | zero => simpa using width_length s
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hw, hl⟩ := encoderStep_bounds (encoderStep^[i] s)
    constructor
    · omega
    · calc
        _ ≤ s.length + 80 * i * (s.length + 3 * i + 3) +
            80 * (s.length + 3 * i + 3) := by omega
        _ = s.length + 80 * (i + 1) * (s.length + 3 * i + 3) := by ring
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

private def runEncoder (s : Bits) : Bits := encoderStep^[(bitEncode s).length + 1] s

open Turing TM2Composition TM2Iteration

-- The iteration machine can use a bound on all states reachable from the input.
-- Here the fields grow linearly and the accumulated output grows quadratically.
private theorem polyRunEncoder : IsPolyTime runEncoder := by
  obtain ⟨h⟩ := polyEncoderStep
  let L : Polynomial ℕ := 1200 * (Polynomial.X + 2) ^ 2
  let T : Polynomial ℕ := 4 * Polynomial.X + 2 +
    (Polynomial.X + 1) * (h.time.comp L + 4 * L + 3)
  refine ⟨{ tm := iterTM h.tm (glue h h)
            inputAlphabet := h.inputAlphabet
            outputAlphabet := h.outputAlphabet
            time := T
            outputsFun := fun s => Classical.choice ?_ }⟩
  let N := (bitEncode s).length
  have hn : (inp h s).length = N := by
    unfold inp
    exact List.length_map _
  have hL : ∀ i ≤ N + 1, (bitEncode (encoderStep^[i] s)).length ≤ L.eval N := by
    intro i hi
    have hs : s.length ≤ N := by
      change s.length ≤ (bitEncode s).length
      rw [length_bitEncode_bits]
      omega
    have h := (encoderIter_bounds s i).2
    have hb : 80 * i * (s.length + 3 * i + 3) ≤ 320 * (N + 2) ^ 2 := by
      calc
        _ ≤ (80 * (N + 2)) * (4 * (N + 2)) :=
          Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by ring
    have hN : N ≤ (N + 2) ^ 2 := by nlinarith
    simp only [L, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_ofNat, length_bitEncode_bits]
    omega
  let φ := glue h h
  obtain ⟨k, hk, hrun⟩ := run_loop h (L.eval N) N s (inp h s).reverse
    (by simpa using hn) hL
  have hpush := cnt_loop φ (inp h s) h.tm.initialState none (initList h.tm (inp h s)).stk [] []
    (initList_stk_self _)
  rw [update_initList_stk] at hpush
  have hpop := rst_loop φ ((inp h s).reverse ++ []) h.tm.initialState none
    (fun _ => []) ((inp h s).reverse ++ [])
  simp only [List.append_nil, List.reverse_reverse] at hpush hpop
  rw [update_nil_eq_initList] at hpop
  refine ⟨⟨⟨k + (2 * N + 1) + (2 * N + 1), ?_⟩, ?_⟩⟩
  · change (flip bind (iterTM h.tm φ).step)^[_]
      (some (initList (iterTM h.tm φ) (inp h s))) =
      some (haltList (iterTM h.tm φ) (out h (runEncoder s)))
    rw [initList_iterTM, haltList_iterTM]
    change (flip bind (TM2.step (prog h.tm φ)))^[_] _ = _
    erw [Function.iterate_add_apply (flip bind (TM2.step (prog h.tm φ))),
      Function.iterate_add_apply (flip bind (TM2.step (prog h.tm φ)))]
    rw [hn] at hpush
    simp only [List.length_reverse, hn] at hpop
    erw [hpush, hpop]
    exact hrun
  · change _ ≤ T.eval N
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega

private theorem jobs_cons (M t k a : ℕ) (as : List ℕ) :
    jobs M t k (a :: as) =
      row (duration M k) (deadline M t k) t a false ::
      row (duration M k) (deadline M t k) t a true :: jobs M t (k + 1) as := by
  unfold jobs
  simp only [List.length_cons, Nat.mul_succ]
  rw [List.ofFn_succ, List.ofFn_succ]
  norm_num [Fin.val_zero, Fin.val_succ]
  funext i
  have hd : (i.val + 1 + 1) / 2 = i.val / 2 + 1 := by omega
  have hm : (i.val + 1 + 1) % 2 = i.val % 2 := by omega
  have hstage : k + (i.val / 2 + 1) = k + 1 + i.val / 2 := by omega
  simp only [hd, hstage, congrArg (fun v : ℕ => decide (v = 1)) hm, List.getElem?_cons_succ]

private theorem duration_succ (M k : ℕ) : duration M (k + 1) = 2 * duration M k := by
  simp only [duration, pow_succ]
  ring

private theorem deadline_succ (M t k : ℕ) :
    deadline M t (k + 1) = deadline M t k + duration M (k + 1) := by
  simp only [deadline, baseline_succ M (k + 1)]
  omega

private def scheduledState (M t k : ℕ) (as : List ℕ) (out : Bits) : Bits :=
  encoderState (numberFrames as) (encodeNat (duration M k))
    (encodeNat (deadline M t k)) (encodeNat (t + 1)) out

private theorem step_scheduled {M : ℕ} (hM : 0 < M) (t k a : ℕ) (as : List ℕ) (out : Bits) :
    encoderStep (scheduledState M t k (a :: as) out) =
      scheduledState M t (k + 1) as (out ++ bitEncode
        [row (duration M k) (deadline M t k) t a false,
         row (duration M k) (deadline M t k) t a true]) := by
  have hp : 0 < duration M k := Nat.mul_pos hM (by positivity)
  simp only [encoderStep, scheduledState, encoderState, nextFrames, timeField, dueField,
    weightField, outputField, firstFrame_delimit, afterFrame_delimit, numberFrames,
    List.flatMap_cons]
  have hne : (delimit (encodeNat a) ++ as.flatMap fun a => delimit (encodeNat a)).isEmpty =
      false := by cases h : encodeNat a <;> rfl
  simp only [hne, Bool.false_eq_true, ite_false, ← Emit3.encodeNat_bit0 _ hp, addBits,
    decode_encodeNat, duration_succ, deadline_succ, frameJob_encode]
  simp [row, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.append_assoc]

private theorem encoder_correct {M : ℕ} (hM : 0 < M) (t k : ℕ) (as : List ℕ)
    (out : Bits) (i : ℕ) (hi : as.length ≤ i) :
    outputField (encoderStep^[i] (scheduledState M t k as out)) =
      out ++ bitEncode (jobs M t k as) := by
  induction as generalizing i k out with
  | nil =>
    have h : encoderStep (scheduledState M t k [] out) = scheduledState M t k [] out := by
      simp [encoderStep, scheduledState, nextFrames, encoderState, numberFrames]
    rw [Function.iterate_fixed h]
    simp [scheduledState, outputField, encoderState, jobs,
      Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
  | cons a as ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      rw [Function.iterate_succ_apply, step_scheduled hM, ih _ _ _ (by simpa using hi), jobs_cons]
      simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.append_assoc]

private def seed : Bits → Bits := scan (fun (_ : Unit) _ => ((), [false])) (fun _ => [true]) ()

private theorem seed_encode (t : ℕ) : seed (encodeNat t) = encodeNat (2 ^ t.size) := by
  rw [Emit3.encodeNat_two_pow, ← BinaryNatEncoding.length_encodeNat]
  induction encodeNat t with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, List.replicate_succ, List.cons_append]
    exact congrArg (false :: ·) ih

private def initEncoder (x : Bits) : Bits :=
  let t := firstFrame x
  let p := seed t
  encoderState (afterFrame x) p (addBits p t) (addBits t [true]) []

private theorem polyInitEncoder : IsPolyTime initEncoder := by
  have hp := polyFirstFrame.comp (show IsPolyTime seed from polyScan _ _ _)
  exact polyPack polyAfterFrame (polyPack hp (polyPack (polyEncodeAdd hp polyFirstFrame)
    (polyPack (polyEncodeAdd polyFirstFrame (polyConst [true])) (polyConst []))))

private def transcode (x : Bits) : Bits :=
  delimit (outputField (runEncoder (initEncoder x))) ++ firstFrame x

private theorem polyTranscode : IsPolyTime transcode :=
  polyPack (polyInitEncoder.comp (polyRunEncoder.comp
    (polyAfterFrame.comp (polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)))))
    polyFirstFrame

private theorem transcode_encode (as : List ℕ) (t : ℕ) :
    transcode (encodeSS as t) = bitEncode (instanceOf (2 ^ t.size) t as) := by
  have hd : deadline (2 ^ t.size) t 0 = 2 ^ t.size + t := by
    simp [deadline, baseline, duration]
  have hone : decodeNat [true] = 1 := rfl
  have he : initEncoder (encodeSS as t) = scheduledState (2 ^ t.size) t 0 as [] := by
    simp only [initEncoder, encodeSS, firstFrame_delimit, afterFrame_delimit, seed_encode,
      scheduledState, numberFrames, duration, pow_zero, mul_one, hd, addBits,
      decode_encodeNat, hone]
  have hh : as.length ≤ (bitEncode (scheduledState (2 ^ t.size) t 0 as [])).length + 1 := by
    have h := SSVerify.length_le_flatMap as
    simp only [scheduledState, encoderState, numberFrames, length_bitEncode_bits,
      List.length_append, length_delimit, List.length_nil]
    omega
  rw [transcode, runEncoder, he, encoder_correct (Nat.two_pow_pos _) _ _ _ _ _ hh]
  rw [List.nil_append, encodeSS, firstFrame_delimit]
  rfl

open Partition

private def reduceBatching (x : Bits) : Bits :=
  if (bitDecode (α := List ℕ) x).isSome then transcode (reduceToSubsetSum x) else []

private theorem polyReduceBatching : IsPolyTime reduceBatching :=
  polyIte (polyDecodable_list polyDecodable_nat id ⟨Turing.idComputableInPolyTime _⟩)
    (MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyTranscode) (polyConst [])

private theorem partition_to_batching :
    Cslib.Complexity.PolyManyOneRed partitionDec unboundedParallelBatchingWeightedLateJobsDec := by
  classical
  refine ⟨reduceBatching, polyReduceBatching, ?_⟩
  intro x
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    have hbad : bitDecode (α := Instance) [] = none := rfl
    simp [partitionDec, reduceBatching, hx, unboundedParallelBatchingWeightedLateJobsDec, hbad]
  | some as =>
    have hs : (as.map (· * 2)).sum = 2 * as.sum := by
      simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2
    have hM := Nat.lt_size_self as.sum
    rw [partitionDec, hx, reduceBatching, hx]
    simp only [Option.isSome_some, ↓reduceIte]
    rw [reduceToSubsetSum, hx, transcode_encode, unboundedParallelBatchingWeightedLateJobsDec,
      bitDecode_bitEncode]
    apply decide_eq_decide.mpr
    rw [and_iff_right (wellFormed_instance (Nat.two_pow_pos _) _), feasible_instance _ hM hs]
    exact feasible_iff_doubled_sublist as

/-- **SAT reduces to UNBOUNDED PARALLEL-BATCHING WEIGHTED NUMBER OF LATE JOBS
(`1|p-batch|Σw_iU_i`).** The reduction is polynomial-time and preserves the decision on every bit
string.

For the underlying NP-hardness result: Brucker et al. (1998); Brucker and Knust, class bat_p. -/
public theorem satDec_polyManyOneRed_unboundedParallelBatchingWeightedLateJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unboundedParallelBatchingWeightedLateJobsDec := by
  exact (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    partition_to_batching

end MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedLateJobs
