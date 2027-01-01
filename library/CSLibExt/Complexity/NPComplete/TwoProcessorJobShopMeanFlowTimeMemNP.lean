/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# TWO-PROCESSOR JOB-SHOP MEAN FLOW TIME belongs to NP

TWO-PROCESSOR JOB-SHOP MEAN FLOW TIME (`J2||ΣC_i`, the decision problem
`TwoProcessorJobShopMeanFlowTime.twoProcessorJobShopMeanFlowTimeDec`) belongs to
`Cslib.Complexity.NP`.

## Implementation notes

A certificate lists, for every job, the start times of its tasks in order. The check `check (i, T)`
runs on the decoded instance `i` and the decoded certificate `T`. It asks that `i` is well formed,
that the listed start times form a schedule, and that the ends of the last tasks of the jobs sum to
at most the bound of `i`. A start time that `T` leaves out counts as `0`, and the check ignores
start times that belong to no task, so it asks nothing about the shape of `T`.

A well-formed feasible instance whose encoding has `X` bits has an accepted certificate of at most
`X (2 X (2 X + 1) + 1)` bits. It lists the start times of a schedule whose completion times sum to
at most the bound, and each of these start times is at most the bound. Membership in NP follows from
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTime

open MetaMathlibExt BitstringEncoding
open JobShopScheduling (JobShopSchedulingInstance Task taskLength taskProcessor)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- For each job, the list of the start times of its tasks in order. -/
private abbrev Certificate := List (List ℕ)

/-- The length and the processor of the task at position `k` of job `j`, or `(0, 0)` when there is
none. -/
private def task (i : JobShopSchedulingInstance) (j k : ℕ) : ℕ × ℕ :=
  (i.2.1.getD j []).getD k (0, 0)

/-- The start time that `T` lists for the task at position `k` of job `j`, or `0` when there is
none. -/
private def start (T : Certificate) (j k : ℕ) : ℕ := (T.getD j []).getD k 0

/-- The time at which the task of `z.1` at position `k` of job `j` ends when it starts at the time
that `z.2` lists. -/
private def finish (z : JobShopSchedulingInstance × Certificate) (j k : ℕ) : ℕ :=
  start z.2 j k + (task z.1 j k).1

/-- The check of a certificate `z.2` against a decoded instance `z.1`. It asks that `z.1` has two
processors, a positive bound and no empty job, that the ends of the last tasks of the jobs sum to at
most the bound, and that every task runs on processor `1` or `2`. For every two tasks it asks that,
if they are different and run on the same processor, they start at different times and the one that
starts first ends by the start of the other, and that, if the second comes right after the first in
their job, they run on different processors and the first ends by the start of the second. -/
private def check (z : JobShopSchedulingInstance × Certificate) : Bool :=
  decide (z.1.1 = 2) && decide (0 < z.1.2.2) && z.1.2.1.all (fun job => !job.isEmpty) &&
    decide (((List.range z.1.2.1.length).map fun j =>
      finish z j ((z.1.2.1.getD j []).length - 1)).sum ≤ z.1.2.2) &&
    (List.range z.1.2.1.length).all fun j => (List.range (z.1.2.1.getD j []).length).all fun k =>
      decide (1 ≤ (task z.1 j k).2) && decide ((task z.1 j k).2 ≤ 2) &&
        (List.range z.1.2.1.length).all fun j' =>
          (List.range (z.1.2.1.getD j' []).length).all fun k' =>
            (!decide ((task z.1 j k).2 = (task z.1 j' k').2) || (decide (j = j' ∧ k = k') ||
              !decide (start z.2 j k = start z.2 j' k') &&
                (!decide (start z.2 j' k' < start z.2 j k) ||
                  decide (finish z j' k' ≤ start z.2 j k)))) &&
            (!decide (j = j' ∧ k + 1 = k') ||
              !decide ((task z.1 j k).2 = (task z.1 j' k').2) &&
                decide (finish z j k ≤ start z.2 j' k'))

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check finish task start
  fun_prop

/-- The end of a task `t` is the start time that `T` lists for `t` plus the length of `t`. -/
private theorem finish_task {i : JobShopSchedulingInstance} (T : Certificate) (t : Task i) :
    finish (i, T) t.1 t.2 = start T t.1 t.2 + taskLength i t := by
  simp [finish, task, taskLength]

/-- The check of `T` against `i` passes exactly when its conditions hold for the tasks of `i`. -/
private theorem check_iff {i : JobShopSchedulingInstance} {T : Certificate} :
    check (i, T) = true ↔ i.1 = 2 ∧ 0 < i.2.2 ∧ (∀ job ∈ i.2.1, job ≠ []) ∧
      ∑ j : Fin i.2.1.length, finish (i, T) j ((i.2.1.get j).length - 1) ≤ i.2.2 ∧
      ∀ t : Task i, (1 ≤ taskProcessor i t ∧ taskProcessor i t ≤ 2) ∧ ∀ t' : Task i,
        (taskProcessor i t = taskProcessor i t' → t = t' ∨
          start T t.1 t.2 ≠ start T t'.1 t'.2 ∧ (start T t'.1 t'.2 < start T t.1 t.2 →
            start T t'.1 t'.2 + taskLength i t' ≤ start T t.1 t.2)) ∧
        (t.1 = t'.1 ∧ t.2.1 + 1 = t'.2 → taskProcessor i t ≠ taskProcessor i t' ∧
          start T t.1 t.2 + taskLength i t ≤ start T t'.1 t'.2) := by
  have hj (j : Fin i.2.1.length) : i.2.1.get j = i.2.1.getD j [] := by simp
  have ht (t t' : Task i) : t = t' ↔ t.1.1 = t'.1.1 ∧ t.2.1 = t'.2.1 :=
    ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => Sigma.ext (Fin.ext h.1)
      ((Fin.heq_ext_iff (by rw [Fin.ext h.1])).2 h.2)⟩
  have hp (t : Task i) : taskProcessor i t = (task i t.1 t.2).2 := by simp [task, taskProcessor]
  have hs (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ j : Fin n, f j :=
    (Fin.sum_univ_eq_sum_range f n).symm
  simp only [check, hs, ← finish_task, hp, ht, hj, Sigma.forall, Fin.forall_iff, Fin.mk.injEq,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.all_eq_true,
    List.mem_range, decide_eq_true_eq, and_assoc, ← imp_iff_not_or, ne_eq, List.isEmpty_iff]

/-- **Soundness.** An instance with an accepted certificate is well formed and feasible. -/
private theorem check_sound {i : JobShopSchedulingInstance} {T : Certificate}
    (h : check (i, T) = true) : WellFormed i ∧ TwoProcessorJobShopMeanFlowTimeFeasible i := by
  obtain ⟨hm, hK, hne, hsum, ht⟩ := check_iff.1 h
  refine ⟨⟨⟨by omega, hne, fun job hj t htj => ?_, fun job hj => ?_, hK⟩, hm⟩,
    fun t => start T t.1 t.2, fun t t' hp he => ?_, fun t t' hp hlt => ?_, fun j k k' hk => ?_,
    _, fun j k hk => ?_, hsum⟩
  · obtain ⟨j, rfl⟩ := List.get_of_mem hj
    obtain ⟨k, rfl⟩ := List.get_of_mem htj
    exact hm ▸ (ht ⟨j, k⟩).1
  · obtain ⟨j, rfl⟩ := List.get_of_mem hj
    exact List.isChain_iff_getElem.2 fun k hk =>
      (((ht ⟨j, ⟨k, by omega⟩⟩).2 ⟨j, ⟨k + 1, hk⟩⟩).2 ⟨rfl, rfl⟩).1
  · exact (((ht t).2 t').1 hp).resolve_right fun h => h.1 he
  · exact (((ht t).2 t').1 hp).elim (fun h => absurd hlt (h ▸ lt_irrefl _)) fun h => h.2 hlt
  · exact (((ht ⟨j, k⟩).2 ⟨j, k'⟩).2 ⟨rfl, hk.symm⟩).2
  · exact Nat.eq_sub_of_add_eq hk ▸ finish_task T ⟨j, k⟩

/-- **Completeness.** A well-formed feasible instance has an accepted certificate whose encoding has
at most `X (2 X (2 X + 1) + 1)` bits, where `X` is the length of the encoding of the instance. -/
private theorem check_complete {i : JobShopSchedulingInstance} (hw : WellFormed i)
    (hf : TwoProcessorJobShopMeanFlowTimeFeasible i) : ∃ T, check (i, T) = true ∧
      (bitEncode T).length ≤ (bitEncode i).length *
        (2 * ((bitEncode i).length * (2 * (bitEncode i).length + 1)) + 1) := by
  obtain ⟨σ, hinj, hsep, hch, C, hC, hsum⟩ := hf
  obtain ⟨⟨-, hne, hp, hpc, hK⟩, hm⟩ := hw
  let T : Certificate := List.ofFn fun j => List.ofFn fun k => σ ⟨j, k⟩
  have hT (t : Task i) : start T t.1 t.2 = σ t := by simp [start, T]
  have hlast (j : Fin i.2.1.length) : (i.2.1.get j).length - 1 < (i.2.1.get j).length :=
    Nat.sub_one_lt (List.length_pos_iff.2 (hne _ (List.get_mem _ j))).ne'
  -- A task starts no later than the last task of its job, hence no later than the bound.
  have hσ : ∀ t : Task i, σ t ≤ i.2.2 := by
    rintro ⟨j, k⟩
    have h : ∀ m, k.1 ≤ m → ∀ hm : m < (i.2.1.get j).length, σ ⟨j, k⟩ ≤ σ ⟨j, m, hm⟩ :=
      Nat.le_induction (fun _ => le_rfl) fun m _ ih hm => (ih (Nat.lt_of_succ_lt hm)).trans
        ((Nat.le_add_right _ _).trans (hch j ⟨m, _⟩ ⟨m + 1, hm⟩ rfl))
    have h₁ := h _ (Nat.le_sub_one_of_lt k.2) (hlast j)
    have h₂ := hC j ⟨_, hlast j⟩ (Nat.sub_add_cancel (Nat.zero_lt_of_lt k.2))
    have h₃ := Finset.single_le_sum (fun j _ => Nat.zero_le (C j)) (Finset.mem_univ j)
    omega
  refine ⟨T, check_iff.2 ⟨hm, hK, hne, ?_, fun t => ⟨?_, fun t' => ⟨fun h => ?_, ?_⟩⟩⟩, ?_⟩
  · refine (Finset.sum_congr rfl fun j _ => ?_).trans_le hsum
    rw [hC j ⟨_, hlast j⟩ (Nat.sub_add_cancel (Nat.zero_lt_of_lt (hlast j)))]
    exact (finish_task T ⟨j, _, hlast j⟩).trans (congrArg (· + _) (hT _))
  · exact hm ▸ hp _ (List.get_mem _ _) _ (List.get_mem _ _)
  · rw [hT, hT]
    exact or_iff_not_imp_left.2 fun ht => ⟨fun he => ht (hinj t t' h he), hsep t t' h⟩
  · obtain ⟨j, k⟩ := t
    obtain ⟨j', k', hk'⟩ := t'
    rintro ⟨rfl : j = j', rfl : k.1 + 1 = k'⟩
    rw [hT, hT]
    exact ⟨List.isChain_iff_getElem.1 (hpc _ (List.get_mem _ j)) _ _, hch j k _ rfl⟩
  · have hB := (PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i)
    have hJ := (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)
    have hl {α : Type} [BitstringEncoding α] {n B : ℕ} (f : Fin n → α)
        (h : n ≤ (bitEncode i).length) (hf : ∀ j, (bitEncode (f j)).length ≤ B) :
        (bitEncode (List.ofFn f)).length ≤ (bitEncode i).length * (2 * B + 1) :=
      (PolyRaw.length_encode_list_le _ B (by simpa using hf)).trans
        (Nat.mul_le_mul_right _ (by simpa using h))
    exact hl _ ((PolyRaw.length_le_encode_list _).trans hJ) fun j =>
      hl _ ((PolyRaw.length_le_encode_list _).trans
        ((PolyRaw.length_encode_mem_le (List.get_mem _ j)).trans hJ)) fun k =>
          (PolyRaw.length_encode_nat_mono (hσ ⟨j, k⟩)).trans hB

/-- **TWO-PROCESSOR JOB-SHOP MEAN FLOW TIME (`J2||ΣC_i`) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorJobShopMeanFlowTime_mem_NP :
    twoProcessorJobShopMeanFlowTimeDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list (polyCanonical_prod cn cn))) cn))
    (polyDecodable_prod dn (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod dn dn))) dn))
    (polyCanonical_list (polyCanonical_list cn)) (polyDecodable_list (polyDecodable_list dn))
    (P := fun i => WellFormed i ∧ TwoProcessorJobShopMeanFlowTimeFeasible i)
    (fun x => ?_) polyRaw_check (fun i T => check_sound)
    (Polynomial.X * (2 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1))
    fun i h => by simpa using check_complete h.1 h.2
  unfold twoProcessorJobShopMeanFlowTimeDec
  cases bitDecode (α := JobShopSchedulingInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTime
