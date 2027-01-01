/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShopCompletionTimeDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Three-processor unit-time no-wait job shop with a total completion bound is in NP

Without waits and with unit lengths, the start time `s` of a job fixes its schedule: its task at
position `k` starts at `s + k`, and a job with `n` tasks completes at `s + n`. A certificate
therefore lists one start time per job. The check runs on the decoded instance and the decoded
certificate; a start time that the certificate leaves out counts as `0`, and further entries are
ignored.

A well-formed feasible instance whose encoding has `X` bits has an accepted certificate of at most
`X (2 X + 1)` bits. It lists the start times of the jobs in a schedule whose completion times sum to
at most the bound, so each of them is at most the bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShopCompletionTime

open JobShopScheduling (JobShopSchedulingInstance Task taskProcessor taskLength)
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The processor of the task at position `k` of job `j` of `i`, or `0` when there is none. -/
private def processor (i : JobShopSchedulingInstance) (j k : ℕ) : ℕ :=
  ((i.2.1.getD j []).getD k (0, 0)).2

/-- The check of a list `z.2` of start times, one for each job, against a decoded instance `z.1`. It
asks that `z.1` has three processors, a positive bound, and only nonempty jobs of tasks of length
`1` on processors `1` to `3`, and that the start times plus the numbers of tasks of the jobs sum to
at most the bound. For every two tasks on the same processor it asks that the second does not come
right after the first in one job, and that the tasks belong to the same job or start at different
times, where the task at position `k` of a job starts `k` after the job. A start time that `z.2`
leaves out counts as `0`. -/
private def check (z : JobShopSchedulingInstance × List ℕ) : Bool :=
  decide (z.1.1 = 3) && decide (0 < z.1.2.2) &&
    z.1.2.1.all (fun job => !job.isEmpty &&
      job.all fun t => decide (t.1 = 1) && decide (1 ≤ t.2) && decide (t.2 ≤ 3)) &&
    decide (((List.range z.1.2.1.length).map fun j =>
      z.2.getD j 0 + (z.1.2.1.getD j []).length).sum ≤ z.1.2.2) &&
    (List.range z.1.2.1.length).all fun j => (List.range (z.1.2.1.getD j []).length).all fun k =>
      (List.range z.1.2.1.length).all fun j' =>
        (List.range (z.1.2.1.getD j' []).length).all fun k' =>
          !decide (processor z.1 j k = processor z.1 j' k') ||
            !decide (j = j' ∧ k + 1 = k') &&
              (decide (j = j') || !decide (z.2.getD j 0 + k = z.2.getD j' 0 + k'))

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check processor
  fun_prop

/-- The check of `s` against `i` passes exactly when its conditions hold for the jobs and tasks of
`i`. -/
private theorem check_iff {i : JobShopSchedulingInstance} {s : List ℕ} :
    check (i, s) = true ↔ i.1 = 3 ∧ 0 < i.2.2 ∧
      (∀ job ∈ i.2.1, job ≠ [] ∧ ∀ t ∈ job, t.1 = 1 ∧ 1 ≤ t.2 ∧ t.2 ≤ 3) ∧
      ∑ j : Fin i.2.1.length, (s.getD j 0 + (i.2.1.get j).length) ≤ i.2.2 ∧
      ∀ t t' : Task i, taskProcessor i t = taskProcessor i t' →
        ¬(t.1 = t'.1 ∧ t.2.1 + 1 = t'.2) ∧
          (t.1 = t'.1 ∨ s.getD t.1 0 + t.2 ≠ s.getD t'.1 0 + t'.2) := by
  have hj (j : Fin i.2.1.length) : i.2.1.get j = i.2.1.getD j [] := by simp
  have hp (t : Task i) : taskProcessor i t = processor i t.1 t.2 := by
    simp [processor, taskProcessor]
  have hs (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ j : Fin n, f j :=
    (Fin.sum_univ_eq_sum_range f n).symm
  simp only [check, hs, hp, hj, Sigma.forall, Fin.forall_iff, Fin.mk.injEq, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, and_assoc, ← imp_iff_not_or, ne_eq, List.isEmpty_iff]

/-- **Soundness.** An instance with an accepted certificate is well formed and feasible. -/
private theorem check_sound {i : JobShopSchedulingInstance} {s : List ℕ}
    (h : check (i, s) = true) :
    WellFormed i ∧ ThreeProcessorUnitNoWaitJobShopCompletionTimeFeasible i := by
  obtain ⟨hm, hK, hjobs, hsum, ht⟩ := check_iff.1 h
  have hone (t : Task i) : taskLength i t = 1 :=
    ((hjobs _ (List.get_mem _ _)).2 _ (List.get_mem _ _)).1
  refine ⟨⟨⟨by omega, fun job hj => (hjobs job hj).1,
    fun job hj t htj => hm ▸ ((hjobs job hj).2 t htj).2, fun job hj => ?_, hK⟩, hm,
    fun job hj t htj => ((hjobs job hj).2 t htj).1⟩,
    fun t => s.getD t.1 0 + t.2, fun t t' hp he => ?_, fun t t' _ hlt => (hone t').symm ▸ hlt,
    fun j k k' hk => ?_, _, fun j k hk => ?_, hsum⟩
  · obtain ⟨j, rfl⟩ := List.get_of_mem hj
    exact List.isChain_iff_getElem.2 fun k hk hp =>
      (ht ⟨j, ⟨k, by omega⟩⟩ ⟨j, ⟨k + 1, hk⟩⟩ hp).1 ⟨rfl, rfl⟩
  · have hj := (ht t t' hp).2.resolve_right fun h => h he
    obtain ⟨j, k⟩ := t
    obtain ⟨j', k'⟩ := t'
    obtain rfl : j = j' := hj
    exact congrArg (Sigma.mk j) (Fin.ext (Nat.add_left_cancel he))
  all_goals
    rw [hone]
    dsimp only
    omega

/-- **Completeness.** A well-formed feasible instance whose encoding has `X` bits has an accepted
certificate whose encoding has at most `X (2 X + 1)` bits. -/
private theorem check_complete {i : JobShopSchedulingInstance} (hw : WellFormed i)
    (hf : ThreeProcessorUnitNoWaitJobShopCompletionTimeFeasible i) : ∃ s, check (i, s) = true ∧
      (bitEncode s).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨⟨-, hne, hp, hpc, hK⟩, hm, hu⟩ := hw
  obtain ⟨σ, hinj, -, hstep, C, hC, hsum⟩ := hf
  have hone (t : Task i) : taskLength i t = 1 :=
    hu _ (List.get_mem _ _) _ (List.get_mem _ _)
  have hpos (j : Fin i.2.1.length) : 0 < (i.2.1.get j).length :=
    List.length_pos_iff.2 (hne _ (List.get_mem _ j))
  let s : List ℕ := List.ofFn fun j => σ ⟨j, 0, hpos j⟩
  have hs (j : Fin i.2.1.length) : s.getD j 0 = σ ⟨j, 0, hpos j⟩ := by simp [s]
  have hσ : ∀ t : Task i, s.getD t.1 0 + t.2 = σ t := by
    rintro ⟨j, k, hk⟩
    induction k with
    | zero => exact hs j
    | succ k ih =>
      rw [hstep j ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl, hone, ← ih (by omega)]
      rfl
  have hend (j : Fin i.2.1.length) : s.getD j 0 + (i.2.1.get j).length = C j := by
    have h := Nat.sub_add_cancel (hpos j)
    rw [hC j ⟨_, Nat.sub_one_lt (hpos j).ne'⟩ h, hone, ← hσ, Nat.add_assoc, h]
  have hsum' : ∑ j : Fin i.2.1.length, (s.getD j 0 + (i.2.1.get j).length) ≤ i.2.2 :=
    (Finset.sum_congr rfl fun j _ => hend j).trans_le hsum
  refine ⟨s, check_iff.2 ⟨hm, hK, fun job hj => ⟨hne job hj, fun t ht =>
    ⟨hu job hj t ht, hm ▸ hp job hj t ht⟩⟩, hsum', fun t t' h => ⟨?_, ?_⟩⟩, ?_⟩
  · obtain ⟨j, k⟩ := t
    obtain ⟨j', k', hk'⟩ := t'
    rintro ⟨rfl : j = j', rfl : k.1 + 1 = k'⟩
    exact List.isChain_iff_getElem.1 (hpc _ (List.get_mem _ j)) _ _ h
  · rw [hσ, hσ]
    exact or_iff_not_imp_right.2 fun he => congrArg Sigma.fst (hinj t t' h (not_not.1 he))
  · have hJ := (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)
    have hB := (PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i)
    refine (PolyRaw.length_encode_list_le s _ (List.forall_mem_ofFn_iff.2 fun j =>
      (PolyRaw.length_encode_nat_mono ?_).trans hB)).trans (Nat.mul_le_mul_right _ ?_)
    · have h := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hsum'
      rw [hs] at h
      omega
    · simpa [s] using (PolyRaw.length_le_encode_list i.2.1).trans hJ

/-- **THREE-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP TOTAL COMPLETION TIME belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem threeProcessorUnitNoWaitJobShopCompletionTime_mem_NP :
    threeProcessorUnitNoWaitJobShopCompletionTimeDec ∈ Cslib.Complexity.NP := by
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod c (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list (polyCanonical_prod c c))) c))
    (polyDecodable_prod d (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod d d))) d))
    (polyCanonical_list c) (polyDecodable_list d)
    (P := fun i => WellFormed i ∧ ThreeProcessorUnitNoWaitJobShopCompletionTimeFeasible i)
    (fun x => ?_) polyRaw_check (fun _ _ => check_sound)
    (Polynomial.X * (2 * Polynomial.X + 1)) fun i h => by simpa using check_complete h.1 h.2
  unfold threeProcessorUnitNoWaitJobShopCompletionTimeDec
  cases bitDecode (α := JobShopSchedulingInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShopCompletionTime
