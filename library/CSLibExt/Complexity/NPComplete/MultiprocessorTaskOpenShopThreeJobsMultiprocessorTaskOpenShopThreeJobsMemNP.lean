/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeJobsDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Enum

/-!
# Multiprocessor-task open shop with three jobs belongs to NP

`multiprocessorTaskOpenShopThreeJobs_mem_NP` uses a table of start times, with one row per job and
one entry per task. The verifier checks that the decoded instance is well formed, that every task
completes by the deadline, and that two different tasks of positive length do not overlap when they
share a machine or belong to the same job.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeJobs

section Helpers

open BitstringEncoding
open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength eligible MPMWellFormed)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Certificate := List (List ℕ)

-- The start time that the table gives to the task at position `p.2` of job `p.1`, or `0` when the
-- table has no such entry.
private def start (c : Certificate) (p : ℕ × ℕ) : ℕ := (c.getD p.1 []).getD p.2 0

-- The tasks `(p, μ)` of all jobs, each paired with its job and its position in that job.
private def tasks (jobs : List (List (ℕ × List ℕ))) : List ((ℕ × ℕ) × ℕ × List ℕ) :=
  jobs.zipIdx.flatMap fun x => x.1.zipIdx.map fun y => ((x.2, y.2), y.1)

private theorem forall_tasks {i : MPMJobShopInstance} {Q : (ℕ × ℕ) × ℕ × List ℕ → Prop} :
    (∀ a ∈ tasks i.2.1, Q a) ↔
      ∀ t : Operation i, Q ((t.1.val, t.2.val), opLength i t, eligible i t) := by
  simp only [tasks, List.forall_mem_flatMap, List.forall_mem_map, List.forall_mem_zipIdx']
  exact ⟨fun h t => h _ t.1.isLt _ t.2.isLt, fun h j hj k hk => h ⟨⟨j, hj⟩, ⟨k, hk⟩⟩⟩

-- The instance is well formed, every task completes by the deadline, and any two different tasks
-- of positive length that share a machine or belong to the same job do not overlap.
private def check (z : MPMJobShopInstance × Certificate) : Bool :=
  decide (z.1.2.1.length = 3) &&
    (z.1.2.1.all fun job => !job.isEmpty && job.all fun t =>
      !t.2.isEmpty && t.2.all fun a => decide (1 ≤ a) && decide (a ≤ z.1.1)) &&
    (tasks z.1.2.1).all fun a => decide (start z.2 a.1 + a.2.1 ≤ z.1.2.2) &&
      (tasks z.1.2.1).all fun b => decide (a.1 = b.1) ||
        !((a.2.2.any fun M => decide (M ∈ b.2.2)) || decide (a.1.1 = b.1.1)) ||
        decide (a.2.1 = 0) || decide (b.2.1 = 0) ||
        decide (start z.2 a.1 + a.2.1 ≤ start z.2 b.1) ||
        decide (start z.2 b.1 + b.2.1 ≤ start z.2 a.1)

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw check := by
  unfold check tasks start
  fun_prop

private theorem check_iff {i : MPMJobShopInstance} {c : Certificate} :
    check (i, c) = true ↔ WellFormed i ∧
      IsMPTOpenShopSchedule i (fun t => start c (t.1.val, t.2.val)) ∧
        ∀ t : Operation i, start c (t.1.val, t.2.val) + opLength i t ≤ i.2.2 := by
  have hself (t u : Operation i) : (t.1.val, t.2.val) = (u.1.val, u.2.val) ↔ t = u := by
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    obtain ⟨j, k⟩ := t
    obtain ⟨j', k'⟩ := u
    simp only [Prod.mk.injEq, Fin.val_inj] at h
    obtain ⟨rfl, h⟩ := h
    rw [Fin.ext h]
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, forall_tasks,
    Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true, Fin.val_inj, hself,
    List.isEmpty_iff, WellFormed, MPMWellFormed, IsMPTOpenShopSchedule, Nat.pos_iff_ne_zero, ne_eq,
    or_assoc]
  simp only [or_iff_not_imp_left, not_not, imp_and, forall_and]
  tauto

private theorem start_ofFn {i : MPMJobShopInstance} (σ : Operation i → ℕ) (t : Operation i) :
    start (List.ofFn fun j => List.ofFn fun k => σ ⟨j, k⟩) (t.1.val, t.2.val) = σ t := by
  simp [start]

private theorem membership : multiprocessorTaskOpenShopThreeJobsDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ MultiprocessorTaskOpenShopThreeJobsFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list (polyCanonical_prod cn cl))) cn))
    (polyDecodable_prod dn (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod dn dl))) dn))
    (polyCanonical_list cl) (polyDecodable_list dl) (fun x => ?_) polyRaw_check
    (fun i c h => ?_) (3 * (2 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1)) ?_
  · unfold multiprocessorTaskOpenShopThreeJobsDec
    cases bitDecode (α := MPMJobShopInstance) x <;> simp
  · obtain ⟨hw, hs, hd⟩ := check_iff.mp h
    exact ⟨hw, _, hs, hd⟩
  · rintro i ⟨hw, σ, hs, hd⟩
    refine ⟨List.ofFn fun j => List.ofFn fun k => σ ⟨j, k⟩, ?_, ?_⟩
    · simpa only [check_iff, start_ofFn] using ⟨hw, hs, hd⟩
    · have hrow : ∀ row ∈ i.2.1, row.length ≤ (bitEncode i).length := fun row hr =>
        (PolyRaw.length_le_encode_list row).trans <| (PolyRaw.length_encode_mem_le hr).trans <|
          (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)
      have hstart (t : Operation i) : (bitEncode (σ t)).length ≤ (bitEncode i).length :=
        (PolyRaw.length_encode_nat_mono ((Nat.le_add_right _ _).trans (hd t))).trans <|
          (PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i)
      refine (PolyRaw.length_encode_list_le _
        ((bitEncode i).length * (2 * (bitEncode i).length + 1)) ?_).trans ?_
      · refine List.forall_mem_ofFn_iff.mpr fun j => (PolyRaw.length_encode_list_le _ _
          (List.forall_mem_ofFn_iff.mpr fun k => hstart ⟨j, k⟩)).trans ?_
        rw [List.length_ofFn]
        exact Nat.mul_le_mul_right _ (hrow _ (List.get_mem _ _))
      · simp [hw.2]

end Helpers

/-- **MULTIPROCESSOR-TASK OPEN SHOP OMPT|n=3|Cmax belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopThreeJobs_mem_NP :
    multiprocessorTaskOpenShopThreeJobsDec ∈ Cslib.Complexity.NP := by
  exact membership

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeJobs
