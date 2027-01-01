/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UniformMachinesWeightedLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Prod.Lex.Basic

/-!
# NP membership for uniform machines with a bound on the weight of late jobs

The witness gives a machine and a priority per job. The verifier sums processing times
on that machine up to the job's priority, then compares by cross multiplication. Ties
can only inflate this estimate, so no permutation test or rational witness is needed.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UniformMachinesWeightedLateJobs

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### Scheduling by priorities -/

open UniformMachinesReleaseMakespan (completion IsNonOverlapping)
open MultiprocessorSchedulingSpeedFactors (speed toMultiprocessorScheduling)

private abbrev Inst := UniformMachinesWeightedLateJobsInstance
private abbrev Job (i : Inst) := MultiprocessorScheduling.Task (toMultiprocessorScheduling i.1.1)
private abbrev Mach (i : Inst) := Fin i.1.1.2.1.length

private def units (i : Inst) (t : Job i) := i.1.1.1.get t

private def estimate (i : Inst) (μ : Job i → Mach i) (r : Job i → ℕ) (t : Job i) : ℚ :=
  ((∑ u ∈ Finset.univ.filter (fun u => μ u = μ t ∧ r u ≤ r t), i.1.1.1.get u : ℕ) : ℚ) /
    speed i.1.1 (μ t)

private def passes (i : Inst) (μ : Job i → Mach i) (r : Job i → ℕ) : Prop :=
  ∑ t ∈ Finset.univ.filter (fun t : Job i => (dueDate i t : ℚ) < estimate i μ r t),
    weight i t ≤ i.1.1.2.2

section Schedule

variable {m : ℕ} {i : Inst}

private theorem speedPos (hw : WellFormed m i) (k : Mach i) : 0 < speed i.1.1 k := by
  have h := hw.1.2.2.1 _ (List.get_mem i.1.1.2.1 k)
  exact div_pos (by exact_mod_cast h.1) (by exact_mod_cast h.2)

-- A job starts after all strictly earlier keys on the same machine. Its actual completion
-- is bounded by the estimate, which counts the whole group of tied keys.
private theorem scheduleOf (hw : WellFormed m i) (μ : Job i → Mach i) (r : Job i → ℕ)
    (hp : passes i μ r) : UniformMachinesWeightedLateJobsFeasible i := by
  let key (t : Job i) := toLex (r t, t)
  let prev (t : Job i) := Finset.univ.filter fun u => μ u = μ t ∧ key u < key t
  let work (A : Finset (Job i)) := ∑ u ∈ A, i.1.1.1.get u
  let S (t : Job i) := (work (prev t) : ℚ) / speed i.1.1 (μ t)
  have hc (t : Job i) : completion i.1.1 μ S t =
      (work (insert t (prev t)) : ℚ) / speed i.1.1 (μ t) := by
    have ht : t ∉ prev t := by simp [prev]
    change (work (prev t) : ℚ) / _ + (i.1.1.1.get t : ℚ) / _ = _
    rw [← add_div, add_comm, show work (insert t (prev t)) = i.1.1.1.get t + work (prev t)
      from Finset.sum_insert ht, Nat.cast_add]
  have before (t u : Job i) (he : μ t = μ u) (hlt : key t < key u) :
      completion i.1.1 μ S t ≤ S u := by
    rw [hc, he]
    apply div_le_div_of_nonneg_right _ (speedPos hw (μ u)).le
    apply Nat.cast_le.mpr
    apply Finset.sum_le_sum_of_subset
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hlt⟩
    · obtain ⟨h, h'⟩ := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans he, h'.trans hlt⟩
  refine ⟨μ, S, ?_, fun t => div_nonneg (Nat.cast_nonneg _) (speedPos hw _).le, ?_⟩
  · intro t u htu he
    have hn : key t ≠ key u := fun h => htu (congrArg (fun p => (ofLex p).2) h)
    exact (lt_or_gt_of_ne hn).imp (before t u he) (before u t he.symm)
  · refine le_trans (Finset.sum_le_sum_of_subset ?_) hp
    intro t ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.trans_le ?_⟩
    rw [hc]
    apply div_le_div_of_nonneg_right _ (speedPos hw _).le
    apply Nat.cast_le.mpr
    apply Finset.sum_le_sum_of_subset
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · simp
    · obtain ⟨h, h'⟩ := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, Prod.Lex.monotone_fst _ _ h'.le⟩

-- Peel off the last completion on a machine. Every remaining job must have finished
-- by its start, so even schedules with idle time dominate the back-to-back load.
private theorem fitsBy (hw : WellFormed m i) {μ : Job i → Mach i} {S : Job i → ℚ}
    (ho : IsNonOverlapping i.1.1 μ S) (hs : ∀ t, 0 ≤ S t) (k : Mach i)
    (A : Finset (Job i)) (D : ℚ) (hd : 0 ≤ D)
    (ha : ∀ t ∈ A, μ t = k ∧ completion i.1.1 μ S t ≤ D) :
    ((∑ t ∈ A, units i t : ℕ) : ℚ) / speed i.1.1 k ≤ D := by
  induction A using Finset.strongInductionOn generalizing D with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simpa using hd
    obtain ⟨t, ht, hmax⟩ := A.exists_max_image (completion i.1.1 μ S) hA
    obtain ⟨he, hD⟩ := ha t ht
    have hrem : ∀ u ∈ A.erase t, μ u = k ∧ completion i.1.1 μ S u ≤ S t := by
      intro u hu
      obtain ⟨hne, hu⟩ := Finset.mem_erase.mp hu
      have heu := (ha u hu).1
      refine ⟨heu, (ho u t hne (heu.trans he.symm)).resolve_right ?_⟩
      have hp : 0 < (i.1.1.1.get u : ℚ) := by
        exact_mod_cast hw.1.1 _ (List.get_mem i.1.1.1 u)
      have hlt : S u < completion i.1.1 μ S u :=
        lt_add_of_pos_right _ (div_pos hp (speedPos hw (μ u)))
      exact not_le.mpr (hlt.trans_le (hmax u hu))
    have h := ih _ (Finset.erase_ssubset ht) (S t) (hs t) hrem
    rw [← Finset.sum_erase_add _ _ ht, Nat.cast_add, add_div]
    apply le_trans _ hD
    unfold completion
    rw [he]
    exact add_le_add_left h _

private theorem prioritiesOf (hw : WellFormed m i)
    (hf : UniformMachinesWeightedLateJobsFeasible i) :
    ∃ (μ : Job i → Mach i) (r : Job i → ℕ), (∀ t, r t ≤ i.1.1.1.length) ∧ passes i μ r := by
  obtain ⟨μ, S, ho, hs, hcost⟩ := hf
  let C := completion i.1.1 μ S
  let completed (t : Job i) := Finset.univ.filter fun u => C u ≤ C t
  let r (t : Job i) := (completed t).card
  have ord (u t : Job i) (h : r u ≤ r t) : C u ≤ C t := by
    by_contra! hlt
    apply (not_lt.mpr h)
    apply Finset.card_lt_card
    refine ⟨Finset.monotone_filter_right _ (fun _ _ hv => hv.trans hlt.le), fun hsub => ?_⟩
    have hu : u ∈ completed u := by simp [completed]
    exact hlt.not_ge (Finset.mem_filter.mp (hsub hu)).2
  refine ⟨μ, r, fun t => ?_, le_trans (Finset.sum_le_sum_of_subset ?_) hcost⟩
  · exact (Finset.card_le_univ (completed t)).trans_eq (Fintype.card_fin _)
  · intro t ht
    have hC : 0 ≤ C t := add_nonneg (hs t) (div_nonneg (Nat.cast_nonneg _) (speedPos hw _).le)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.trans_le
      (fitsBy hw ho hs (μ t) _ (C t) hC ?_)⟩
    intro u hu
    obtain ⟨he, hr⟩ := (Finset.mem_filter.mp hu).2
    exact ⟨he, ord u t hr⟩

end Schedule

/-! ### Checking machine assignments and priorities -/

private abbrev Cert := List ℕ × List ℕ

-- Missing entries default to zero. For positive m, redirecting an out-of-range
-- machine to zero gives an assignment even for an incomplete table.
private def machine (m : ℕ) (w : Cert) (t : ℕ) : ℕ :=
  let k := w.1.getD t 0
  if k < m then k else 0

private def load (m : ℕ) (i : Inst) (w : Cert) (t : ℕ) : ℕ :=
  ((List.range i.1.1.1.length).map fun u =>
    if machine m w u = machine m w t ∧ w.2.getD u 0 ≤ w.2.getD t 0 then
      i.1.1.1.getD u 0 else 0).sum

private def cost (m : ℕ) (i : Inst) (w : Cert) : ℕ :=
  ((List.range i.1.1.1.length).map fun t =>
    let s := i.1.1.2.1.getD (machine m w t) (0, 0)
    if i.1.2.getD t 0 * s.1 < load m i w t * s.2 then i.2.getD t 0 else 0).sum

private def verify (m : ℕ) (p : Inst × Cert) : Bool :=
  @decide (WellFormed m p.1 ∧ cost m p.1 p.2 ≤ p.1.1.1.2.2) (by
    unfold WellFormed UniformMachinesReleaseMakespan.WellFormed
    infer_instance)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_verify (m : ℕ) : PolyRaw (verify m) := by
  unfold verify WellFormed UniformMachinesReleaseMakespan.WellFormed
  simp only [Bool.decide_and, List.decide_forall_mem]
  unfold cost load machine
  fun_prop

private theorem cost_spec {m : ℕ} {i : Inst} {w : Cert} (hw : WellFormed m i)
    {μ : Job i → Mach i} {r : Job i → ℕ}
    (hμ : ∀ t, machine m w t.val = (μ t).val) (hr : ∀ t, w.2.getD t.val 0 = r t) :
    cost m i w ≤ i.1.1.2.2 ↔ passes i μ r := by
  rw [cost, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range,
    passes, Finset.sum_filter]
  apply iff_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro (t : Job i) _
  have hload : load m i w t.val =
      ∑ u ∈ Finset.univ.filter (fun u : Job i => μ u = μ t ∧ r u ≤ r t), units i u := by
    rw [load, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro (u : Job i) _
    simp only [hμ u, hμ t, hr u, hr t, Fin.val_inj]
    exact if_congr Iff.rfl (List.getD_eq_getElem _ _ u.isLt) rfl
  have hs : i.1.1.2.1.getD (μ t).val (0, 0) = i.1.1.2.1.get (μ t) :=
    List.getD_eq_getElem _ _ (μ t).isLt
  have hpos : 0 < ((i.1.1.2.1.get (μ t)).1 : ℚ) := by
    exact_mod_cast (hw.1.2.2.1 _ (List.get_mem _ (μ t))).1
  simp only [hμ t, hs, hload, units, dueDate, weight, estimate, speed,
    div_div_eq_mul_div, lt_div_iff₀ hpos]
  apply if_congr _ rfl rfl
  exact_mod_cast Iff.rfl

private def certificate {i : Inst} (μ : Job i → Mach i) (r : Job i → ℕ) : Cert :=
  (List.ofFn fun t => (μ t).val, List.ofFn r)

private theorem certificate_bound {i : Inst} (μ : Job i → Mach i) (r : Job i → ℕ)
    (hr : ∀ t, r t ≤ i.1.1.1.length) :
    let N := (bitEncode i).length + 1
    (bitEncode (certificate μ r)).length ≤ 3 * (N * (2 * N + 1)) + 1 := by
  intro N
  have hn : i.1.1.1.length < N ∧ i.1.1.2.1.length < N := by
    have := PolyRaw.length_le_encode_list i.1.1.1
    have := PolyRaw.length_le_encode_list i.1.1.2.1
    simp only [N, PolyRaw.encode_prod, List.length_append, length_delimit]
    omega
  have bound (f : Job i → ℕ) (h : ∀ t, f t < N) :
      (bitEncode (List.ofFn f)).length ≤ N * (2 * N + 1) := by
    apply bounded_nat_list_encode_length_le
    · rw [List.length_ofFn]
      exact hn.1.le
    · simpa only [List.mem_ofFn, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
        using h
  have br := bound r fun t => (hr t).trans_lt hn.1
  have bm := bound (fun t => (μ t).val) fun t => (μ t).isLt.trans hn.2
  rw [certificate, PolyRaw.encode_prod, List.length_append, length_delimit]
  refine (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 bm) 1) br).trans ?_
  omega

/-- **UNIFORM PARALLEL MACHINE SCHEDULING, weighted number of late jobs (`Qm||Σw_iU_i`), belongs
to NP for every fixed number `m ≥ 1` of machines.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem uniformMachinesWeightedLateJobs_mem_NP (m : ℕ) (hm : 1 ≤ m) :
    uniformMachinesWeightedLateJobsDec m ∈ Cslib.Complexity.NP := by
  classical
  let N : Polynomial ℕ := Polynomial.X + 1
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed m i ∧ UniformMachinesWeightedLateJobsFeasible i)
    ?_ ?_ ?_ ?_ ?_ (polyRaw_verify m) ?_ (3 * (N * (2 * N + 1)) + 1) ?_
  · repeat' first | apply polyCanonical_prod | apply polyCanonical_list | exact polyCanonical_nat
  · repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  · exact polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_list polyCanonical_nat)
  · exact polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list polyDecodable_nat)
  · intro x
    cases hx : bitDecode (α := Inst) x <;> simp [uniformMachinesWeightedLateJobsDec, hx]
  · intro i w h
    simp only [verify, decide_eq_true_eq] at h
    obtain ⟨hw, hcost⟩ := h
    have ok (t : Job i) : machine m w t.val < i.1.1.2.1.length := by
      rw [hw.1.2.1]
      simp only [machine]
      split <;> omega
    let μ (t : Job i) : Mach i := ⟨_, ok t⟩
    let r (t : Job i) := w.2.getD t.val 0
    exact ⟨hw, scheduleOf hw μ r ((cost_spec hw (fun _ => rfl) (fun _ => rfl)).mp hcost)⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨μ, r, hr, hp⟩ := prioritiesOf hw hf
    refine ⟨certificate μ r, ?_, by simpa [N] using certificate_bound μ r hr⟩
    simp only [verify, decide_eq_true_eq]
    refine ⟨hw, (cost_spec hw (μ := μ) (r := r) ?_ ?_).mpr hp⟩
    · intro t
      have h := (μ t).isLt.trans_eq hw.1.2.1
      simp [machine, certificate, t.isLt, h]
    · intro t
      simp [certificate, t.isLt]

end MetaMathlibExt.Complexity.NPComplete.UniformMachinesWeightedLateJobs
