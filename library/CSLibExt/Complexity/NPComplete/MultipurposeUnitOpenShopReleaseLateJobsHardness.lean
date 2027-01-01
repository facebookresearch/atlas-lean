/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MULTIPURPOSE-MACHINE OPEN SHOP OMPM|r_i;p_ij=1|ΣU_i is NP-complete

Source:
P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück,
class "Shop problems with multipurpose machines" (`OMPM|p_ij=1;r_i|ΣU_i`, minimal NP-hard in the
strong sense, credited to Kravchenko 1999);
S. A. Kravchenko, "On the complexity of minimizing the number of late jobs in unit time open
shop", Discrete Applied Mathematics 100 (2000), 127-132, doi:10.1016/S0166-218X(99)00202-4 (the
open shop `O|p_ij=1;r_i|ΣU_i`, the case `μ_j = {M_j}`; the full text was not available);
P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 10 (the MPM open-shop
model).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeUnitOpenShopReleaseLateJobsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.UnitOpenShopReleaseLateJobsHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition

/-!
# MULTIPURPOSE-MACHINE OPEN SHOP OMPM|r_i;p_ij=1|ΣU_i is NP-complete

INSTANCE: machines `M_1, …, M_m`; an MPM open shop with `r ≥ 1` stages and nonempty machine sets
`μ_1, …, μ_r ⊆ {M_1, …, M_m}`, pairwise different; jobs `J_1, …, J_n`, each consisting of `r`
operations `O_i1, …, O_ir` with processing times `p_ij = 1`, where `O_ij` is processed by one
machine of `μ_j`, and the operations of a job are processed in any order but no two of them at
the same time; a release date `r_i ∈ ℤ₀⁺` for each job, before which none of its operations
starts; a due date `d_i ∈ ℤ₀⁺` for each job; and a bound `K`. Each machine processes at most one
operation at a time. QUESTION: is there a feasible schedule with at most `K` late jobs, i.e. jobs
`i` with `C_i > d_i`, where `C_i` is the completion time of job `i` (that of its last
operation)?

This is Brucker and Knust's `OMPM|p_ij=1;r_i|ΣU_i`, which they classify as NP-hard in the strong
sense, citing Kravchenko (1999) for the open shop `O|p_ij=1;r_i|ΣU_i`
(`UnitOpenShopReleaseLateJobsHardness`), the case `r = m`, `μ_j = {M_j}`. It is `OMPM||C_max`
(`MultipurposeOpenShopMakespanDefs`) with unit processing times, release dates, due dates, and
the number of late jobs in place of the makespan: the instance pairs that module's instance (`m`,
the machine sets, one list of processing times per job, and a bound, here `K`) with the pairs
`(r_i, d_i)`, one per job, and `WellFormed` is that module's well-formedness plus unit processing
times and one pair per job. The schedule is `IsMPMOpenShopSchedule`
(`MultipurposeOpenShopPrecedenceMakespanDefs`) plus `r_i ≤ σ i s` for every operation `(i, s)`;
`C_i` is `completionTime` (`MultipurposeFlowShopPrecedenceMakespanDefs`). Binary encoding of
all numbers. Membership in NP: the machine assignments and the start times (the latter each below
`max_i r_i + n · r` without loss of generality) are a certificate checked in polynomial time.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module proves the reduction from SAT (`Cslib.CookLevin.satDec`), through the open shop
`O|p_ij=1;r_i|ΣU_i`. Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.MultipurposeUnitOpenShopReleaseLateJobsMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeUnitOpenShopReleaseLateJobs

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultipurposeFlowShopThreeJobs (Job Stage processingTime)
open UnitOpenShopReleaseLateJobs (UnitOpenShopReleaseLateJobsInstance releaseDate dueDate
  UnitOpenShopReleaseLateJobsFeasible unitOpenShopReleaseLateJobsDec)
open UnitFlowShopPrecedenceMakespan (UnitJobs)
open BitstringEncoding Finset
open Cslib.Complexity.PolynomialEncoding

private abbrev Source := UnitOpenShopReleaseLateJobsInstance

-- The machine sets `{M_0}, …, {M_(m-1)}`.
private def singletons (m : ℕ) : List (List ℕ) := (List.range m).map fun k => [k]

-- The number of machines, capped by one more than the number of listed processing times so that
-- the machine sets stay polynomial; the cap changes nothing on a well-formed instance with a job.
private def machines (i : Source) : ℕ := min i.1 ((i.2.1.map Prod.fst).flatten.length + 1)

-- The open shop as a multipurpose one: stage `s` runs on machine `s` alone.
private def toInstance (i : Source) : MultipurposeUnitOpenShopReleaseLateJobsInstance :=
  ((machines i, singletons (machines i), i.2.1.map Prod.fst, i.2.2), i.2.1.map Prod.snd)

private theorem length_singletons (m : ℕ) : (singletons m).length = m := by
  simp [singletons]

private theorem get_singletons (m : ℕ) (s : Fin (singletons m).length) :
    (singletons m).get s = [s.val] := by
  rw [List.get_eq_getElem]
  simp only [singletons, List.getElem_map, List.getElem_range]

private theorem get_stages (i : Source) (s : Stage (toInstance i).1) :
    (toInstance i).1.2.1.get s = [s.val] :=
  get_singletons (machines i) s

private theorem stages_wellFormed {m : ℕ} (hm : 0 < m) :
    StagesWellFormed m (singletons m) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [singletons, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
    omega
  · intro M hM k hk
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hM
    obtain rfl := List.mem_singleton.mp hk
    exact List.mem_range.mp hj
  · simp only [singletons, List.map_map]
    exact List.nodup_range.map fun a b h => by simpa using h

-- The cap is not reached if some job lists one processing time per machine.
private theorem machines_eq {i : Source} {job : List ℕ} (hj : job ∈ i.2.1.map Prod.fst)
    (hl : job.length = machines i ∨ job.length = i.1) : machines i = i.1 := by
  have := (List.sublist_flatten_of_mem hj).length_le
  unfold machines at hl ⊢
  omega

private theorem wellFormed_iff (i : Source) :
    UnitOpenShopReleaseLateJobs.WellFormed i ↔ WellFormed (toInstance i) := by
  obtain ⟨m, J, K⟩ := i
  simp only [UnitOpenShopReleaseLateJobs.WellFormed, UnitJobs, WellFormed,
    MultipurposeOpenShopMakespan.WellFormed, toInstance, length_singletons, List.length_map,
    and_true]
  constructor
  · rintro ⟨hm, hu⟩
    have hc : 0 < machines (m, J, K) := by
      unfold machines
      omega
    refine ⟨⟨stages_wellFormed hc, ?_, fun job hj => ?_⟩, fun job hj => (hu job hj).2⟩
    · intro M hM
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hM
      exact List.cons_ne_nil _ _
    · rw [machines_eq hj (.inr (hu job hj).1)]
      exact (hu job hj).1
  · rintro ⟨⟨hs, -, hl⟩, hp⟩
    have hc : 0 < machines (m, J, K) := by
      by_contra h
      apply hs.1
      simp only [singletons, List.map_eq_nil_iff, List.range_eq_nil]
      omega
    refine ⟨by unfold machines at hc; omega, fun job hj => ⟨?_, hp job hj⟩⟩
    rw [hl job hj, machines_eq hj (.inl (hl job hj))]

-- A unit operation occupies the single slot at its start time.
private theorem unit_disjoint (x y : ℕ) :
    Disjoint (Finset.Ico x (x + 1)) (Finset.Ico y (y + 1)) ↔ x ≠ y := by
  simp [Nat.Ico_succ_singleton]

section Feasible

variable {i : Source} (hu : UnitJobs i.1 (i.2.1.map Prod.fst)) (hm : machines i = i.1)

private def jobEquiv (i : Source) : Job (toInstance i).1 ≃ Fin i.2.1.length :=
  finCongr (List.length_map _)

include hm in
private theorem length_stages : (singletons (machines i)).length = i.1 := by
  rw [length_singletons, hm]

private def stageEquiv : Stage (toInstance i).1 ≃ Fin i.1 := finCongr (length_stages hm)

include hu hm in
private theorem processingTime_eq (j : Job (toInstance i).1) (s : Stage (toInstance i).1) :
    processingTime (toInstance i).1 j s = 1 := by
  have hj := (hu _ (List.get_mem (i.2.1.map Prod.fst) j))
  have hs : s.val < ((i.2.1.map Prod.fst).get j).length := by
    have := s.isLt
    change s.val < (singletons (machines i)).length at this
    rw [length_singletons, hm] at this
    omega
  change ((i.2.1.map Prod.fst).get j).getD s 0 = 1
  rw [List.getD_eq_getElem _ _ hs]
  exact hj.2 _ (List.getElem_mem hs)

private theorem pair_eq (j : Job (toInstance i).1) :
    (toInstance i).2.getD j (0, 0) = (releaseDate i (jobEquiv i j), dueDate i (jobEquiv i j)) := by
  have hj : j.val < (i.2.1.map Prod.snd).length := by
    rw [List.length_map]
    exact (jobEquiv i j).isLt
  change (i.2.1.map Prod.snd).getD j (0, 0) = _
  rw [List.getD_eq_getElem _ _ hj, List.getElem_map]
  rfl

private theorem machine_eq {a : Job (toInstance i).1 → Stage (toInstance i).1 → Fin (machines i)}
    (ha : ∀ j s, (a j s : ℕ) ∈ (singletons (machines i)).get s) (j : Job (toInstance i).1)
    (s : Stage (toInstance i).1) : (a j s : ℕ) = s.val := by
  have h := ha j s
  rw [get_singletons (machines i) s] at h
  exact List.mem_singleton.mp h

include hu hm in
private theorem late_iff (σ : Job (toInstance i).1 → Stage (toInstance i).1 → ℕ)
    (j : Job (toInstance i).1) :
    ((toInstance i).2.getD j (0, 0)).2 < completionTime (processingTime (toInstance i).1) σ j ↔
      ∃ k, dueDate i (jobEquiv i j) < σ j ((stageEquiv hm).symm k) + 1 := by
  rw [pair_eq, completionTime, Finset.lt_sup_iff]
  simp only [mem_univ, true_and, processingTime_eq hu hm]
  exact ⟨fun ⟨s, h⟩ => ⟨stageEquiv hm s, by simpa using h⟩,
    fun ⟨k, h⟩ => ⟨(stageEquiv hm).symm k, h⟩⟩

include hu hm in
private theorem feasible_iff :
    UnitOpenShopReleaseLateJobsFeasible i ↔ MultipurposeUnitOpenShopReleaseLateJobsFeasible
      (toInstance i) := by
  have hp := processingTime_eq hu hm
  constructor
  · rintro ⟨σ, ⟨hmach, hjob, -⟩, hr, hK⟩
    refine ⟨fun j s => σ (stageEquiv hm s) (jobEquiv i j),
      fun _ s => Fin.cast (length_singletons _) s, ⟨fun j s => ?_, fun j s s' hs => ?_,
        fun j s j' s' hne he => ?_⟩, fun j s => ?_, ?_⟩
    · rw [get_stages]
      exact List.mem_singleton_self _
    · rw [hp, hp, unit_disjoint]
      exact fun h => hs ((stageEquiv hm).injective (hjob _ h))
    · have hv := congrArg Fin.val he
      have hss : s = s' := Fin.ext hv
      subst hss
      have hjj : j ≠ j' := fun h => hne (by rw [h])
      rw [hp, hp, unit_disjoint]
      exact fun h => hjj ((jobEquiv i).injective (hmach _ h))
    · rw [pair_eq]
      exact hr _ _
    · refine le_trans (le_of_eq (Finset.card_equiv (jobEquiv i) fun j => ?_)) hK
      simp only [mem_filter, mem_univ, true_and, late_iff hu hm, Equiv.apply_symm_apply]
  · rintro ⟨σ, a, ⟨ha, hjob, hmach⟩, hr, hK⟩
    refine ⟨fun k j => σ ((jobEquiv i).symm j) ((stageEquiv hm).symm k),
      ⟨fun k j j' h => ?_, fun j k k' h => ?_, fun _ _ hp' => (List.not_mem_nil hp').elim⟩,
      fun k j => ?_, ?_⟩
    · by_contra hne
      have he : a ((jobEquiv i).symm j) ((stageEquiv hm).symm k) =
          a ((jobEquiv i).symm j') ((stageEquiv hm).symm k) :=
        Fin.ext ((machine_eq ha _ _).trans (machine_eq ha _ _).symm)
      have hd := hmach _ _ _ _ (fun e => hne ((jobEquiv i).symm.injective (congrArg Prod.fst e))) he
      rw [hp, hp, unit_disjoint] at hd
      exact hd h
    · by_contra hne
      have hd := hjob ((jobEquiv i).symm j) _ _ (fun e => hne ((stageEquiv hm).symm.injective e))
      rw [hp, hp, unit_disjoint] at hd
      exact hd h
    · have h := hr ((jobEquiv i).symm j) ((stageEquiv hm).symm k)
      rwa [pair_eq, Equiv.apply_symm_apply] at h
    · refine le_trans (le_of_eq (Finset.card_equiv (jobEquiv i).symm fun j => ?_)) hK
      simp only [mem_filter, mem_univ, true_and, late_iff hu hm, Equiv.apply_symm_apply]

end Feasible

-- Without jobs, both questions have the answer yes.
private theorem feasible_of_nil {i : Source} (h : i.2.1 = []) :
    UnitOpenShopReleaseLateJobsFeasible i ∧
      MultipurposeUnitOpenShopReleaseLateJobsFeasible (toInstance i) := by
  obtain ⟨m, J, K⟩ := i
  obtain rfl : J = [] := h
  refine ⟨⟨fun _ j => j.elim0, ⟨fun _ j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩,
    fun _ j => j.elim0, by simp⟩, ⟨fun j => j.elim0, fun j => j.elim0,
    ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩, fun j => j.elim0, ?_⟩⟩
  rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j => j.elim0)]
  exact Nat.zero_le _

private theorem toInstance_correct (i : Source) :
    UnitOpenShopReleaseLateJobs.WellFormed i ∧ UnitOpenShopReleaseLateJobsFeasible i ↔
      WellFormed (toInstance i) ∧
        MultipurposeUnitOpenShopReleaseLateJobsFeasible (toInstance i) := by
  rw [← wellFormed_iff]
  refine and_congr_right fun hw => ?_
  cases hJ : i.2.1 with
  | nil => exact iff_of_true (feasible_of_nil hJ).1 (feasible_of_nil hJ).2
  | cons j J =>
    have hj : j.1 ∈ i.2.1.map Prod.fst := by
      rw [hJ]
      exact List.mem_map_of_mem List.mem_cons_self
    exact feasible_iff hw.2 (machines_eq hj (.inr (hw.2 _ hj).1))

-- Every listed processing time takes at least one bit of the encoding.
private theorem flatten_length_le (i : Source) :
    (i.2.1.map Prod.fst).flatten.length ≤ (bitEncode i).length := by
  obtain ⟨m, J, K⟩ := i
  have hJ : (bitEncode J).length ≤ (bitEncode (m, J, K)).length := by
    simp only [PolyRaw.encode_prod, List.length_append, length_delimit]
    omega
  refine le_trans ?_ hJ
  clear hJ
  induction J with
  | nil => simp
  | cons j J ih =>
    have hp := PolyRaw.length_le_encode_list j.1
    simp only [List.map_cons, List.flatten_cons, List.length_append, PolyRaw.encode_cons,
      PolyRaw.encode_prod, length_delimit] at ih ⊢
    omega

private theorem polyRaw_toInstance : PolyRaw toInstance := by
  have hJ : PolyRaw (fun i : Source => i.2.1) := PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hP : PolyRaw (fun i : Source => i.2.1.map Prod.fst) :=
    PolyRaw.listMap hJ (PolyRaw.comp PolyRaw.snd PolyRaw.fst)
  have hT : PolyRaw (fun i : Source => (i.2.1.map Prod.fst).flatten.length + 1) :=
    PolyRaw.comp (PolyRaw.comp (PolyRaw.comp hP PolyRaw.flatten) PolyRaw.length) PolyRaw.succ
  have hc : PolyRaw machines :=
    (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair PolyRaw.fst hT) PolyRaw.natLt) PolyRaw.fst
      hT).congr fun i => by simp only [machines, min_def_lt, decide_eq_true_eq]
  have hr := PolyRaw.range hc (Polynomial.X + 1) fun i => by
    have := flatten_length_le i
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    unfold machines
    omega
  have hμ : PolyRaw (fun i : Source => singletons (machines i)) :=
    PolyRaw.listMap hr (PolyRaw.singleton PolyRaw.snd)
  have hK : PolyRaw (fun i : Source => i.2.2) := PolyRaw.comp PolyRaw.snd PolyRaw.snd
  have hpairs : PolyRaw (fun i : Source => i.2.1.map Prod.snd) :=
    PolyRaw.listMap hJ (PolyRaw.comp PolyRaw.snd PolyRaw.snd)
  exact PolyRaw.pair (PolyRaw.pair hc (PolyRaw.pair hμ (PolyRaw.pair hP hK))) hpairs

-- A bit string that decodes to no instance goes to an instance without machine sets.
private def reject : MultipurposeUnitOpenShopReleaseLateJobsInstance := ((0, [], [], 0), [])

private theorem classical_reduction :
    Cslib.Complexity.PolyManyOneRed unitOpenShopReleaseLateJobsDec
      multipurposeUnitOpenShopReleaseLateJobsDec := by
  refine ⟨fun x => bitEncode ((bitDecode (α := Source) x).elim reject toInstance),
    (PolyRaw.decodeElim
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list
        (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
          (polyCanonical_prod polyCanonical_nat polyCanonical_nat))) polyCanonical_nat))
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod
        (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod
          (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat)
          (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
            FrameLoop.polyDecodable_nat))) FrameLoop.polyDecodable_nat))
      polyRaw_toInstance reject).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := Source) x with
  | none =>
    simp [unitOpenShopReleaseLateJobsDec, multipurposeUnitOpenShopReleaseLateJobsDec, hx,
      bitDecode_bitEncode, reject, WellFormed, MultipurposeOpenShopMakespan.WellFormed,
      StagesWellFormed]
  | some i =>
    simp only [unitOpenShopReleaseLateJobsDec, multipurposeUnitOpenShopReleaseLateJobsDec, hx,
      Option.elim_some, bitDecode_bitEncode]
    exact decide_eq_decide.mpr (toInstance_correct i)

/-- **SAT reduces to `OMPM|p_ij=1;r_i|ΣU_i`.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification; Kravchenko (2000). -/
public theorem satDec_polyManyOneRed_multipurposeUnitOpenShopReleaseLateJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeUnitOpenShopReleaseLateJobsDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    UnitOpenShopReleaseLateJobs.satDec_polyManyOneRed_unitOpenShopReleaseLateJobs
    classical_reduction

end MetaMathlibExt.Complexity.NPComplete.MultipurposeUnitOpenShopReleaseLateJobs
