/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MPM FLOW SHOP FMPM2|chains;p_ij=1|ΣU_i is NP-complete

Source:
P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), doi:10.1007/978-3-540-69516-5,
Chapter 10 (the MPM flow-shop model);
P. Brucker and S. Knust, *Complexity results for scheduling problems*,
http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Shop problems with multipurpose
machines", which lists `FMPM2|chains;p_ij=1|ΣU_i` as minimal NP-hard in the strong sense
("Single-machine problem");
J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity results for scheduling chains on a single
machine", European Journal of Operational Research 4 (1980), 270-275,
doi:10.1016/0377-2217(80)90111-3, Theorem 1 (the single-machine problem `1|chains;p_j=1|ΣU_j`).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsLateJobsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.UnitFlowShopChainsLateJobs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Composition

/-!
# MPM FLOW SHOP FMPM2|chains;p_ij=1|ΣU_i is NP-complete

INSTANCE: machines `M_1, M_2`; an MPM flow shop with `r ≥ 1` stages and nonempty machine sets
`μ_1, …, μ_r ⊆ {M_1, M_2}`, pairwise different; jobs `J_1, …, J_n`, each consisting of `r`
operations `O_i1, …, O_ir` with unit processing times (`p_ij = 1`), where `O_ij` is processed by one
machine of `μ_j` and `O_i,j+1` cannot start before `O_ij` is completed; precedence constraints
forming chains (every job has at most one immediate predecessor and at most one immediate successor;
if `i` precedes `k`, no operation of `k` starts before `J_i` is completed); due dates `d_i`; and a
bound `K`. Each machine processes at most one operation at a time. QUESTION: is there a feasible
schedule with at most `K` late jobs (jobs `i` with `C_i > d_i`), where `C_i` is the completion time
of job `i` (that of its last operation)?

The MPM flow shop is Brucker's (*Scheduling Algorithms*, Chapter 10): each job has exactly `r`
operations, the `j`-th operation of every job is processed by one machine of the same set `μ_j`, the
machine sets are different, and the operations of a job are processed in the order of the stages.
The instance and its well-formedness are those of the two-machine MPM open shop
`OMPM2|chains;p_ij=1|ΣU_i` (`MPMOpenShopTwoMachinesUnitChainsLateJobsDefs`):
`MPMOpenShopTwoMachinesUnitChainsLateJobs.MPMOpenShopTwoMachinesUnitChainsLateJobsInstance` (the
machine sets as lists of machine indices `0, 1`, one due date per job, so `n` is the length of that
list and all processing times are `1`, the chain arcs, and `K`) and
`MPMOpenShopTwoMachinesUnitChainsLateJobs.WellFormed` (at least one stage, machine indices below
`2`, pairwise different nonempty sets, and chain arcs on the jobs). The schedule predicate is
`MultipurposeFlowShopPrecedenceMakespan.IsPrecedenceSchedule` of
`MultipurposeFlowShopPrecedenceMakespanDefs` (`FMPM|prec;p_ij=1|C_max`) for the chain arcs: unit
operations `(j, s)` with start times `σ j s` and machines `a j s ∈ μ_s`, operation `(j, s + 1)`
starting no earlier than operation `(j, s)` is completed, operations on one machine at different
times, and, for an arc `(i, k)`, every operation of `k` starting no earlier than `C_i`; `C_j` is
`MultipurposeFlowShopPrecedenceMakespan.completionTime`, the latest completion time of a job's
operations. With unit operations and integer data, integer start times lose no generality.

The single-machine problem `1|chains;p_i=1|ΣU_i` (`TardyTasksUnitChainsDefs`), strongly NP-hard by
Lenstra and Rinnooy Kan (1980), is the special case `r = 1`, `μ_1 = {M_1}`; Brucker and Knust list
`FMPM2|chains;p_ij=1|ΣU_i` as minimal NP-hard in the strong sense on that basis ("Single-machine
problem"). Binary encoding of all numbers. Membership in NP: the machines and start times are a
certificate; removing a time slot in which no operation runs keeps every constraint and increases no
completion time, so some optimal schedule has all `r n` start times below `r n`.

Encoding: the instance is decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and bitstrings decoding to malformed
instances, are no-instances.

This module proves the polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). Membership in `Cslib.Complexity.NP` is proved in
`MPMFlowShopTwoMachinesUnitChainsLateJobsMpmFlowShopTwoMachinesUnitChainsLateJobsMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsLateJobs

open MPMOpenShopTwoMachinesUnitChainsLateJobs
  (MPMOpenShopTwoMachinesUnitChainsLateJobsInstance WellFormed)
open MultipurposeFlowShopPrecedenceMakespan (IsPrecedenceSchedule StagesWellFormed completionTime)
open TwoProcessorUnitFlowShopChainsTardiness (TwoProcessorUnitFlowShopChainsTardinessInstance Arc)
open UnitFlowShopChainsLateJobs (UnitFlowShopChainsLateJobsFeasible)
open UnitFlowShopTransportationDelays (IsUnitFlowShopSchedule)
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

-- The flow shop `F2|p_ij=1;chains|ΣU_i` as an MPM flow shop with the stages `{M_1}` and `{M_2}`.
-- An instance of the former may list an arc twice, an instance of the latter may not.
private def ofFlowShop (i : TwoProcessorUnitFlowShopChainsTardinessInstance) :
    MPMOpenShopTwoMachinesUnitChainsLateJobsInstance :=
  ([[0], [1]], i.1, i.2.1.dedup, i.2.2)

variable {i : TwoProcessorUnitFlowShopChainsTardinessInstance}

private theorem wellFormed_iff :
    WellFormed (ofFlowShop i) ↔ TwoProcessorUnitFlowShopChainsTardiness.WellFormed i := by
  simp only [WellFormed, ofFlowShop, F3UnitChainsLateJobs.ChainsWellFormed,
    TwoProcessorUnitFlowShopChainsTardiness.WellFormed, List.mem_dedup]
  constructor
  · rintro ⟨-, -, -, hlt, hs, hp, h⟩
    exact ⟨hlt, hs, hp, fun j hj => h j (hj.lift Fin.val fun _ _ => id)⟩
  rintro ⟨hlt, hs, hp, h⟩
  refine ⟨by unfold StagesWellFormed; decide, by decide, List.nodup_dedup _, hlt, hs, hp,
    fun j hj => ?_⟩
  -- Every job of a cycle is the end of an arc, so it is below the number of jobs.
  have lift (a b) (hab : Relation.TransGen (fun a b => (a, b) ∈ i.2.1) a b) :
      ∃ (ha : a < i.1.length) (hb : b < i.1.length),
        Relation.TransGen (Arc i) ⟨a, ha⟩ ⟨b, hb⟩ := by
    induction hab with
    | single hab => exact ⟨(hlt _ hab).1, (hlt _ hab).2, .single hab⟩
    | tail _ hbc ih =>
      obtain ⟨ha, hb, hab⟩ := ih
      exact ⟨ha, (hlt _ hbc).2, hab.tail hbc⟩
  obtain ⟨hj', _, hj⟩ := lift j j hj
  exact h ⟨j, hj'⟩ hj

-- A job is completed with its second operation.
private theorem completionTime_eq {n : ℕ} {σ : Fin n → Fin 2 → ℕ} (h : ∀ j, σ j 0 + 1 ≤ σ j 1)
    (j : Fin n) : completionTime (fun _ _ => 1) σ j = σ j 1 + 1 := by
  simpa [completionTime, Fin.univ_succ] using (Nat.le_succ _).trans (h j)

-- The machine of every operation is determined, so both problems have the same start times.
private theorem schedule_iff {n : ℕ} {σ : Fin n → Fin 2 → ℕ} {arcs : List (ℕ × ℕ)} :
    (∃ a : Fin n → Fin 2 → Fin 2, IsPrecedenceSchedule 2 [[0], [1]] arcs.dedup σ a) ↔
      IsUnitFlowShopSchedule (fun _ => 0) (fun s j => σ j s) ∧
        ∀ j k : Fin n, ((j : ℕ), (k : ℕ)) ∈ arcs → σ j 1 + 1 ≤ σ k 0 := by
  constructor
  · rintro ⟨a, ⟨ha, hord, hdisj⟩, hprec⟩
    have h₀ : ∀ j, σ j 0 + 1 ≤ σ j 1 := fun j => hord j 0 Nat.one_lt_two
    have ha' : ∀ j s, a j s = s := fun j s => Fin.ext (by
      have := ha j s
      fin_cases s <;> simpa using this)
    refine ⟨⟨fun s => ⟨fun j k h => ?_, fun _ _ h => h⟩, h₀⟩,
      fun j k h => (completionTime_eq h₀ j).ge.trans (hprec j k (List.mem_dedup.2 h) 0)⟩
    by_contra hne
    have := hdisj j s k s (fun h => hne (congrArg Prod.fst h)) ((ha' j s).trans (ha' k s).symm)
    simp only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] at this
    exact this h
  · rintro ⟨⟨hσ, h₀⟩, hprec⟩
    refine ⟨fun _ s => s, ⟨fun _ s => ?_, fun j s hs => ?_, fun j s k t hne hst => ?_⟩,
      fun j k h s => (completionTime_eq h₀ j).le.trans ?_⟩
    · fin_cases s <;> simp
    · obtain rfl : s = (0 : Fin 2) := Fin.ext (by simpa using hs)
      exact h₀ j
    · obtain rfl : s = t := hst
      simp only [Nat.Ico_succ_singleton, Finset.disjoint_singleton]
      exact fun h => hne (congrArg (·, s) ((hσ s).1 h))
    · have h₁ := hprec j k (List.mem_dedup.1 h)
      have h₂ : σ k 0 + 1 ≤ σ k 1 := h₀ k
      fin_cases s
      · exact h₁
      · exact h₁.trans ((Nat.le_succ _).trans h₂)

private theorem feasible_iff :
    MPMFlowShopTwoMachinesUnitChainsLateJobsFeasible (ofFlowShop i) ↔
      UnitFlowShopChainsLateJobsFeasible i := by
  change (∃ σ : Fin i.1.length → Fin 2 → ℕ, ∃ a : Fin i.1.length → Fin 2 → Fin 2,
    IsPrecedenceSchedule 2 [[0], [1]] i.2.1.dedup σ a ∧ (Finset.univ.filter fun j =>
      i.1.get j < completionTime (fun _ _ => 1) σ j).card ≤ i.2.2) ↔ _
  constructor
  · rintro ⟨σ, a, hσ, hK⟩
    obtain ⟨hs, hprec⟩ := schedule_iff.1 ⟨a, hσ⟩
    simp only [completionTime_eq hs.2] at hK
    exact ⟨_, hs, hprec, hK⟩
  · rintro ⟨σ, hs, hprec, hK⟩
    obtain ⟨a, hσ⟩ := (schedule_iff (σ := fun j s => σ s j)).2 ⟨hs, hprec⟩
    simp only [← completionTime_eq (σ := fun j s => σ s j) hs.2] at hK
    exact ⟨_, a, hσ, hK⟩

/-- **SAT reduces to MPM FLOW SHOP FMPM2|chains;p_ij=1|ΣU_i.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification ("Single-machine
problem": Lenstra and Rinnooy Kan (1980), `1|chains;p_i=1|ΣU_i`); Brucker (2007), Chapter 10
(model). -/
public theorem satDec_polyManyOneRed_mpmFlowShopTwoMachinesUnitChainsLateJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec mpmFlowShopTwoMachinesUnitChainsLateJobsDec := by
  have hpoly : PolyRaw ofFlowShop := by
    unfold ofFlowShop
    fun_prop
  have hc := polyCanonical_prod (polyCanonical_list polyCanonical_nat) (polyCanonical_prod
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)) polyCanonical_nat)
  have hd := polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat)
  -- A string that encodes no instance goes to an instance without stages, which is malformed.
  refine UnitFlowShopChainsLateJobs.satDec_polyManyOneRed_unitFlowShopChainsLateJobs.trans
    ⟨_, (hpoly.decodeElim hc hd ([], [], [], 0)).comp polyEncode, fun x => ?_⟩
  simp only [UnitFlowShopChainsLateJobs.unitFlowShopChainsLateJobsDec, Function.comp_apply,
    mpmFlowShopTwoMachinesUnitChainsLateJobsDec, bitDecode_bitEncode]
  cases bitDecode (α := TwoProcessorUnitFlowShopChainsTardinessInstance) x with
  | none => simp [WellFormed, StagesWellFormed]
  | some i => exact decide_eq_decide.2 (and_congr wellFormed_iff feasible_iff).symm

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsLateJobs
