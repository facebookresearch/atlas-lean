/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MPM FLOW SHOP FMPM2|chains;p_ij=1|Σw_iC_i is NP-complete

Source:
V. S. Tanaev, Y. N. Sotskov and V. A. Strusevich, *Scheduling Theory. Multi-Stage Systems*,
Mathematics and its Applications 285, Kluwer Academic Publishers, Dordrecht (1994),
doi:10.1007/978-94-011-1192-8;
P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), doi:10.1007/978-3-540-69516-5,
Chapter 10 (the MPM flow-shop model);
P. Brucker and S. Knust, *Complexity results for scheduling problems*,
http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Shop problems with multipurpose
machines", which lists `FMPM2|chains;p_ij=1|Σw_iC_i` as minimal NP-hard in the strong sense,
citing Tanaev et al. (1994), and class "Flow-shop problems without preemption", which lists the
special case `F2|p_ij=1;chains|Σw_iC_i` as minimal NP-hard in the strong sense, citing Tanaev et
al. (1994).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletionDefs
import CSLibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletionHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Tactic.FinCases

/-!
# MPM FLOW SHOP FMPM2|chains;p_ij=1|Σw_iC_i is NP-complete

INSTANCE: machines `M_1, M_2`; an MPM flow shop with `r ≥ 1` stages and nonempty machine sets
`μ_1, …, μ_r ⊆ {M_1, M_2}`, pairwise different; jobs `J_1, …, J_n`, each consisting of `r`
operations `O_i1, …, O_ir` with unit processing times (`p_ij = 1`), where `O_ij` is processed by one
machine of `μ_j` and `O_i,j+1` cannot start before `O_ij` is completed; precedence constraints
forming chains (every job has at most one immediate predecessor and at most one immediate successor;
if `i` precedes `k`, no operation of `k` starts before `J_i` is completed); weights `w_i`; and a
bound `K`. Each machine processes at most one operation at a time. QUESTION: is there a feasible
schedule with total weighted completion time `Σ_i w_i C_i ≤ K`, where `C_i` is the completion time
of job `i` (that of its last operation)?

The MPM flow shop is Brucker's (*Scheduling Algorithms*, Chapter 10): each job has exactly `r`
operations, the `j`-th operation of every job is processed by one machine of the same set `μ_j`, the
machine sets are different, and the operations of a job are processed in the order of the stages.
The instance and its well-formedness are those of the two-machine MPM open shop
`OMPM2|chains;p_ij=1|Σw_iC_i` (`MPMOpenShopTwoMachinesUnitChainsWeightedCompletionDefs`):
the instance type `MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance` (the machine
sets as lists of machine indices `0, 1`, one weight per job, so `n` is the length of that list
and all processing times are `1`, the chain arcs, and `K`) and
`MPMOpenShopTwoMachinesUnitChainsWeightedCompletion.WellFormed` (at least one stage, machine indices
below `2`, pairwise different nonempty sets, and chain arcs on the jobs). The schedule predicate is
`MultipurposeFlowShopPrecedenceMakespan.IsPrecedenceSchedule` of
`MultipurposeFlowShopPrecedenceMakespanDefs` (`FMPM|prec;p_ij=1|C_max`) for the chain arcs: unit
operations `(j, s)` with start times `σ j s` and machines `a j s ∈ μ_s`, operation `(j, s + 1)`
starting no earlier than operation `(j, s)` is completed, operations on one machine at different
times, and, for an arc `(i, k)`, every operation of `k` starting no earlier than `C_i`; `C_j` is
`MultipurposeFlowShopPrecedenceMakespan.completionTime`, the latest completion time of a job's
operations. With unit operations and integer data, integer start times lose no generality.

The classical flow shop `F2|p_ij=1;chains|Σw_iC_i` (`UnitFlowShopChainsWeightedCompletionWanted`)
is the special case `r = 2`, `μ_1 = {M_1}`, `μ_2 = {M_2}`. Brucker and Knust list both problems as
minimal NP-hard in the strong sense, crediting Tanaev, Sotskov and Strusevich (1994), whose full
text was not available. Binary encoding of all numbers. Membership in NP: the machines and start
times are a certificate; removing a time slot in which no operation runs keeps every constraint and
increases no completion time, so some optimal schedule has all `r n` start times below `r n`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module proves the hardness half: a polynomial-time many-one reduction
`Cslib.Complexity.PolyManyOneRed` from SAT (`Cslib.CookLevin.satDec`). Membership in
`Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletionMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletion

open MPMOpenShopTwoMachinesUnitChainsWeightedCompletion
  (MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance WellFormed)
open MultipurposeFlowShopPrecedenceMakespan (IsPrecedenceSchedule StagesWellFormed completionTime)
open F3UnitChainsLateJobs (ChainsWellFormed)
open TwoProcessorUnitFlowShopChainsTardiness (TwoProcessorUnitFlowShopChainsTardinessInstance Arc)
open UnitFlowShopChainsWeightedCompletion
  (UnitFlowShopChainsWeightedCompletionFeasible unitFlowShopChainsWeightedCompletionDec)

/-! ### The two-machine flow shop as an MPM flow shop -/

-- An instance of `F2|p_ij=1;chains|Σw_iC_i` read as an MPM flow shop with the stages `{M_1}` and
-- `{M_2}`, each arc listed once.
private def toMPM (i : TwoProcessorUnitFlowShopChainsTardinessInstance) :
    MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance :=
  ([[0], [1]], i.1, i.2.1.dedup, i.2.2)

-- A path of arcs between two jobs, read on the natural numbers, is a path of arcs between jobs.
private theorem transGen_job {i : TwoProcessorUnitFlowShopChainsTardinessInstance}
    (h : ∀ a ∈ i.2.1, a.1 < i.1.length ∧ a.2 < i.1.length) {x y : ℕ}
    (hxy : Relation.TransGen (fun a b => (a, b) ∈ i.2.1) x y) :
    ∀ (hx : x < i.1.length) (hy : y < i.1.length), Relation.TransGen (Arc i) ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction hxy with
  | single hab => exact fun _ _ => Relation.TransGen.single hab
  | tail _ hbc ih => exact fun hx _ => Relation.TransGen.tail (ih hx (h _ hbc).1) hbc

private theorem wellFormed_toMPM (i : TwoProcessorUnitFlowShopChainsTardinessInstance) :
    WellFormed (toMPM i) ↔ TwoProcessorUnitFlowShopChainsTardiness.WellFormed i := by
  have hst : StagesWellFormed 2 [[0], [1]] := by
    unfold StagesWellFormed
    decide
  simp only [WellFormed, toMPM, ChainsWellFormed,
    TwoProcessorUnitFlowShopChainsTardiness.WellFormed, List.mem_dedup]
  constructor
  · rintro ⟨-, -, -, hr, ht, hh, hc⟩
    exact ⟨hr, ht, hh, fun j hj => hc j (hj.lift Fin.val fun _ _ hab => hab)⟩
  · rintro ⟨hr, ht, hh, hc⟩
    refine ⟨hst, by simp, List.nodup_dedup _, hr, ht, hh, fun x hx => ?_⟩
    obtain ⟨y, hxy, -⟩ := Relation.TransGen.head'_iff.1 hx
    have hxn := (hr _ hxy).1
    exact hc ⟨x, hxn⟩ (transGen_job hr hx hxn hxn)

-- With the stages `{M_1}` and `{M_2}`, a job completes when its second operation does.
private theorem completionTime_two {n : ℕ} (σ : Fin n → Fin 2 → ℕ) (j : Fin n)
    (h : σ j 0 ≤ σ j 1) : completionTime (fun _ _ => 1) σ j = σ j 1 + 1 := by
  refine le_antisymm (Finset.sup_le fun s _ => ?_) (Finset.le_sup (f := fun s => σ j s + 1)
    (Finset.mem_univ 1))
  fin_cases s
  · simpa using h
  · exact le_rfl

private theorem feasible_toMPM (i : TwoProcessorUnitFlowShopChainsTardinessInstance) :
    MPMFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible (toMPM i) ↔
      UnitFlowShopChainsWeightedCompletionFeasible i := by
  change (∃ σ : Fin i.1.length → Fin 2 → ℕ, ∃ a : Fin i.1.length → Fin 2 → Fin 2,
    IsPrecedenceSchedule 2 [[0], [1]] i.2.1.dedup σ a ∧
      ∑ j, i.1.get j * completionTime (fun _ _ => 1) σ j ≤ i.2.2) ↔ _
  constructor
  · rintro ⟨σ, a, ⟨⟨hmach, hflow, hdisj⟩, hprec⟩, hcost⟩
    have hm : ∀ j (s : Fin 2), a j s = s := by
      intro j s
      have h := hmach j s
      fin_cases s
      · exact Fin.ext (by simpa using h)
      · exact Fin.ext (by simpa using h)
    have h01 : ∀ j, σ j 0 + 1 ≤ σ j 1 := fun j => hflow j (0 : Fin 2) (by decide)
    have hC : ∀ j, completionTime (fun _ _ => 1) σ j = σ j 1 + 1 := fun j =>
      completionTime_two σ j (by have := h01 j; omega)
    have hinj : ∀ s : Fin 2, Function.Injective fun j => σ j s := by
      intro s j j' he
      by_contra hne
      have h := hdisj j s j' s (fun h => hne (Prod.mk.inj h).1) (by rw [hm, hm])
      simp only at he
      rw [Finset.disjoint_left] at h
      exact h (Finset.mem_Ico.2 ⟨le_rfl, Nat.lt_succ_self _⟩)
        (by rw [he]; exact Finset.mem_Ico.2 ⟨le_rfl, Nat.lt_succ_self _⟩)
    refine ⟨fun m j => σ j m, ⟨fun m => ⟨hinj m, fun _ _ h => h⟩, fun j => ?_⟩, fun x y hxy => ?_,
      le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hcost⟩
    · simpa using h01 j
    · have h := hprec x y (List.mem_dedup.2 hxy) (0 : Fin 2)
      change σ x 1 + 1 ≤ σ y 0
      rw [← hC x]
      exact h
    · change i.1.get j * (σ j 1 + 1) = i.1.get j * completionTime (fun _ _ => 1) σ j
      rw [hC j]
  · rintro ⟨σ, ⟨hm, hflow⟩, harc, hcost⟩
    have hC : ∀ j, completionTime (fun _ _ => 1) (fun j s => σ s j) j = σ 1 j + 1 := fun j =>
      completionTime_two (fun j s => σ s j) j (by have := hflow j; change σ 0 j ≤ σ 1 j; omega)
    refine ⟨fun j s => σ s j, fun _ s => s, ⟨⟨fun j (s : Fin 2) => ?_, fun j (s : Fin 2) hs => ?_,
      fun j (s : Fin 2) j' (s' : Fin 2) hne he => ?_⟩, fun x y hxy (s : Fin 2) => ?_⟩,
      le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hcost⟩
    · fin_cases s <;> simp
    · have hs0 : s = 0 := Fin.ext (by change s.1 + 1 < 2 at hs; omega)
      subst hs0
      simpa using hflow j
    · change s = s' at he
      subst he
      have hjj : j ≠ j' := fun h => hne (by rw [h])
      have h := mt (fun h => (hm s).1 h) hjj
      rw [Finset.disjoint_left]
      intro t ht ht'
      simp only [Finset.mem_Ico] at ht ht'
      exact h (by omega)
    · have h1 := harc x y (List.mem_dedup.1 hxy)
      have h2 := hflow y
      refine le_trans (le_of_eq (hC x)) ?_
      change σ 1 x + 1 ≤ σ s y
      fin_cases s
      · exact h1
      · change σ 1 x + 1 ≤ σ 1 y
        omega
    · change i.1.get j * completionTime (fun _ _ => 1) (fun j (s : Fin 2) => σ s j) j =
        i.1.get j * (σ 1 j + 1)
      rw [hC j]

-- An undecodable input goes to this ill-formed instance: its arc names no job.
private def noInstance : MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance :=
  toMPM ([], [(0, 0)], 0)

private theorem not_wellFormed_noInstance : ¬ WellFormed noInstance := by
  rw [noInstance, wellFormed_toMPM]
  rintro ⟨h, -⟩
  simpa using h (0, 0) (by simp)

private theorem polyRaw_toMPM : Cslib.Complexity.PolynomialEncoding.PolyRaw toMPM := by
  unfold toMPM
  fun_prop

/-- **SAT reduces to MPM FLOW SHOP FMPM2|chains;p_ij=1|Σw_iC_i.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Tanaev, Sotskov and Strusevich (1994), as recorded in the
Brucker-Knust classification (with the special case `F2|p_ij=1;chains|Σw_iC_i`); Brucker (2007),
Chapter 10 (model). -/
public theorem satDec_polyManyOneRed_mpmFlowShopTwoMachinesUnitChainsWeightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec mpmFlowShopTwoMachinesUnitChainsWeightedCompletionDec := by
  open Cslib.Complexity.PolynomialEncoding in
  refine Cslib.Complexity.PolyManyOneRed.trans
    UnitFlowShopChainsWeightedCompletion.satDec_polyManyOneRed_unitFlowShopChainsWeightedCompletion
    ⟨fun x => MetaMathlibExt.BitstringEncoding.bitEncode
        ((MetaMathlibExt.BitstringEncoding.bitDecode
          (α := TwoProcessorUnitFlowShopChainsTardinessInstance) x).elim noInstance toMPM),
      (PolyRaw.decodeElim (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
          (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
            polyCanonical_nat)) polyCanonical_nat))
        (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat)
          (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list
            (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))
            FrameLoop.polyDecodable_nat))
        polyRaw_toMPM noInstance).comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode,
      fun x => ?_⟩
  cases hx : MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TwoProcessorUnitFlowShopChainsTardinessInstance) x with
  | none =>
    simp only [unitFlowShopChainsWeightedCompletionDec,
      mpmFlowShopTwoMachinesUnitChainsWeightedCompletionDec, hx, Option.elim_none,
      MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
    rw [eq_comm, decide_eq_false_iff_not]
    exact fun h => not_wellFormed_noInstance h.1
  | some i =>
    simp only [unitFlowShopChainsWeightedCompletionDec,
      mpmFlowShopTwoMachinesUnitChainsWeightedCompletionDec, hx, Option.elim_some,
      MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    rw [wellFormed_toMPM, feasible_toMPM]

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletion
