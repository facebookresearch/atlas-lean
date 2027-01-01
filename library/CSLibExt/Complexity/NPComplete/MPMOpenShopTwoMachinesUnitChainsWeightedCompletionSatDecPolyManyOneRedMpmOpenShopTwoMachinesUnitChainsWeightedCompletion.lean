/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsWeightedCompletionDefs
import CSLibExt.Complexity.NPComplete.UnitChainPacking.Encoder
import CSLibExt.Complexity.NPComplete.UnitChainPacking.Slots
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.NPComplete.HPFolding.Input
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# SAT and the two-machine MPM open shop with unit chains and weighted completion time

`satDec_polyManyOneRed_mpmOpenShopTwoMachinesUnitChainsWeightedCompletion` reduces SAT to
MPM OPEN SHOP `OMPM2|chains;p_ij=1|Σw_iC_i`.

The instances produced have a single stage whose machine set is `{M_1, M_2}`. A schedule then
places every unit job in some time slot, at most two jobs per slot (one on each machine), with a
chain arc `(i, k)` forcing `k` into a later slot than `i`; job `j` completes at the end of its
slot. This is the two-place slot scheduling problem `UnitChainPacking.Schedulable 2`. The SAT
reduction to 3-COLORING followed by the chain encoding of `UnitChainPacking` (the encoding
used for the two-machine no-wait open shop, here with cost multiplier `1`) produces weights, chain
arcs and a cost limit whose two-place schedules exist exactly for satisfiable formulas.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsWeightedCompletion

open F3UnitChainsLateJobs (ChainsWellFormed)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopPrecedenceSchedule)
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp
open UnitChainPacking (Fits Schedulable chainInstance encodeChains)

/-! ### One stage on both machines -/

-- With a single stage, a job completes one unit after its only operation starts.
private theorem completionTime_one {n : ℕ} (σ : Fin n → Fin 1 → ℕ) (j : Fin n) :
    completionTime (fun _ _ => 1) σ j = σ j 0 + 1 := by
  unfold completionTime
  rw [Finset.univ_unique, Finset.sup_singleton]
  rfl

-- The single stage `{M_1, M_2}` is the only stage.
private theorem stage_eq (s s' : Fin [[0, 1]].length) : s = s' :=
  Subsingleton.elim (α := Fin 1) s s'

-- With the single stage `{M_1, M_2}`, a schedule is a placement of the jobs in slots holding at
-- most two jobs each.
private theorem feasible_iff (w : List ℕ) (A : List (ℕ × ℕ)) (K : ℕ) :
    MPMOpenShopTwoMachinesUnitChainsWeightedCompletionFeasible ([[0, 1]], w, A, K) ↔
      Schedulable 2 w A K := by
  change (∃ σ : Fin w.length → Fin 1 → ℕ, ∃ a : Fin w.length → Fin 1 → Fin 2,
    IsMPMOpenShopPrecedenceSchedule 2 [[0, 1]] A σ a ∧
      ∑ j, w.get j * completionTime (fun _ _ => 1) σ j ≤ K) ↔ _
  constructor
  · rintro ⟨σ, a, ⟨⟨-, -, hdisj⟩, hprec⟩, hcost⟩
    refine ⟨fun j => σ j 0, fun t => ?_, fun i k hik => ?_, ?_⟩
    · have hinj : Set.InjOn (fun j => a j 0)
          (Finset.univ.filter fun j => σ j 0 = t : Finset (Fin w.length)) := by
        intro i hi j hj hij
        by_contra hne
        have hi' : σ i 0 = t := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
        have hj' : σ j 0 = t := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
        have h := hdisj i (0 : Fin 1) j (0 : Fin 1) (fun h => hne (Prod.mk.inj h).1) hij
        rw [Finset.disjoint_left] at h
        exact h (Finset.mem_Ico.2 ⟨le_rfl, Nat.lt_succ_self _⟩)
          (Finset.mem_Ico.2 ⟨by rw [hi', hj'], by rw [hi', hj']; exact Nat.lt_succ_self _⟩)
      calc (Finset.univ.filter fun j => σ j 0 = t).card
          ≤ (Finset.univ : Finset (Fin 2)).card :=
            Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
        _ = 2 := by simp
    · exact (completionTime_one σ i).symm.trans_le (hprec i k hik (0 : Fin 1))
    · simpa only [completionTime_one] using hcost
  · rintro ⟨u, hu, hp, hc⟩
    obtain ⟨e, he⟩ := hu.labels
    refine ⟨fun j _ => u j, fun j _ => e j, ⟨⟨fun i s => ?_, fun i s s' hs => ?_,
      fun i s i' s' hne hm => ?_⟩, fun i k hik s => ?_⟩, ?_⟩
    · obtain ⟨_ | _, hs⟩ := s
      · have := (e i).isLt
        change ((e i : ℕ)) ∈ [0, 1]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      · simp at hs
    · exact absurd (stage_eq s s') hs
    · have hii : i ≠ i' := fun h => hne (Prod.ext h (stage_eq s s'))
      have hu' : u i ≠ u i' := fun h => hii (he i i' h hm)
      rw [Finset.disjoint_left]
      intro t ht ht'
      simp only [Finset.mem_Ico] at ht ht'
      exact hu' (by omega)
    · exact (completionTime_one (fun j _ => u j) i).trans_le (hp i k hik)
    · simpa only [completionTime_one] using hc

/-! ### The reduction -/

-- The instance for a graph: the single stage `{M_1, M_2}` and the packed chain instance.
private def graphInstance (n : ℕ) (es : List (ℕ × ℕ)) :
    MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance :=
  ([[0, 1]], chainInstance 1 n es)

private theorem wellFormed_graphInstance (n : ℕ) (es : List (ℕ × ℕ)) :
    WellFormed (graphInstance n es) := by
  refine ⟨?_, ?_, UnitChainPacking.packed_chains _ _ _⟩
  · change StagesWellFormed 2 [[0, 1]]
    unfold StagesWellFormed
    decide
  · simp [graphInstance]

private theorem graph_correct (x : List Bool) {n : ℕ} {es : List (ℕ × ℕ)}
    (e : reduceCol x = encodeE n es) :
    Cslib.CookLevin.satDec x =
      mpmOpenShopTwoMachinesUnitChainsWeightedCompletionDec (bitEncode (graphInstance n es)) := by
  have h := HPFolding.Strips.input_spec x
  simp only [HPFolding.Strips.input, e, decodeE_encodeE, Option.getD_some] at h
  have hp : (HPFolding.Strips.ofGraph n es).p = UnitChainPacking.cuts n es.length + 1 :=
    (Nat.sub_add_cancel h.1.pos).symm
  have hl := h.1.count
  have hs := h.1.total
  have hf := h.2
  rw [hp] at hl hs hf
  rw [Bool.eq_iff_iff]
  simp only [mpmOpenShopTwoMachinesUnitChainsWeightedCompletionDec, bitDecode_bitEncode,
    decide_eq_true_eq, wellFormed_graphInstance, true_and]
  rw [graphInstance, chainInstance, feasible_iff, one_mul]
  exact hf.trans (UnitChainPacking.schedulable_iff hl hs).symm

-- Prefix the encoding of the single stage `{M_1, M_2}` to the packed chain instance.
private def reduce (x : List Bool) : List Bool :=
  delimit (bitEncode ([[0, 1]] : List (List ℕ))) ++ encodeChains 1 (reduceCol x)

private theorem isPolyTime_reduce : MetaMathlibExt.ComplexityTheory.IsPolyTime reduce := by
  have h := Cslib.Complexity.PolynomialEncoding.FrameLoop.polyPack
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
      (bitEncode ([[0, 1]] : List (List ℕ))))
    (isPolyTime_reduceCol.comp (UnitChainPacking.poly_encodeChains 1))
  unfold reduce
  exact h

private theorem reduce_encodeE {x : List Bool} {n : ℕ} {es : List (ℕ × ℕ)}
    (e : reduceCol x = encodeE n es) : reduce x = bitEncode (graphInstance n es) := by
  rw [reduce, e, UnitChainPacking.encodeChains_encodeE]
  rfl

/-- **SAT reduces to MPM OPEN SHOP OMPM2|chains;p_ij=1|Σw_iC_i.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Timkovsky (2003), as recorded in the Brucker-Knust
classification (with the special case `O2|p_ij=1;chains|Σw_iC_i`); Brucker (2007), Chapter 10
(model). -/
public theorem satDec_polyManyOneRed_mpmOpenShopTwoMachinesUnitChainsWeightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec mpmOpenShopTwoMachinesUnitChainsWeightedCompletionDec := by
  refine ⟨reduce, isPolyTime_reduce, fun x => ?_⟩
  obtain ⟨n, es, he, -⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [reduce_encodeE he]
  exact graph_correct x he

end MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsWeightedCompletion
