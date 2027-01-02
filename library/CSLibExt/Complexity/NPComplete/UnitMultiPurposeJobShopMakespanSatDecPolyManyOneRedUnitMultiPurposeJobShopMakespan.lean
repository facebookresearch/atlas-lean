/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitMultiPurposeJobShopMakespanDefs
import CSLibExt.Complexity.NPComplete.ThreeProcessorUnitJobShopSatDecPolyManyOneRedThreeProcessorUnitJobShop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Fin.Basic

/-!
# SAT reduces to unit-time multi-purpose job-shop scheduling

Give each task just its prescribed processor as eligible machine. This preserves schedules
on well-formed three-processor unit-time instances. The SAT reduction produces only such
instances, even on malformed inputs, so no check of the source restrictions is needed.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultiPurposeJobShopMakespan

open JobShopScheduling ThreeProcessorUnitJobShop BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

private def singletonShop (i : JobShopSchedulingInstance) : UnitMultiPurposeJobShopInstance :=
  (i.1, i.2.1.map (fun job => job.map fun t => [t.2]), i.2.2)

open PolyRaw in
private theorem polySingletonShop : PolyRaw singletonShop := by
  have job : PolyRaw (fun l : List (ℕ × ℕ) => l.map fun t => [t.2]) :=
    listMap (f := fun _ (t : ℕ × ℕ) => [t.2]) PolyRaw.id (singleton (snd.comp snd))
  refine pair fst (pair ?_ (snd.comp snd))
  exact listMap (h := fun i : JobShopSchedulingInstance => i.2.1)
    (f := fun _ l => l.map fun t => [t.2]) (snd.comp fst) (snd.comp job)

private theorem singletonShop_wellFormed {i : JobShopSchedulingInstance}
    (h : RestrictedWellFormed i) : WellFormed (singletonShop i) := by
  refine ⟨h.1.2.1, ?_⟩
  simp only [IsMPMInstance, singletonShop, List.forall_mem_map]
  simpa using And.intro h.1.1.2.1 h.1.1.2.2.1

private theorem singletonShop_feasible {i : JobShopSchedulingInstance}
    (h : RestrictedWellFormed i) :
    JobShopSchedulingFeasible i ↔ UnitMultiPurposeJobShopMakespanFeasible (singletonShop i) := by
  have unit (t : Task i) : taskLength i t = 1 :=
    h.2 _ (List.get_mem _ t.1) _ (List.get_mem _ t.2)
  -- Both maps preserve the job and the position within the job.
  let J : Fin i.2.1.length ≃ Fin (singletonShop i).2.1.length := finCongr (by simp [singletonShop])
  have len (j) : (i.2.1.get j).length = ((singletonShop i).2.1.get (J j)).length := by
    simp only [singletonShop, List.get_eq_getElem, List.getElem_map, List.length_map]
    rfl
  let K (j) := finCongr (len j)
  let e : Task i ≃ Operation (singletonShop i) :=
    { toFun := fun t => ⟨J t.1, K t.1 t.2⟩
      invFun := fun t => ⟨J.symm t.1, (K (J.symm t.1)).symm t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hel (t) : eligible (singletonShop i) t = [taskProcessor i (e.symm t)] := by
    simp only [eligible, singletonShop, taskProcessor, List.get_eq_getElem, List.getElem_map]
    rfl
  constructor
  · rintro ⟨σ, hinj, -, hnext, hlast⟩
    refine ⟨taskProcessor i ∘ e.symm, σ ∘ e.symm, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro t
      rw [hel]
      exact List.mem_singleton_self _
    · exact fun t u hp hs => e.symm.injective (hinj _ _ hp hs)
    · intro j k k' hk
      have hn := hnext (J.symm j) ((K _).symm k) ((K _).symm k') hk
      rw [unit] at hn
      exact hn
    · intro j k hk
      have hd := hlast (J.symm j) ((K _).symm k) (hk.trans (len (J.symm j)).symm)
      rw [unit] at hd
      exact hd
  · rintro ⟨μ, σ, ⟨hm, hinj, hnext⟩, hlast⟩
    have forced (t : Task i) : μ (e t) = taskProcessor i t := by
      simpa only [hel, List.mem_singleton, e.symm_apply_apply] using hm (e t)
    refine ⟨σ ∘ e, ?_, ?_, ?_, ?_⟩
    · intro t u hp hs
      exact e.injective (hinj _ _ ((forced t).trans (hp.trans (forced u).symm)) hs)
    · intro t u _ hlt
      rw [unit]
      exact hlt
    · intro j k k' hk
      rw [unit]
      exact hnext (J j) (K j k) (K j k') hk
    · intro j k hk
      rw [unit]
      exact hlast (J j) (K j k) (hk.trans (len j))

/-- **SAT reduces to MULTIPURPOSE-MACHINE JOB SHOP `JMPM3|p_ij=1|C_max`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS18], comment; Lenstra and
Rinnooy Kan (1979); Brucker and Knust, scheduling classification, class `mpm_shop`. -/
public theorem satDec_polyManyOneRed_unitMultiPurposeJobShopMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitMultiPurposeJobShopMakespanDec := by
  obtain ⟨f, hf, h⟩ := exists_satDec_reduction_wellFormed
  obtain ⟨g, hg, hgenc⟩ := polySingletonShop
  refine ⟨g ∘ f, hf.comp hg, fun x => ?_⟩
  obtain ⟨⟨i, hx, hi⟩, heq⟩ := h x
  rw [heq, Function.comp_apply, hx, hgenc]
  apply Bool.eq_iff_iff.mpr
  simp only [threeProcessorUnitJobShopDec, unitMultiPurposeJobShopMakespanDec,
    bitDecode_bitEncode, decide_eq_true_eq, hi, singletonShop_wellFormed hi,
    singletonShop_feasible hi]

end MetaMathlibExt.Complexity.NPComplete.UnitMultiPurposeJobShopMakespan
