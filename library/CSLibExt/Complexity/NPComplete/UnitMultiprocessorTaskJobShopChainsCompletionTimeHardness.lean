/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopChainsCompletionTimeDefs
import CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopChainsCompletionTimeSatDecPolyManyOneRedMultiPurposeUnitJobShopChainsCompletionTime
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin

/-!
# SAT reduces to unit multiprocessor-task job shops with chains and total completion time

The two-machine reduction for multipurpose jobs produces only singleton eligibility lists.
Requiring all processors on such a list is the same as choosing one. Dropping the explicit
unit durations therefore preserves the schedules, including their job completion times.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopChainsCompletionTime

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode)
open Cslib.Complexity.PolynomialEncoding (PolyRaw)
open MultiPurposeUnitJobShopChainsCompletionTime
  (MultiPurposeUnitJobShopChainsCompletionTimeInstance
  MultiPurposeUnitJobShopChainsCompletionTimeFeasible multiPurposeUnitJobShopChainsCompletionTimeDec
  exists_satDec_reduction_singleton)
open MultiPurposeJobShopThreeJobs (Operation eligible opLength)

private abbrev Source := MultiPurposeUnitJobShopChainsCompletionTimeInstance

private def requireAll (i : Source) : UnitMultiprocessorTaskJobShopChainsCompletionTimeInstance :=
  ((i.1.1, i.1.2.1.map (List.map Prod.snd), i.1.2.2), i.2)

private theorem polyRequireAll : PolyRaw requireAll := by
  have jobs : PolyRaw (fun i : Source => i.1.2.1) := .comp (.comp .fst .snd) .fst
  have row : PolyRaw (fun l : List (ℕ × List ℕ) => l.map Prod.snd) :=
    PolyRaw.listMap (f := fun _ => Prod.snd) .id (.comp .snd .snd)
  have rows := jobs.listMap (f := fun _ => List.map Prod.snd) (.comp .snd row)
  exact .pair (.pair (.comp .fst .fst) (.pair rows (.comp (.comp .fst .snd) .snd))) .snd

private theorem formed_requireAll {i : Source}
    (h : MultiPurposeUnitJobShopChainsCompletionTime.WellFormed i) : WellFormed (requireAll i) := by
  obtain ⟨hi, -, hb, ht, hh, hc⟩ := h
  refine ⟨?_, ?_, ht, hh, ?_⟩
  · simpa only [requireAll, UnitMultiprocessorTaskJobShopMakespan.WellFormed,
      UnitMultiPurposeJobShopMakespan.IsMPMInstance, MultiPurposeJobShopThreeJobs.MPMWellFormed,
      List.forall_mem_map, ne_eq, List.map_eq_nil_iff] using hi
  · simpa only [requireAll, List.length_map] using hb
  · let f : Fin (requireAll i).1.2.1.length ≃ Fin i.1.2.1.length := finCongr (by simp [requireAll])
    intro j hj
    exact hc (f j) (Relation.TransGen.lift f (fun _ _ h => h) j j hj)

private theorem feasible_iff {i : Source}
    (hw : MultiPurposeUnitJobShopChainsCompletionTime.WellFormed i)
    (hs : ∀ t, ∃ M, eligible i.1 t = [M]) :
    MultiPurposeUnitJobShopChainsCompletionTimeFeasible i ↔
      UnitMultiprocessorTaskJobShopChainsCompletionTimeFeasible (requireAll i) := by
  choose m hm using hs
  have unit (t : Operation i.1) : opLength i.1 t = 1 :=
    hw.2.1 _ (List.get_mem _ t.1) _ (List.get_mem _ t.2)
  -- Both index changes preserve the underlying job and position numbers.
  let f : Fin i.1.2.1.length ≃ Fin (requireAll i).1.2.1.length := finCongr (by simp [requireAll])
  have len (j : Fin i.1.2.1.length) :
      (i.1.2.1.get j).length = ((requireAll i).1.2.1.get (f j)).length := by
    simp only [requireAll, List.get_eq_getElem, List.getElem_map, List.length_map]
    rfl
  let g (j) := finCongr (len j)
  let e : Operation i.1 ≃ UnitMultiPurposeJobShopMakespan.Operation (requireAll i).1 :=
    Equiv.sigmaCongr f g
  have req (t : Operation i.1) :
      UnitMultiPurposeJobShopMakespan.eligible (requireAll i).1 (e t) = [m t] := by
    rw [← hm]
    simp only [UnitMultiPurposeJobShopMakespan.eligible, requireAll, eligible,
      List.get_eq_getElem, List.getElem_map]
    rfl
  constructor
  · rintro ⟨a, s, ⟨ha, hsep, hj⟩, harc, C, hc, hsum⟩
    have forced (t) : a t = m t := by simpa [hm] using ha t
    refine ⟨s ∘ e.symm, ⟨?_, ?_⟩, ?_, C ∘ f.symm, ?_, ?_⟩
    · intro t u hne hshare
      obtain ⟨t, rfl⟩ := e.surjective t
      obtain ⟨u, rfl⟩ := e.surjective u
      have he : a t = a u := by simpa [req, ← forced] using hshare
      have h := hsep t u (fun h => hne (congrArg e h)) he
      rw [unit, unit] at h
      exact ne_iff_lt_or_gt.mpr (h (by decide) (by decide))
    · intro j k l hk
      have h := hj (f.symm j) ((g (f.symm j)).symm k) ((g (f.symm j)).symm l) hk
      rw [unit] at h
      exact h
    · intro j l h k k' hk hk'
      have h' := harc (f.symm j) (f.symm l) h ((g (f.symm j)).symm k)
        ((g (f.symm l)).symm k') (hk.trans (len (f.symm j)).symm) hk'
      rw [unit] at h'
      exact h'
    · intro j k hk
      have h := hc (f.symm j) ((g (f.symm j)).symm k) (hk.trans (len (f.symm j)).symm)
      rw [unit] at h
      exact h
    · exact (Equiv.sum_comp f.symm C).trans_le hsum
  · rintro ⟨s, ⟨hsep, hj⟩, harc, C, hc, hsum⟩
    refine ⟨m, s ∘ e, ⟨fun t => by simp [hm], ?_, ?_⟩, ?_, C ∘ f, ?_, ?_⟩
    · intro t u hne he _ _
      have h := hsep (e t) (e u) (e.injective.ne hne) (by simp [req, he])
      rw [unit, unit]
      exact lt_or_gt_of_ne h
    · intro j k l hk
      rw [unit]
      exact hj (f j) (g j k) (g j l) hk
    · intro j l h k k' hk hk'
      rw [unit]
      exact harc (f j) (f l) h (g j k) (g l k') (hk.trans (len j)) hk'
    · intro j k hk
      rw [unit]
      exact hc (f j) (g j k) (hk.trans (len j))
    · exact (Equiv.sum_comp f C).trans_le hsum

/-- **SAT reduces to MULTIPROCESSOR-TASK JOB SHOP `JMPT2|chains;p_ij=1|ΣC_i`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Timkovsky (1998); Brucker and Knust, scheduling
classification, class `mpt_shop`; Brucker (2007), Chapter 11. -/
public theorem satDec_polyManyOneRed_unitMultiprocessorTaskJobShopChainsCompletionTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitMultiprocessorTaskJobShopChainsCompletionTimeDec := by
  obtain ⟨f, hp, hf⟩ := exists_satDec_reduction_singleton
  obtain ⟨g, hq, hg⟩ := polyRequireAll
  refine ⟨g ∘ f, hp.comp hq, fun x => ?_⟩
  obtain ⟨hd, i, hi, hw, hs⟩ := hf x
  rw [hd, Function.comp_apply, hi, hg]
  apply Bool.eq_iff_iff.mpr
  simp only [multiPurposeUnitJobShopChainsCompletionTimeDec,
    unitMultiprocessorTaskJobShopChainsCompletionTimeDec, bitDecode_bitEncode, decide_eq_true_eq,
    hw, formed_requireAll hw, true_and, feasible_iff hw hs]

end MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopChainsCompletionTime
