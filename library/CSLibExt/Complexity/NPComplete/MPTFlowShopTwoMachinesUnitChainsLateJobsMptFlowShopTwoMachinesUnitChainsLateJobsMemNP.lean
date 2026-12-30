/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsLateJobsDefs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Count

/-!
# MPT flow-shop membership in NP

The certificate for `mptFlowShopTwoMachinesUnitChainsLateJobs_mem_NP` is a table of start times. For
a yes-instance, the table built here replaces every start time of a schedule with at most `K` late
jobs by the number of occupied times before it.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsLateJobs

open MPMOpenShopTwoMachinesUnitChainsLateJobs (MPMOpenShopTwoMachinesUnitChainsLateJobsInstance)
open F3UnitChainsLateJobs (ChainsWellFormed)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultiprocessorTaskFlowShopPrecedenceMakespan (IsMPTPrecedenceSchedule)

section Helpers

open ComplexityTheory BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity

private abbrev Instance := MPMOpenShopTwoMachinesUnitChainsLateJobsInstance

/-- The entry of the table `T` for job `j` and stage `s`, or `0` when there is none. -/
private def start (T : List (List ℕ)) (j s : ℕ) : ℕ := (T.getD j []).getD s 0

/-- The test of a table `z.2` of start times for the instance `z.1`, which lists the machine sets of
the stages, the due dates, the arcs and the bound `K`. -/
private def check (z : Instance × List (List ℕ)) : Bool :=
  -- There is a stage, the machine indices are below `2`, and no two stages have equal machine sets.
  (!z.1.1.isEmpty && ((z.1.1.all fun M => M.all fun k => decide (k < 2)) &&
    decide (z.1.1.Pairwise fun M N => (!(M.all (· ∈ N) && N.all (· ∈ M))) = true))) &&
  -- The arcs are distinct, join listed jobs, and no two share a source or a target.
  ((decide (z.1.2.2.1.dedup = z.1.2.2.1) && z.1.2.2.1.all fun a =>
    decide (a.1 < z.1.2.1.length) && decide (a.2 < z.1.2.1.length) && z.1.2.2.1.all fun b =>
      (!decide (a.1 = b.1) || decide (a = b)) && (!decide (a.2 = b.2) || decide (a = b))) &&
  -- The operations of a job run in stage order.
  ((((List.range z.1.2.1.length).all fun j => (List.range z.1.1.length).all fun s =>
      !decide (s + 1 < z.1.1.length) || decide (start z.2 j s < start z.2 j (s + 1))) &&
    -- Two different operations whose machine sets meet start at different times.
    ((List.range z.1.2.1.length).all fun j => (List.range z.1.1.length).all fun s =>
      (List.range z.1.2.1.length).all fun k => (List.range z.1.1.length).all fun t =>
        decide ((j, s) = (k, t)) || !((z.1.1.getD s []).any fun m => m ∈ z.1.1.getD t []) ||
          !decide (start z.2 j s = start z.2 k t)) &&
    -- Every operation of the source of an arc starts before every operation of its target.
    z.1.2.2.1.all fun a => (List.range z.1.1.length).all fun s =>
      (List.range z.1.1.length).all fun t => decide (start z.2 a.1 s < start z.2 a.2 t)) &&
  -- At most `K` jobs have an operation that starts at or after the due date.
  decide (((List.range z.1.2.1.length).filter fun j => (List.range z.1.1.length).any fun s =>
    decide (z.1.2.1.getD j 0 ≤ start z.2 j s)).length ≤ z.1.2.2.2)))

attribute [local fun_prop] PolyRaw.le PolyRaw.listPairwise in
private theorem polyRaw_check : PolyRaw check := by
  unfold check start
  fun_prop

-- The test does not look for cycles of arcs; `sound` excludes them.
private theorem check_iff (i : Instance) (T : List (List ℕ)) : check (i, T) = true ↔
    StagesWellFormed 2 i.1 ∧ (i.2.2.1.Nodup ∧
      (∀ a ∈ i.2.2.1, a.1 < i.2.1.length ∧ a.2 < i.2.1.length) ∧
      (∀ a ∈ i.2.2.1, ∀ b ∈ i.2.2.1, a.1 = b.1 → a = b) ∧
      ∀ a ∈ i.2.2.1, ∀ b ∈ i.2.2.1, a.2 = b.2 → a = b) ∧
    IsMPTPrecedenceSchedule i.1 i.2.2.1
      (fun (j : Fin i.2.1.length) (s : Fin i.1.length) => start T j s) ∧
    (Finset.univ.filter fun j : Fin i.2.1.length => i.2.1.get j <
      completionTime (fun _ _ => 1) (fun j (s : Fin i.1.length) => start T j s) j).card ≤
        i.2.2.2 := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, List.mem_range, List.dedup_eq_self]
  refine and_congr ?_ ((and_congr_left' ?_).trans (and_congr_right fun ha =>
    and_congr (and_congr (and_congr ?_ ?_) ?_) ?_))
  · rw [List.isEmpty_eq_false_iff, StagesWellFormed, List.Nodup, List.pairwise_map]
    refine and_congr_right' (and_congr_right' (iff_of_eq (congrArg (List.Pairwise · _) ?_)))
    ext M N
    simp [Finset.Subset.antisymm_iff, Finset.subset_iff]
  · grind
  · simp only [Fin.forall_iff]
    grind
  · simp only [Fin.forall_iff, Nat.Ico_succ_singleton, Finset.disjoint_singleton]
    refine forall₂_congr fun j _ => forall₂_congr fun s hs => forall₂_congr fun k _ =>
      forall₂_congr fun t ht => ?_
    simp only [List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ ht]
    grind
  · simp only [completionTime, Finset.sup_le_iff]
    exact ⟨fun h j k hjk t s _ => h _ hjk s s.2 t t.2, fun h a hm s hs t ht =>
      h ⟨a.1, (ha.2.1 a hm).1⟩ ⟨a.2, (ha.2.1 a hm).2⟩ hm ⟨t, ht⟩ ⟨s, hs⟩ (Finset.mem_univ _)⟩
  · rw [← Finset.card_map Fin.valEmbedding,
      ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    refine iff_of_eq (congrArg (Finset.card · ≤ _) ?_)
    ext j
    by_cases hj : j < i.2.1.length <;>
      simp [completionTime, Finset.lt_sup_iff, Fin.exists_iff, hj]

private theorem sound {i : Instance} {T : List (List ℕ)} (h : check (i, T) = true) :
    WellFormed i ∧ MPTFlowShopTwoMachinesUnitChainsLateJobsFeasible i := by
  obtain ⟨hw, ⟨hnd, hb, hsrc, hdst⟩, hσ, hK⟩ := (check_iff i T).mp h
  have hr := List.length_pos_iff.mpr hw.1
  refine ⟨⟨hw, hnd, hb, hsrc, hdst, fun j hj => lt_irrefl (start T j 0) ?_⟩, _, hσ, hK⟩
  -- Along an arc the start times of the first stage increase.
  have := hj.lift (p := (· < ·)) (start T · 0) fun a b hab => Finset.sup_le_iff.mp
    (hσ.2 ⟨a, (hb _ hab).1⟩ ⟨b, (hb _ hab).2⟩ hab ⟨0, hr⟩) ⟨0, hr⟩ (Finset.mem_univ _)
  rwa [Relation.transGen_eq_self] at this

-- Replacing every start time of a schedule by the number of occupied times before it gives a
-- schedule in which no operation starts later.
private theorem compress (i : Instance) {σ : Fin i.2.1.length → Fin i.1.length → ℕ}
    (hσ : IsMPTPrecedenceSchedule i.1 i.2.2.1 σ) :
    ∃ τ : Fin i.2.1.length → Fin i.1.length → ℕ, IsMPTPrecedenceSchedule i.1 i.2.2.1 τ ∧
      (∀ j s, τ j s ≤ i.2.1.length * i.1.length) ∧ ∀ j s, τ j s ≤ σ j s := by
  classical
  let U : Finset ℕ := Finset.univ.image fun p : Fin i.2.1.length × Fin i.1.length => σ p.1 p.2
  have hU j s : σ j s ∈ U := Finset.mem_image.mpr ⟨(j, s), Finset.mem_univ _, rfl⟩
  refine ⟨fun j s => Nat.count (· ∈ U) (σ j s), ⟨⟨fun j s hs =>
    Nat.count_strict_mono (hU j s) (hσ.1.1 j s hs), fun j s k t hne hm => ?_⟩, fun j k ha t =>
    Finset.sup_le_iff.mpr fun s hs => Nat.count_strict_mono (hU j s)
      ((Finset.sup_le_iff.mp (hσ.2 j k ha t)) s hs)⟩, fun j s => ?_, fun j s => Nat.count_le _⟩
  · have h := hσ.1.2 j s k t hne hm
    simp only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] at h ⊢
    exact fun he => h (Nat.count_injective (hU j s) (hU k t) he)
  · refine (Nat.count_le_card U.finite_toSet _).trans ?_
    simpa using Finset.card_image_le (s := Finset.univ)
      (f := fun p : Fin i.2.1.length × Fin i.1.length => σ p.1 p.2)

-- The table that `complete` builds has polynomially bounded encoded length.
private theorem complete {i : Instance}
    (h : WellFormed i ∧ MPTFlowShopTwoMachinesUnitChainsLateJobsFeasible i) :
    ∃ T, check (i, T) = true ∧ (bitEncode T).length ≤ (bitEncode i).length *
      (2 * ((bitEncode i).length * (2 * (bitEncode i).length ^ 2 + 1)) + 1) := by
  obtain ⟨⟨hw, hnd, hb, hsrc, hdst, -⟩, σ, hσ, hK⟩ := h
  obtain ⟨τ, hτ, hle, hτσ⟩ := compress i hσ
  have hT : (fun (j : Fin i.2.1.length) (s : Fin i.1.length) =>
      start (List.ofFn fun j => List.ofFn (τ j)) j s) = τ := by
    ext j s
    simp [start]
  refine ⟨List.ofFn fun j => List.ofFn (τ j), (check_iff i _).mpr
    ⟨hw, ⟨hnd, hb, hsrc, hdst⟩, hT.symm ▸ hτ, hT.symm ▸ (Finset.card_le_card ?_).trans hK⟩, ?_⟩
  · exact Finset.monotone_filter_right _ fun j _ hj =>
      hj.trans_le (Finset.sup_mono_fun fun s _ => Nat.add_le_add_right (hτσ j s) 1)
  · have hn : i.2.1.length ≤ (bitEncode i).length ∧ i.1.length ≤ (bitEncode i).length := by
      have h₁ := PolyRaw.length_le_encode_list i.1
      have h₂ := PolyRaw.length_le_encode_list i.2.1
      rw [PolyRaw.encode_prod i, PolyRaw.encode_prod i.2]
      simp only [List.length_append, length_delimit]
      omega
    refine (PolyTimeKit.length_bitEncode_list_le
      (m := i.1.length * (2 * (i.2.1.length * i.1.length) + 1)) ?_).trans ?_
    · simp only [List.forall_mem_ofFn_iff]
      intro j
      refine (PolyTimeKit.length_bitEncode_list_le (m := i.2.1.length * i.1.length) ?_).trans_eq
        (by rw [List.length_ofFn])
      simp only [List.forall_mem_ofFn_iff, BinaryNatEncoding.length_bitEncode]
      exact fun s => (PolyTimeKit.size_le_self _).trans (hle j s)
    · rw [List.length_ofFn, pow_two]
      gcongr <;> simp [hn]

private theorem membership : mptFlowShopTwoMachinesUnitChainsLateJobsDec ∈ ComplexityTheory.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_list cl) (polyCanonical_prod cl
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn)))
    (polyDecodable_prod (polyDecodable_list dl) (polyDecodable_prod dl
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn)))
    (polyCanonical_list cl) (polyDecodable_list dl) (fun x => ?_) polyRaw_check (fun _ _ => sound)
    (.X * (2 * (.X * (2 * .X ^ 2 + 1)) + 1)) fun i hi => ?_
  · unfold mptFlowShopTwoMachinesUnitChainsLateJobsDec
    cases bitDecode (α := Instance) x <;> simp
  · simpa using complete hi

end Helpers

/-- **MPT FLOW SHOP FMPT2|chains;p_ij=1|ΣU_i belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem mptFlowShopTwoMachinesUnitChainsLateJobs_mem_NP :
    mptFlowShopTwoMachinesUnitChainsLateJobsDec ∈ Cslib.Complexity.NP
    := by
  exact membership

end MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsLateJobs
