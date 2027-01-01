/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsLateJobsDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Nat.Count

/-!
# NP membership for the two-machine MPM flow shop with unit chains

A certificate lists, for every job and stage, the start time and the machine of the operation. The
check `check (i, T)` runs on the decoded instance `i` and the decoded certificate `T`. It asks that
`i` is well formed, except that the arcs may form a cycle, that the listed operations form a
schedule that obeys the arcs, and that at most as many jobs as the bound of `i` allows are late. The
arcs of an accepted instance form no cycle, because the start times increase along them. An entry
that `T` leaves out counts as `(0, 0)`, so the check asks nothing about the shape of `T`.

A well-formed feasible instance whose encoding has `X` bits has an accepted certificate of at most
`(2 X + 1) ^ 3` bits: replacing every start time of a schedule by the number of smaller start times
in use keeps the schedule valid and delays no job. Membership in NP follows from
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.

* `mpmFlowShopTwoMachinesUnitChainsLateJobs_mem_NP`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsLateJobs

open MetaMathlibExt BitstringEncoding
open MPMOpenShopTwoMachinesUnitChainsLateJobs
  (MPMOpenShopTwoMachinesUnitChainsLateJobsInstance WellFormed)
open MultipurposeFlowShopPrecedenceMakespan
  (IsMPMFlowShopSchedule IsPrecedenceSchedule Prec StagesWellFormed completionTime)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Instance := MPMOpenShopTwoMachinesUnitChainsLateJobsInstance

/-- For each job, the list of the start times and the machines of its operations by stage. -/
private abbrev Certificate := List (List (ℕ × ℕ))

/-- The start time and the machine that `T` lists for job `j` and stage `s`, or `(0, 0)` when there
is none. -/
private def entry (T : Certificate) (j s : ℕ) : ℕ × ℕ := (T.getD j []).getD s (0, 0)

/-- The test that two lists have the same elements. -/
private def sameSet (a b : List ℕ) : Bool :=
  a.all (fun k => decide (k ∈ b)) && b.all fun k => decide (k ∈ a)

/-- The test that an instance is well formed, except that the arcs may form a cycle. -/
private def shape (i : Instance) : Bool :=
  !i.1.isEmpty && i.1.all (fun M => M.all fun k => decide (k < 2)) &&
    decide (i.1.Pairwise fun a b => (!sameSet a b) = true) && i.1.all (fun M => !M.isEmpty) &&
    decide (i.2.2.1.dedup = i.2.2.1) && i.2.2.1.all fun a =>
      decide (a.1 < i.2.1.length) && decide (a.2 < i.2.1.length) && i.2.2.1.all fun b =>
        decide (a = b) || !decide (a.1 = b.1) && !decide (a.2 = b.2)

/-- The check of a certificate `z.2` against a decoded instance `z.1`. It asks that `z.1` is well
formed, except that the arcs may form a cycle, that at most as many jobs as the bound of `z.1`
allows have an operation starting at or after the due date, that every operation runs on a machine
of its stage, that no two operations have the same start time and machine, and that an operation
starts before the next one of its job and before all operations of the successors of its job. -/
private def check (z : Instance × Certificate) : Bool :=
  shape z.1 && decide (((List.range z.1.2.1.length).filter fun j => (List.range z.1.1.length).any
      fun s => decide (z.1.2.1.getD j 0 ≤ (entry z.2 j s).1)).length ≤ z.1.2.2.2) &&
    (List.range z.1.2.1.length).all fun j => (List.range z.1.1.length).all fun s =>
      decide ((entry z.2 j s).2 ∈ z.1.1.getD s []) &&
        (List.range z.1.2.1.length).all fun k => (List.range z.1.1.length).all fun t =>
          (decide (j = k ∧ s = t) || !decide (entry z.2 j s = entry z.2 k t)) &&
            (!(decide (j = k ∧ s + 1 = t) || decide ((j, k) ∈ z.1.2.2.1)) ||
              decide ((entry z.2 j s).1 < (entry z.2 k t).1))

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw check := by
  have h : PolyRaw fun z : Instance × Certificate =>
      decide (z.1.1.Pairwise fun a b => (!sameSet a b) = true) :=
    PolyRaw.listPairwise (by fun_prop) (by unfold sameSet; fun_prop)
  unfold check shape entry
  fun_prop

/-- The test `shape i` passes exactly when the stages of `i` are well formed with nonempty machine
sets and the arcs of `i` are distinct pairs of jobs, no two of them with the same first or the same
second job. -/
private theorem shape_iff {i : Instance} : shape i = true ↔
    StagesWellFormed 2 i.1 ∧ (∀ M ∈ i.1, M ≠ []) ∧ i.2.2.1.Nodup ∧
      ∀ a ∈ i.2.2.1, (a.1 < i.2.1.length ∧ a.2 < i.2.1.length) ∧
        ∀ b ∈ i.2.2.1, a = b ∨ a.1 ≠ b.1 ∧ a.2 ≠ b.2 := by
  have h (a b : List ℕ) : sameSet a b = true ↔ a.toFinset = b.toFinset := by
    simp [sameSet, Finset.Subset.antisymm_iff, Finset.subset_iff]
  simp [shape, StagesWellFormed, List.dedup_eq_self, List.Nodup, List.pairwise_map, ← h, and_assoc]

/-- Start times `σ` and machines `a` of unit operations on two machines form a schedule obeying the
arcs `es` exactly when every operation runs on a machine of its stage, no two operations have the
same start time and machine, and an operation starts before the next one of its job and before all
operations of the successors of its job. -/
private theorem schedule_iff {n : ℕ} {μ : List (List ℕ)} {es : List (ℕ × ℕ)}
    {σ : Fin n → Fin μ.length → ℕ} {a : Fin n → Fin μ.length → Fin 2} :
    IsPrecedenceSchedule 2 μ es σ a ↔ (∀ j s, (a j s).val ∈ μ.get s) ∧ ∀ j s k t,
      ((j = k ∧ s = t) ∨ (σ j s, (a j s).val) ≠ (σ k t, (a k t).val)) ∧
        ((j = k ∧ s.val + 1 = t) ∨ Prec es j k → σ j s < σ k t) := by
  simp only [IsPrecedenceSchedule, IsMPMFlowShopSchedule, completionTime, Finset.sup_le_iff,
    Finset.mem_univ, true_implies, Nat.Ico_succ_singleton, Finset.disjoint_singleton,
    Nat.succ_le_iff, and_assoc, ne_eq, Prod.mk.injEq, Fin.val_inj]
  refine and_congr_right fun _ => ⟨fun ⟨h₁, h₂, h₃⟩ j s k t => ⟨?_, ?_⟩, fun h => ⟨?_, ?_, ?_⟩⟩
  · have := h₂ j s k t
    tauto
  · rintro (⟨rfl, hs⟩ | hp)
    · have ht : t = ⟨s.val + 1, hs ▸ t.isLt⟩ := Fin.ext hs.symm
      exact ht ▸ h₁ j s _
    · exact h₃ j k hp t s
  · exact fun j s hs => (h j s j ⟨s + 1, hs⟩).2 (.inl ⟨rfl, rfl⟩)
  · intro j s k t
    have := (h j s k t).1
    tauto
  · exact fun j k hp t s => (h j s k t).2 (.inr hp)

private theorem check_iff {i : Instance} {T : Certificate} : check (i, T) = true ↔
    shape i = true ∧ (Finset.univ.filter fun j : Fin i.2.1.length =>
        ∃ s : Fin i.1.length, i.2.1.get j ≤ (entry T j s).1).card ≤ i.2.2.2 ∧
      (∀ (j : Fin i.2.1.length) (s : Fin i.1.length), (entry T j s).2 ∈ i.1.get s) ∧
      ∀ (j : Fin i.2.1.length) (s : Fin i.1.length) (k : Fin i.2.1.length) (t : Fin i.1.length),
        ((j = k ∧ s = t) ∨ entry T j s ≠ entry T k t) ∧
          ((j = k ∧ s.val + 1 = t) ∨ Prec i.2.2.1 j k → (entry T j s).1 < (entry T k t).1) := by
  have hc (p : ℕ → Bool) : ((List.range i.2.1.length).filter p).length =
      (Finset.univ.filter fun j : Fin i.2.1.length => p j = true).card := by
    rw [← List.map_coe_finRange_eq_range, List.filter_map, List.length_map]
    rfl
  have hd (j : Fin i.2.1.length) : i.2.1.get j = i.2.1.getD j 0 := by simp
  have hμ (s : Fin i.1.length) : i.1.get s = i.1.getD s [] := by simp
  simp only [check, hc, hd, hμ, Prec, Fin.ext_iff, Fin.forall_iff, Fin.exists_iff, exists_prop,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.all_eq_true,
    List.any_eq_true, List.mem_range, decide_eq_true_eq, forall_and, and_assoc, ← imp_iff_not_or,
    ne_eq]

/-- **Soundness.** An instance with an accepted certificate is well formed and feasible. -/
private theorem check_sound {i : Instance} {T : Certificate} (h : check (i, T) = true) :
    WellFormed i ∧ MPMFlowShopTwoMachinesUnitChainsLateJobsFeasible i := by
  obtain ⟨hw, hK, hm, hs⟩ := check_iff.1 h
  obtain ⟨hμ, hne, hd, he⟩ := shape_iff.1 hw
  refine ⟨⟨hμ, hne, hd, fun a ha => (he a ha).1, fun a ha b hb hab => ?_, fun a ha b hb hab => ?_,
    fun j hj => ?_⟩, fun j s => (entry T j s).1, fun j s => ⟨(entry T j s).2,
      hμ.2.1 _ (List.get_mem _ s) _ (hm j s)⟩, schedule_iff.2 ⟨hm, hs⟩, ?_⟩
  · exact ((he a ha).2 b hb).resolve_right fun h => h.1 hab
  · exact ((he a ha).2 b hb).resolve_right fun h => h.2 hab
  · have hr : 0 < i.1.length := List.length_pos_iff.2 hμ.1
    -- The start times at the first stage increase along the arcs.
    have hl := hj.lift (p := (· < ·)) (fun j => (entry T j 0).1) fun a b hab =>
      (hs ⟨a, (he _ hab).1.1⟩ ⟨0, hr⟩ ⟨b, (he _ hab).1.2⟩ ⟨0, hr⟩).2 (.inr hab)
    simp [Relation.transGen_eq_self, Function.onFun] at hl
  · simpa [completionTime, Finset.lt_sup_iff, Nat.lt_succ_iff] using hK

/-- **Completeness.** A well-formed feasible instance has an accepted certificate whose encoding has
at most `(2 X + 1) ^ 3` bits, where `X` is the length of the encoding of the instance. -/
private theorem check_complete {i : Instance} (hw : WellFormed i)
    (hf : MPMFlowShopTwoMachinesUnitChainsLateJobsFeasible i) : ∃ T, check (i, T) = true ∧
      (bitEncode T).length ≤ (2 * (bitEncode i).length + 1) ^ 3 := by
  obtain ⟨σ, a, hs, hK⟩ := hf
  obtain ⟨hm, hs⟩ := schedule_iff.1 hs
  -- Replace each start time by the number of smaller start times.
  let used := Finset.univ.image fun q : Fin i.2.1.length × Fin i.1.length => σ q.1 q.2
  let τ j s := Nat.count (· ∈ used) (σ j s)
  have hu j s : σ j s ∈ used := Finset.mem_image_of_mem _ (Finset.mem_univ (j, s))
  have hτ j s : τ j s ≤ i.2.1.length * i.1.length := by
    refine (Nat.count_eq_card_filter_range _ _).trans_le ?_
    refine (Finset.card_le_card fun t ht => (Finset.mem_filter.1 ht).2).trans ?_
    exact Finset.card_image_le.trans (by simp)
  let T : Certificate := List.ofFn fun j => List.ofFn fun s => (τ j s, (a j s).val)
  have hT (j : Fin i.2.1.length) (s : Fin i.1.length) : entry T j s = (τ j s, (a j s).val) := by
    simp [entry, T]
  obtain ⟨hμ, hne, hd, hb, h₁, h₂, -⟩ := hw
  refine ⟨T, check_iff.2 ⟨shape_iff.2 ⟨hμ, hne, hd, fun x hx => ⟨hb x hx, fun y hy => ?_⟩⟩, ?_,
    ?_, fun j s k t => ?_⟩, ?_⟩
  · have := h₁ x hx y hy
    have := h₂ x hx y hy
    tauto
  · refine (Finset.card_le_card <| Finset.monotone_filter_right _ fun j _ => ?_).trans hK
    simp only [hT, completionTime, Finset.lt_sup_iff, Finset.mem_univ, true_and, Nat.lt_succ_iff]
    exact Exists.imp fun s hs => hs.trans (Nat.count_le _)
  · simpa [hT] using hm
  · rw [hT, hT]
    refine ⟨(hs j s k t).1.imp_right fun h e => h ?_,
      fun h => Nat.count_strict_mono (hu j s) ((hs j s k t).2 h)⟩
    rw [Prod.mk.injEq] at e ⊢
    exact ⟨Nat.count_injective (hu j s) (hu k t) e.1, e.2⟩
  · have hX : i.1.length + i.2.1.length ≤ (bitEncode i).length := by
      have := PolyRaw.length_le_encode_list i.1
      have := PolyRaw.length_le_encode_list i.2.1
      rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod i.2]
      omega
    have hl {α : Type} [BitstringEncoding α] {n B : ℕ} (f : Fin n → α)
        (h : n ≤ (bitEncode i).length) (hf : ∀ j, (bitEncode (f j)).length ≤ B) :
        (bitEncode (List.ofFn f)).length ≤ (bitEncode i).length * (2 * B + 1) :=
      (PolyRaw.length_encode_list_le _ B (by simpa using hf)).trans
        (Nat.mul_le_mul_right _ (by simpa using h))
    have ho j s : (bitEncode (τ j s, (a j s).val)).length ≤ 2 * (bitEncode i).length + 2 := by
      have h₁ : (τ j s).size ≤ (bitEncode i).length := by
        refine (Nat.size_le.2 ?_).trans hX
        rw [pow_add, mul_comm]
        exact (hτ j s).trans_lt (Nat.mul_lt_mul'' Nat.lt_two_pow_self Nat.lt_two_pow_self)
      have h₂ : (a j s).val.size ≤ 1 := Nat.size_le.2 (a j s).isLt
      simp only [BinaryNatEncoding.bitEncode_pair_nat_length]
      omega
    have := hl _ (by omega) fun j => hl _ (by omega) (ho j)
    nlinarith

/-- **MPM FLOW SHOP FMPM2|chains;p_ij=1|ΣU_i belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem mpmFlowShopTwoMachinesUnitChainsLateJobs_mem_NP :
    mpmFlowShopTwoMachinesUnitChainsLateJobsDec ∈ Cslib.Complexity.NP
    := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_list cl) (polyCanonical_prod cl (polyCanonical_prod cp cn)))
    (polyDecodable_prod (polyDecodable_list dl) (polyDecodable_prod dl (polyDecodable_prod dp dn)))
    (polyCanonical_list cp) (polyDecodable_list dp)
    (P := fun i => WellFormed i ∧ MPMFlowShopTwoMachinesUnitChainsLateJobsFeasible i)
    (fun x => ?_) polyRaw_check (fun i T => check_sound) ((2 * Polynomial.X + 1) ^ 3)
    fun i h => by simpa using check_complete h.1 h.2
  unfold mpmFlowShopTwoMachinesUnitChainsLateJobsDec
  cases bitDecode (α := Instance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsLateJobs
