/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsTotalTardinessDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Membership in NP for two-machine unit-chain open-shop total tardiness

* `mpmOpenShopTwoMachinesUnitChainsTotalTardiness_mem_NP`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsTotalTardiness

open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopPrecedenceSchedule)
open MPMOpenShopTwoMachinesUnitChainsLateJobs
  (MPMOpenShopTwoMachinesUnitChainsLateJobsInstance WellFormed)
open Cslib.Complexity.PolynomialEncoding FrameLoop

section Helpers

open BitstringEncoding

private abbrev Instance := MPMOpenShopTwoMachinesUnitChainsLateJobsInstance

private lemma unit_disjoint (x y : ℕ) :
    Disjoint (Finset.Ico x (x + 1)) (Finset.Ico y (y + 1)) ↔ x ≠ y := by
  simp [Nat.Ico_succ_singleton]

/-- Replace each start time by the number of occupied slots strictly before it. -/
private lemma compact {i : Instance}
    (h : MPMOpenShopTwoMachinesUnitChainsTotalTardinessFeasible i) :
    ∃ σ : Fin i.2.1.length → Fin i.1.length → ℕ,
      ∃ a : Fin i.2.1.length → Fin i.1.length → Fin 2,
        IsMPMOpenShopPrecedenceSchedule 2 i.1 i.2.2.1 σ a ∧
        (∑ j, (completionTime (fun _ _ => 1) σ j - i.2.1.get j)) ≤ i.2.2.2 ∧
        ∀ j, completionTime (fun _ _ => 1) σ j ≤ i.2.1.length * i.1.length := by
  classical
  obtain ⟨σ, a, ⟨⟨hm, hj, hc⟩, hp⟩, ht⟩ := h
  let occupied := (Finset.univ : Finset (Fin i.2.1.length × Fin i.1.length)).image
    (fun p => σ p.1 p.2)
  let rank (t : ℕ) := (occupied.filter (· < t)).card
  have hrank {x y : ℕ} (hx : x ∈ occupied) (hxy : x < y) : rank x < rank y := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro z hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
        (Finset.mem_filter.mp hz).2.trans hxy⟩
    · intro he
      have hx' : x ∈ occupied.filter (· < y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
      rw [← he] at hx'
      exact Nat.lt_irrefl x (Finset.mem_filter.mp hx').2
  have hmem (j : Fin i.2.1.length) (s : Fin i.1.length) : σ j s ∈ occupied :=
    Finset.mem_image.mpr ⟨(j, s), Finset.mem_univ _, rfl⟩
  have hne {x y : ℕ} (hx : x ∈ occupied) (hy : y ∈ occupied) (hxy : x ≠ y) :
      rank x ≠ rank y := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact (hrank hx h).ne
    · exact (hrank hy h).ne'
  have hrank_le (t : ℕ) : rank t ≤ t := by
    calc
      rank t ≤ (Finset.range t).card := Finset.card_le_card fun z hz =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hz).2
      _ = t := Finset.card_range t
  let τ j s := rank (σ j s)
  have htime j : completionTime (fun _ _ => 1) τ j ≤ completionTime (fun _ _ => 1) σ j := by
    apply Finset.sup_le
    intro s hs
    exact (Nat.add_le_add_right (hrank_le _) 1).trans (Finset.le_sup (f := fun s => σ j s + 1) hs)
  refine ⟨τ, a, ⟨⟨hm, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro j s u hsu
    exact (unit_disjoint _ _).2 (hne (hmem j s) (hmem j u)
      ((unit_disjoint _ _).1 (hj j s u hsu)))
  · intro j s k u hsu ha
    exact (unit_disjoint _ _).2 (hne (hmem j s) (hmem k u)
      ((unit_disjoint _ _).1 (hc j s k u hsu ha)))
  · intro j k hjk s
    apply Finset.sup_le
    intro u hu
    have hlt : σ j u < σ k s :=
      (Finset.le_sup (f := fun u => σ j u + 1) hu).trans (hp j k hjk s)
    exact hrank (hmem j u) hlt
  · exact (Finset.sum_le_sum fun j _ => Nat.sub_le_sub_right (htime j) _).trans ht
  · intro j
    apply Finset.sup_le
    intro s _
    have hlt : rank (σ j s) < occupied.card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro he
      have hmem' := hmem j s
      rw [← he] at hmem'
      exact Nat.lt_irrefl _ (Finset.mem_filter.mp hmem').2
    exact hlt.trans_le (by
      simpa [occupied] using (Finset.card_image_le
        (s := (Finset.univ : Finset (Fin i.2.1.length × Fin i.1.length)))
        (f := fun p => σ p.1 p.2)))

-- Each constructed job row gives a completion bound and a (start time, machine) pair per stage.
private abbrev Row := ℕ × List (ℕ × ℕ)

private def row (rs : List Row) (j : ℕ) : Row := rs.getD j default

private def operation (rs : List Row) (j s : ℕ) : ℕ × ℕ := (row rs j).2.getD s default

private def stage (i : Instance) (s : ℕ) : List ℕ := i.1.getD s []

private def dueDate (i : Instance) (j : ℕ) : ℕ := i.2.1.getD j 0

-- Test the instance and the schedule together: the completion bounds witness acyclicity
-- of the chain arcs and give an upper bound on total tardiness.
private abbrev Valid (i : Instance) (rs : List Row) : Prop :=
  (i.1 ≠ [] ∧ (∀ ms ∈ i.1, ∀ m ∈ ms, m < 2) ∧ (i.1.map List.toFinset).Nodup) ∧
  (∀ ms ∈ i.1, ms ≠ []) ∧
  i.2.2.1.Nodup ∧
  (∀ e ∈ i.2.2.1, e.1 < i.2.1.length ∧ e.2 < i.2.1.length ∧
    ∀ s : Fin i.1.length, (row rs e.1).1 ≤ (operation rs e.2 s).1) ∧
  (∀ a ∈ i.2.2.1, ∀ b ∈ i.2.2.1, a.1 = b.1 → a = b) ∧
  (∀ a ∈ i.2.2.1, ∀ b ∈ i.2.2.1, a.2 = b.2 → a = b) ∧
  (∀ j : Fin i.2.1.length, ∀ s : Fin i.1.length, (operation rs j s).1 < (row rs j).1 ∧
    (operation rs j s).2 < 2 ∧ (operation rs j s).2 ∈ stage i s) ∧
  (∀ j k : Fin i.2.1.length, ∀ s t : Fin i.1.length, ((j : ℕ) = k ∧ (s : ℕ) = t) ∨
    (((j : ℕ) ≠ k ∧ (operation rs j s).2 ≠ (operation rs k t).2) ∨
      (operation rs j s).1 ≠ (operation rs k t).1)) ∧
  (∑ j ∈ Finset.range i.2.1.length, ((row rs j).1 - dueDate i j)) ≤ i.2.2.2

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private lemma polyValid : PolyRaw (fun z : Instance × List Row => decide (Valid z.1 z.2)) := by
  -- Compare stage machine sets by mutual inclusion, without encoding finite sets.
  have hd : PolyRaw (fun z : Instance × List Row => decide (z.1.1.map List.toFinset).Nodup) := by
    refine (PolyRaw.listPairwise (h := fun z : Instance × List Row => z.1.1)
      (R := fun _ x y => decide (x.toFinset ≠ y.toFinset)) (by fun_prop) ?_).congr ?_
    · simp only [ne_eq, Finset.Subset.antisymm_iff, Finset.subset_iff, List.mem_toFinset,
        decide_not, Bool.decide_and, List.decide_forall_mem]
      fun_prop
    · intro z
      rw [decide_eq_decide]
      simp only [List.Nodup, List.pairwise_map, decide_eq_true_eq]
  have ball (n : ℕ) (p : ℕ → Prop) : (∀ j < n, p j) ↔ ∀ j ∈ List.range n, p j := by simp
  simp only [Valid, operation, row, stage, dueDate, Fin.forall_iff, ball,
    ← List.dedup_eq_self (α := ℕ × ℕ), ← List.toFinset_range, List.sum_toFinset _ List.nodup_range,
    List.decide_forall_mem, Bool.decide_and, Bool.decide_or, ne_eq, decide_not]
  simp only [imp_iff_not_or, Bool.decide_or, decide_not]
  fun_prop

private lemma stage_eq (i : Instance) (s : Fin i.1.length) : stage i s = i.1.get s := by
  simp [stage, List.getD_eq_getElem?_getD]

private lemma dueDate_eq (i : Instance) (j : Fin i.2.1.length) :
    dueDate i j = i.2.1.get j := by
  simp [dueDate, List.getD_eq_getElem?_getD]

private lemma valid_sound {i : Instance} {rs : List Row} (h : Valid i rs) :
    WellFormed i ∧ MPMOpenShopTwoMachinesUnitChainsTotalTardinessFeasible i := by
  obtain ⟨hs, hnon, ha, he, hf, hg, hj, hp, hbudget⟩ := h
  have hlt {u v : ℕ} (huv : (u, v) ∈ i.2.2.1) : (row rs u).1 < (row rs v).1 := by
    have hv := he _ huv
    let t : Fin i.1.length := ⟨0, List.length_pos_iff.mpr hs.1⟩
    exact (hv.2.2 t).trans_lt (hj ⟨v, hv.2.1⟩ t).1
  have htrans {u v : ℕ} (huv : Relation.TransGen (fun a b => (a, b) ∈ i.2.2.1) u v) :
      (row rs u).1 < (row rs v).1 := by
    induction huv with
    | single h => exact hlt h
    | tail _ h ih => exact ih.trans (hlt h)
  constructor
  · exact ⟨hs, hnon, ha, fun e h => ⟨(he e h).1, (he e h).2.1⟩, hf, hg,
      fun j h => Nat.lt_irrefl _ (htrans h)⟩
  · let σ (j : Fin i.2.1.length) (s : Fin i.1.length) := (operation rs j s).1
    let a (j : Fin i.2.1.length) (s : Fin i.1.length) : Fin 2 :=
      ⟨(operation rs j s).2, (hj j s).2.1⟩
    have hC j : completionTime (fun _ _ => 1) σ j ≤ (row rs j).1 :=
      Finset.sup_le fun s _ => (hj j s).1
    refine ⟨σ, a, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro j s
      simpa only [a, stage_eq] using (hj j s).2.2
    · intro j s t hst
      apply (unit_disjoint _ _).mpr
      rcases hp j j s t with heq | ⟨hne, _⟩ | hne
      · exact False.elim (hst (Fin.ext heq.2))
      · exact False.elim (hne rfl)
      · exact hne
    · intro j s k t hst ham
      apply (unit_disjoint _ _).mpr
      rcases hp j k s t with heq | ⟨_, hne⟩ | hne
      · exact False.elim (hst (Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)))
      · exact False.elim (hne (congrArg Fin.val ham))
      · exact hne
    · intro j k hprec s
      exact (hC j).trans ((he _ hprec).2.2 s)
    · rw [Finset.sum_range] at hbudget
      simp only [dueDate_eq] at hbudget
      exact (Finset.sum_le_sum fun j _ => Nat.sub_le_sub_right (hC j) _).trans hbudget

private def scheduleRows (i : Instance) (σ : Fin i.2.1.length → Fin i.1.length → ℕ)
    (a : Fin i.2.1.length → Fin i.1.length → Fin 2) : List Row :=
  List.ofFn fun j => (completionTime (fun _ _ => 1) σ j, List.ofFn fun s => (σ j s, (a j s : ℕ)))

private lemma row_schedule (i : Instance) (σ : Fin i.2.1.length → Fin i.1.length → ℕ)
    (a : Fin i.2.1.length → Fin i.1.length → Fin 2) (j : Fin i.2.1.length) :
    row (scheduleRows i σ a) j =
      (completionTime (fun _ _ => 1) σ j, List.ofFn fun s => (σ j s, (a j s : ℕ))) := by
  simp [row, scheduleRows, List.getD_eq_getElem?_getD]

private lemma op_schedule (i : Instance) (σ : Fin i.2.1.length → Fin i.1.length → ℕ)
    (a : Fin i.2.1.length → Fin i.1.length → Fin 2)
    (j : Fin i.2.1.length) (s : Fin i.1.length) :
    operation (scheduleRows i σ a) j s = (σ j s, (a j s : ℕ)) := by
  rw [operation, row_schedule]
  simp [List.getD_eq_getElem?_getD]

private lemma valid_complete {i : Instance} (hw : WellFormed i)
    {σ : Fin i.2.1.length → Fin i.1.length → ℕ} {a : Fin i.2.1.length → Fin i.1.length → Fin 2}
    (h : IsMPMOpenShopPrecedenceSchedule 2 i.1 i.2.2.1 σ a)
    (ht : (∑ j, (completionTime (fun _ _ => 1) σ j - i.2.1.get j)) ≤ i.2.2.2) :
    Valid i (scheduleRows i σ a) := by
  obtain ⟨hs, hnon, ha, hb, hf, hg, _⟩ := hw
  obtain ⟨⟨hmem, hjob, hmachine⟩, hprec⟩ := h
  refine ⟨hs, hnon, ha, ?_, hf, hg, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨hleft, hright⟩ := hb _ he
    refine ⟨hleft, hright, ?_⟩
    intro s
    let j : Fin i.2.1.length := ⟨e.1, hleft⟩
    let k : Fin i.2.1.length := ⟨e.2, hright⟩
    change (row (scheduleRows i σ a) j).1 ≤ (operation (scheduleRows i σ a) k s).1
    rw [row_schedule, op_schedule]
    exact hprec j k he s
  · intro j s
    rw [op_schedule, row_schedule, stage_eq]
    exact ⟨Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s), (a j s).isLt, hmem j s⟩
  · intro j k s t
    simp only [op_schedule]
    by_cases hEq : j = k
    · subst k
      by_cases hst : s = t
      · exact Or.inl ⟨rfl, congrArg Fin.val hst⟩
      · exact Or.inr (Or.inr ((unit_disjoint _ _).1 (hjob j s t hst)))
    · by_cases hma : a j s = a k t
      · exact Or.inr (Or.inr ((unit_disjoint _ _).1
          (hmachine j s k t (fun hst => hEq (congrArg Prod.fst hst)) hma)))
      · exact Or.inr (Or.inl ⟨fun he => hEq (Fin.ext he), fun he => hma (Fin.ext he)⟩)
  · rw [Finset.sum_range]
    simpa only [row_schedule, dueDate_eq] using ht

open Cslib.Complexity.PolyTimeKit (size_le_self) in
private lemma certificateBound {i : Instance}
    {σ : Fin i.2.1.length → Fin i.1.length → ℕ} {a : Fin i.2.1.length → Fin i.1.length → Fin 2}
    (hc : ∀ j, completionTime (fun _ _ => 1) σ j ≤ i.2.1.length * i.1.length) :
    let L := (bitEncode i).length
    (bitEncode (scheduleRows i σ a)).length ≤ 8 * L ^ 3 + 14 * L ^ 2 + 3 * L := by
  intro L
  have hl : i.2.1.length + i.1.length ≤ L := by
    have := PolyRaw.length_le_encode_list i.1
    have := PolyRaw.length_le_encode_list i.2.1
    unfold L
    rw [PolyRaw.length_encode_prod i, PolyRaw.length_encode_prod i.2]
    omega
  have hC (j : Fin i.2.1.length) : (completionTime (fun _ _ => 1) σ j).size ≤ L :=
    (Nat.size_le_size (hc j)).trans ((size_mul_le _ _).trans
      ((Nat.add_le_add (size_le_self _) (size_le_self _)).trans hl))
  -- Each operation in the constructed rows uses at most 2L + 2 bits: a delimited start
  -- time and at most one bit for the machine. Apply the list bound at both levels.
  refine (PolyRaw.length_encode_list_le (scheduleRows i σ a)
    (2 * L + 1 + L * (2 * (2 * L + 2) + 1)) ?_).trans ?_
  · intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    rw [PolyRaw.length_encode_prod]
    dsimp only
    refine Nat.add_le_add ?_ ((PolyRaw.length_encode_list_le _ (2 * L + 2) ?_).trans ?_)
    · rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hC j)) 1
    · intro op hop
      obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hop
      have ht : σ j s < completionTime (fun _ _ => 1) σ j :=
        Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s)
      have := (Nat.size_le_size ht.le).trans (hC j)
      have := size_le_self (a j s)
      have := (a j s).isLt
      simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul_right _ (by omega)
  · rw [scheduleRows, List.length_ofFn]
    exact (Nat.mul_le_mul_right _ (show i.2.1.length ≤ L by omega)).trans_eq (by ring)

end Helpers

open BitstringEncoding in
/-- **MPM OPEN SHOP OMPM2|chains;p_ij=1|ΣT_i belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem mpmOpenShopTwoMachinesUnitChainsTotalTardiness_mem_NP :
    mpmOpenShopTwoMachinesUnitChainsTotalTardinessDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have hi : PolyCanonical Instance :=
    polyCanonical_prod (polyCanonical_list (polyCanonical_list cn))
      (polyCanonical_prod (polyCanonical_list cn)
        (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
  have di : PolyDecodable Instance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list dn))
      (polyDecodable_prod (polyDecodable_list dn)
        (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
  have hr : PolyCanonical (List Row) := polyCanonical_list
    (polyCanonical_prod cn (polyCanonical_list (polyCanonical_prod cn cn)))
  have dr : PolyDecodable (List Row) := polyDecodable_list
    (polyDecodable_prod dn (polyDecodable_list (polyDecodable_prod dn dn)))
  refine mem_NP_of_polyRaw hi di hr dr
    (P := fun i => WellFormed i ∧ MPMOpenShopTwoMachinesUnitChainsTotalTardinessFeasible i)
    (fun x => ?_) polyValid (fun _ _ h => valid_sound (of_decide_eq_true h))
    (8 * Polynomial.X ^ 3 + 14 * Polynomial.X ^ 2 + 3 * Polynomial.X) ?_
  · cases hx : bitDecode (α := Instance) x <;>
      simp [mpmOpenShopTwoMachinesUnitChainsTotalTardinessDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨σ, a, hs, ht, hc⟩ := compact hf
    exact ⟨scheduleRows i σ a, decide_eq_true (valid_complete hw hs ht),
      by simpa using certificateBound (a := a) hc⟩

end MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsTotalTardiness
