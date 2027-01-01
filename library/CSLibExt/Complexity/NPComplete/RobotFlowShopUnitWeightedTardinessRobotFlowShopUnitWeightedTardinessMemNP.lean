/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedTardinessDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Membership in NP for the two-machine unit robot flow shop

This module proves `robotFlowShopUnitWeightedTardiness_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedTardiness

open UnitFlowShopTransportationDelays (IsUnitFlowShopSchedule)

section Helpers

open Finset

private def occupied {n : ℕ} (t : Fin n → ℕ) (σ : Fin 2 → Fin n → ℕ)
    (ρ : Fin n → ℕ) : Finset ℕ :=
  (univ.biUnion fun j => {σ 0 j, σ 1 j}) ∪
    (univ.biUnion fun j => Ico (ρ j) (ρ j + t j))

private def compress (U : Finset ℕ) (s : ℕ) : ℕ :=
  (U ∩ range s).card

private theorem compress_le_time (U : Finset ℕ) (s : ℕ) : compress U s ≤ s := by
  simpa [compress] using card_le_card (inter_subset_right : U ∩ range s ⊆ range s)

private theorem compress_le_card (U : Finset ℕ) (s : ℕ) : compress U s ≤ U.card :=
  card_le_card inter_subset_left

private theorem compress_add_le {U : Finset ℕ} {s d e : ℕ} (h : s + d ≤ e)
    (hU : Ico s (s + d) ⊆ U) : compress U s + d ≤ compress U e := by
  have hd : Disjoint (U ∩ range s) (Ico s (s + d)) := by
    rw [disjoint_left]
    intro k hk hl
    have hk' := mem_range.mp (mem_inter.mp hk).2
    have hl' := (mem_Ico.mp hl).1
    omega
  have hs : (U ∩ range s) ∪ Ico s (s + d) ⊆ U ∩ range e := by
    intro k hk
    rcases mem_union.mp hk with hk | hk
    · obtain ⟨hkU, hklt⟩ := mem_inter.mp hk
      exact mem_inter.mpr ⟨hkU, mem_range.mpr (by have := mem_range.mp hklt; omega)⟩
    · exact mem_inter.mpr ⟨hU hk, mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hk).2 h)⟩
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd, Nat.card_Ico] at hc
  simpa [compress] using hc

private theorem occupied_card_le {n : ℕ} (t : Fin n → ℕ) (σ : Fin 2 → Fin n → ℕ)
    (ρ : Fin n → ℕ) : (occupied t σ ρ).card ≤ 2 * n + ∑ j, t j := by
  unfold occupied
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine card_biUnion_le.trans ?_
    calc
      (∑ j : Fin n, ({σ 0 j, σ 1 j} : Finset ℕ).card) ≤ ∑ _j : Fin n, 2 := by
        exact sum_le_sum fun j _ => (card_insert_le _ _).trans (by simp)
      _ = 2 * n := by simp [Nat.mul_comm]
  · exact card_biUnion_le.trans (by simp [Nat.card_Ico])

private theorem compress_schedule {n : ℕ} {t : Fin n → ℕ} {σ : Fin 2 → Fin n → ℕ}
    {ρ : Fin n → ℕ} (h : IsUnitRobotFlowShopSchedule t σ ρ) :
    IsUnitRobotFlowShopSchedule t (fun m j => compress (occupied t σ ρ) (σ m j))
      (fun j => compress (occupied t σ ρ) (ρ j)) := by
  let U := occupied t σ ρ
  have hm (m : Fin 2) (j : Fin n) : Ico (σ m j) (σ m j + 1) ⊆ U := by
    intro k hk
    have he : k = σ m j := by have := mem_Ico.mp hk; omega
    subst k
    apply mem_union_left
    refine mem_biUnion.mpr ⟨j, mem_univ _, ?_⟩
    have hcases : m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl <;> simp
  have hr (j : Fin n) : Ico (ρ j) (ρ j + t j) ⊆ U := by
    intro k hk
    exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ _, hk⟩)
  have hp (j : Fin n) :
      compress U (σ 0 j) + 1 ≤ compress U (ρ j) ∧
        compress U (ρ j) + t j ≤ compress U (σ 1 j) :=
    ⟨compress_add_le (h.2.1 j).1 (hm 0 j), compress_add_le (h.2.1 j).2 (hr j)⟩
  refine ⟨⟨?_, ?_⟩, hp, ?_⟩
  · intro m
    have hsep (j k : Fin n) (hjk : σ m j < σ m k) :
        compress U (σ m j) + 1 ≤ compress U (σ m k) :=
      compress_add_le ((h.1.1 m).2 k j hjk) (hm m j)
    constructor
    · intro j k he
      apply (h.1.1 m).1
      rcases lt_trichotomy (σ m j) (σ m k) with hlt | heq | hgt
      · have := hsep j k hlt
        change compress U (σ m j) = compress U (σ m k) at he
        omega
      · exact heq
      · have := hsep k j hgt
        change compress U (σ m j) = compress U (σ m k) at he
        omega
    · intro j k hlt
      have hjk : σ m k < σ m j := by
        by_contra! hle
        change compress U (σ m k) < compress U (σ m j) at hlt
        have hmono : compress U (σ m j) ≤ compress U (σ m k) := by
          apply card_le_card
          intro x hx
          obtain ⟨hxU, hxj⟩ := mem_inter.mp hx
          exact mem_inter.mpr ⟨hxU, range_mono hle hxj⟩
        omega
      exact hsep k j hjk
  · intro j
    have := hp j
    change compress U (σ 0 j) + 1 + t j ≤ compress U (σ 1 j)
    omega
  · intro j k hjk
    exact (h.2.2 j k hjk).imp (fun hl => compress_add_le hl (hr j))
      (fun hr' => compress_add_le hr' (hr k))

private theorem feasible_bounded (i : RobotFlowShopUnitWeightedTardinessInstance)
    (h : RobotFlowShopUnitWeightedTardinessFeasible i) :
    ∃ σ : Fin 2 → Job i → ℕ, ∃ ρ : Job i → ℕ,
      IsUnitRobotFlowShopSchedule (transportTime i) σ ρ ∧
      (∑ j, weight i j * (σ 1 j + 1 - dueDate i j)) ≤ i.2 ∧
      (∀ m j, σ m j ≤ 2 * i.1.length + ∑ k, transportTime i k) ∧
      (∀ j, ρ j ≤ 2 * i.1.length + ∑ k, transportTime i k) := by
  obtain ⟨σ, ρ, hs, ht⟩ := h
  let U := occupied (transportTime i) σ ρ
  have hc (s : ℕ) : compress U s ≤ 2 * i.1.length + ∑ k, transportTime i k :=
    (compress_le_card U s).trans (occupied_card_le _ _ _)
  refine ⟨fun m j => compress U (σ m j), fun j => compress U (ρ j),
    compress_schedule hs, ?_, fun m j => hc (σ m j), fun j => hc (ρ j)⟩
  exact (sum_le_sum fun j _ => Nat.mul_le_mul_left _
    (Nat.sub_le_sub_right (Nat.add_le_add_right (compress_le_time U (σ 1 j)) 1) _)).trans ht

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

-- For each job, (a, r, b) gives the start times on the first machine, robot and second machine.
private abbrev Starts := ℕ × ℕ × ℕ
private abbrev Row := (ℕ × ℕ × ℕ) × Starts

private def separate (x y : Row) : Bool :=
  let ((t, _, _), a, r, b) := x
  let ((t', _, _), a', r', b') := y
  !decide (a = a') && !decide (b = b') && (decide (r + t ≤ r') || decide (r' + t' ≤ r))

private def check (z : RobotFlowShopUnitWeightedTardinessInstance × List Starts) : Bool :=
  let ((jobs, bound), starts) := z
  let rows := jobs.zip starts
  decide (starts.length = jobs.length) &&
    (rows.all fun ⟨⟨t, _, _⟩, a, r, b⟩ => decide (a + 1 ≤ r ∧ r + t ≤ b)) &&
    decide (rows.Pairwise fun x y => separate x y = true) &&
    decide ((rows.map fun ⟨⟨_, d, w⟩, _, _, b⟩ => w * (b + 1 - d)).sum ≤ bound)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw check := by
  have hr : PolyRaw (fun z : RobotFlowShopUnitWeightedTardinessInstance × List Starts =>
      z.1.1.zip z.2) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.fst_comp PolyRaw.fst) PolyRaw.snd) PolyRaw.zip
  unfold check
  refine PolyRaw.and_comp (PolyRaw.and_comp ?_ ?_) ?_
  · fun_prop
  · exact PolyRaw.listPairwise (R := fun _ => separate) hr (by unfold separate; fun_prop)
  · fun_prop

private def certificate {i : RobotFlowShopUnitWeightedTardinessInstance}
    (σ : Fin 2 → Job i → ℕ) (ρ : Job i → ℕ) : List Starts :=
  List.ofFn fun j => (σ 0 j, ρ j, σ 1 j)

private theorem check_certificate (i : RobotFlowShopUnitWeightedTardinessInstance)
    (σ : Fin 2 → Job i → ℕ) (ρ : Job i → ℕ) :
    check (i, certificate σ ρ) = true ↔
      IsUnitRobotFlowShopSchedule (transportTime i) σ ρ ∧
      (∑ j, weight i j * (σ 1 j + 1 - dueDate i j)) ≤ i.2 := by
  have rows : i.1.zip (certificate σ ρ) =
      List.ofFn (fun j : Job i => (i.1.get j, σ 0 j, ρ j, σ 1 j)) := by
    apply List.ext_getElem (by simp [certificate])
    intro k hk hk'
    simp [List.getElem_zip, certificate]
  have hl : (certificate σ ρ).length = i.1.length := List.length_ofFn
  simp only [check, hl, rows, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.forall_mem_ofFn_iff, List.pairwise_ofFn, separate, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.or_eq_true, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨hpre, hp⟩
    have hs (j k : Job i) (hne : j ≠ k) :
        (σ 0 j ≠ σ 0 k ∧ σ 1 j ≠ σ 1 k) ∧
        (ρ j + transportTime i j ≤ ρ k ∨ ρ k + transportTime i k ≤ ρ j) := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact hp h
      · obtain ⟨⟨ha, hb⟩, hr⟩ := hp h
        exact ⟨⟨Ne.symm ha, Ne.symm hb⟩, hr.symm⟩
    refine ⟨⟨fun m => ⟨?_, fun _ _ => Nat.succ_le_of_lt⟩, ?_⟩, hpre,
      fun j k hne => (hs j k hne).2⟩
    · intro j k he
      by_contra hne
      obtain ⟨ha, hb⟩ := (hs j k hne).1
      rcases show m = 0 ∨ m = 1 by omega with rfl | rfl
      · exact ha he
      · exact hb he
    · intro j
      exact (Nat.add_le_add_right (hpre j).1 _).trans (hpre j).2
  · intro hs
    refine ⟨hs.2.1, ?_⟩
    intro j k hjk
    exact ⟨⟨(hs.1.1 0).1.ne hjk.ne, (hs.1.1 1).1.ne hjk.ne⟩, hs.2.2 j k hjk.ne⟩

private theorem check_sound (i : RobotFlowShopUnitWeightedTardinessInstance) (c : List Starts)
    (h : check (i, c) = true) : RobotFlowShopUnitWeightedTardinessFeasible i := by
  have hl : c.length = i.1.length := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1
  let t (j : Job i) := c.get (Fin.cast hl.symm j)
  let σ (m : Fin 2) (j : Job i) := if m = 0 then (t j).1 else (t j).2.2
  let ρ (j : Job i) := (t j).2.1
  have he : certificate σ ρ = c := by
    rw [← List.ofFn_get c, List.ofFn_congr hl c.get]
    rfl
  exact ⟨σ, ρ, (check_certificate i σ ρ).mp (he.symm ▸ h)⟩

-- Charge the bits for each summand t + 2 and the addition to the corresponding job's frame.
private theorem horizon_length (i : RobotFlowShopUnitWeightedTardinessInstance) :
    (bitEncode (2 * i.1.length + ∑ j, transportTime i j)).length ≤ (bitEncode i).length := by
  have he : 2 * i.1.length + (∑ j, transportTime i j) = (i.1.map fun x => 2 + x.1).sum := by
    conv_rhs => rw [← List.ofFn_get i.1, List.map_ofFn, List.sum_ofFn]
    simp [sum_add_distrib, transportTime, Nat.mul_comm]
  rw [he]
  refine le_trans ?_ (PolyRaw.length_encode_fst_le i)
  induction i.1 with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, PolyRaw.encode_cons, List.length_append, length_delimit]
    have hx := PolyRaw.length_encode_add_le 2 x.1
    have htwo : (bitEncode (2 : ℕ)).length = 2 := rfl
    refine (PolyRaw.length_encode_add_le _ _).trans ?_
    simp only [PolyRaw.length_encode_prod]
    omega

private theorem proves_membership :
    robotFlowShopUnitWeightedTardinessDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  refine mem_NP_of_polyRaw (P := RobotFlowShopUnitWeightedTardinessFeasible)
    (polyCanonical_prod hc polyCanonical_nat) (polyDecodable_prod hd polyDecodable_nat) hc hd
    ?_ polyCheck check_sound (Polynomial.X * (2 * (5 * Polynomial.X + 2) + 1)) ?_
  · intro x
    unfold robotFlowShopUnitWeightedTardinessDec
    cases bitDecode (α := RobotFlowShopUnitWeightedTardinessInstance) x with
    | none => simp
    | some i =>
      simp only [decide_eq_true_eq]
      simp [WellFormed]
  · intro i hi
    obtain ⟨σ, ρ, hs, ht, hσ, hρ⟩ := feasible_bounded i hi
    refine ⟨certificate σ ρ, (check_certificate i σ ρ).mpr ⟨hs, ht⟩, ?_⟩
    refine (PolyRaw.length_encode_list_le _ (5 * (bitEncode i).length + 2) ?_).trans ?_
    · intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      have ha := (PolyRaw.length_encode_nat_mono (hσ 0 j)).trans (horizon_length i)
      have hb := (PolyRaw.length_encode_nat_mono (hσ 1 j)).trans (horizon_length i)
      have hr := (PolyRaw.length_encode_nat_mono (hρ j)).trans (horizon_length i)
      simp only [PolyRaw.length_encode_prod] at ha hb hr ⊢
      omega
    · simp only [certificate, List.length_ofFn, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_one]
      exact Nat.mul_le_mul_right _ ((PolyRaw.length_le_encode_list i.1).trans
        (PolyRaw.length_encode_fst_le i))

end Helpers

/-- **F2;R1|p_ij=1;t_i|Σw_iT_i belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem robotFlowShopUnitWeightedTardiness_mem_NP :
    robotFlowShopUnitWeightedTardinessDec ∈ Cslib.Complexity.NP := by
  exact proves_membership

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedTardiness
