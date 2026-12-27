/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Set.Disjoint

/-!
# SINGLE SERVER, unit processing times, weighted late jobs (`P2;S1|p_i=1|Σw_iU_i`) belongs to NP

This module proves `twoMachineSingleServerUnitWeightedLateJobs_mem_NP`, the membership half of the
NP-completeness statement in
`WantedExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedLateJobsWanted`, and a lemma
that removes idle time from single-server schedules.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedLateJobs

open TwoMachineSingleServerUnitWeightedTardiness (TwoMachineSingleServerUnitInstance
  IsSingleServerSchedule)

/-! ### Removing idle time from a single-server schedule -/

/-- **Idle time can be removed from a single-server schedule.** Let $n$ jobs $j$ be given, with
natural setup times $s_j$ and processing times $p_j$, and let job $j$ be scheduled on machine
$\mu_j$, one of $m$ machines, with natural setup start time $t_j$: its setup occupies the server
during $[t_j, t_j + s_j)$ (empty when $s_j = 0$) and is immediately followed by its processing, so
job $j$ occupies $\mu_j$ during $[t_j, t_j + s_j + p_j)$; setups of different jobs are disjoint,
and different jobs on the same machine are disjoint. Then there exist start times $t'_j \le t_j$
for which the jobs, on the same machines, still satisfy these conditions and every job $j$
completes by $\sum_k (s_k + p_k)$, that is, $t'_j + s_j + p_j \le \sum_k (s_k + p_k)$, the sum
running over all jobs $k$. With no jobs the statement is empty.

Source: derived here. -/
public theorem exists_isSingleServerSchedule_le_sum {m n : ℕ} {s p : Fin n → ℕ}
    {μ : Fin n → Fin m} {t : Fin n → ℕ} (h : IsSingleServerSchedule m s p μ t) :
    ∃ t' : Fin n → ℕ, IsSingleServerSchedule m s p μ t' ∧
      ∀ j, t' j ≤ t j ∧ t' j + s j + p j ≤ ∑ k, (s k + p k) := by
  classical
  -- The time points at which some job occupies its machine, and the count of those before `τ`.
  set U : Finset ℕ := Finset.univ.biUnion fun k => Finset.Ico (t k) (t k + (s k + p k)) with hU
  let φ : ℕ → ℕ := fun τ => (U.filter (· < τ)).card
  have mono {a b : ℕ} (hab : a ≤ b) : φ a ≤ φ b := by
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, by omega⟩
  have below (τ : ℕ) : φ τ ≤ τ := by
    calc φ τ ≤ (Finset.range τ).card := Finset.card_le_card fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
          exact hx.2
      _ = τ := Finset.card_range τ
  have total (τ : ℕ) : φ τ ≤ ∑ k, (s k + p k) := by
    calc φ τ ≤ U.card := Finset.card_filter_le _ _
      _ ≤ ∑ k, (Finset.Ico (t k) (t k + (s k + p k))).card := Finset.card_biUnion_le
      _ = ∑ k, (s k + p k) := by simp only [Nat.card_Ico, Nat.add_sub_cancel_left]
  -- Along the time of one job every point counts.
  have occupied (j : Fin n) {i : ℕ} (hi : i ≤ s j + p j) : φ (t j + i) = φ (t j) + i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hin : t j + i ∈ U := Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
      have hsplit : U.filter (· < t j + (i + 1)) = insert (t j + i) (U.filter (· < t j + i)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hx, hlt⟩
          rcases Nat.lt_or_ge x (t j + i) with h' | h'
          · exact Or.inr ⟨hx, h'⟩
          · exact Or.inl (by omega)
        · rintro (rfl | ⟨hx, hlt⟩)
          · exact ⟨hin, by omega⟩
          · exact ⟨hx, by omega⟩
      have hnot : t j + i ∉ U.filter (· < t j + i) := by simp
      change (U.filter (· < t j + (i + 1))).card = φ (t j) + (i + 1)
      rw [hsplit, Finset.card_insert_of_notMem hnot]
      exact congrArg (· + 1) (ih (by omega))
  -- Two disjoint pieces of job time stay disjoint.
  have noClash {j k : Fin n} {A B : ℕ} (hA : A ≤ s j + p j) (hB : B ≤ s k + p k)
      (hd : Disjoint (Finset.Ico (t j) (t j + A)) (Finset.Ico (t k) (t k + B))) :
      Disjoint (Finset.Ico (φ (t j)) (φ (t j) + A)) (Finset.Ico (φ (t k)) (φ (t k) + B)) := by
    rw [← Finset.disjoint_coe, Finset.coe_Ico, Finset.coe_Ico, Set.Ico_disjoint_Ico] at hd ⊢
    rw [← occupied j hA, ← occupied k hB]
    rcases le_total (t j) (t k) with hjk | hkj
    · rw [max_eq_right hjk] at hd
      rcases min_le_iff.mp hd with h₁ | h₂
      · exact min_le_iff.mpr (Or.inl ((mono h₁).trans (le_max_right _ _)))
      · have hB0 : B = 0 := by omega
        subst hB0
        exact min_le_iff.mpr (Or.inr (le_max_right _ _))
    · rw [max_eq_left hkj] at hd
      rcases min_le_iff.mp hd with h₁ | h₂
      · have hA0 : A = 0 := by omega
        subst hA0
        exact min_le_iff.mpr (Or.inl (le_max_left _ _))
      · exact min_le_iff.mpr (Or.inr ((mono h₂).trans (le_max_left _ _)))
  refine ⟨fun j => φ (t j), ⟨fun j k hjk => ?_, fun j k hjk hμ => ?_⟩, fun j => ⟨below _, ?_⟩⟩
  · exact noClash (Nat.le_add_right _ _) (Nat.le_add_right _ _) (h.1 j k hjk)
  · have hd := h.2 j k hjk hμ
    simp only [Nat.add_assoc] at hd ⊢
    exact noClash le_rfl le_rfl hd
  · rw [Nat.add_assoc, ← occupied j le_rfl]
    exact total _

/-! ### Checks on decoded slots -/

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open ResourceConstrainedScheduling (polyAddEq blocks_of_decode decodeNat_eq_of_decode)
open MinimumEquivalentDigraph (length_encode_list_le size_decodeNat_le)

private abbrev Inst := TwoMachineSingleServerUnitInstance

/-- Position (counted from `1`) and machine; setup start and end; charge, and the total charge of
the slots listed before. -/
private abbrev Slot := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

private def ord (x : Slot) : ℕ := x.1.1
private def mch (x : Slot) : ℕ := x.1.2
private def sBeg (x : Slot) : ℕ := x.2.1.1
private def sEnd (x : Slot) : ℕ := x.2.1.2
private def chg (x : Slot) : ℕ := x.2.2.1
private def tot (x : Slot) : ℕ := x.2.2.2

-- A job `(s, w, d)` completes at `sEnd + 1`; it is charged `w` if that is after `d`, else `0`.
private def fits (q : ℕ × ℕ × ℕ) (x : Slot) : Bool :=
  decide (mch x < 2) && decide (sEnd x = sBeg x + q.1) &&
    ((decide (q.2.2 < sEnd x + 1) && decide (chg x = q.2.1)) ||
      (!decide (q.2.2 < sEnd x + 1) && decide (chg x = 0)))

-- Slots at different positions: disjoint setups `[sBeg, sEnd)`, and disjoint machine times
-- `[sBeg, sEnd + 1)` on a shared machine.
private def noClash (x y : Slot) : Bool :=
  decide (ord x = ord y) ||
    ((decide (sEnd x ≤ sBeg x) || decide (sEnd y ≤ sBeg y) || decide (sEnd x ≤ sBeg y) ||
        decide (sEnd y ≤ sBeg x)) &&
      (!decide (mch x = mch y) || decide (sEnd x < sBeg x) || decide (sEnd y < sBeg y) ||
        decide (sEnd x < sBeg y) || decide (sEnd y < sBeg x)))

-- The slot after `x` is one position on with total `tot x + chg x`, or it is the closing slot,
-- on machine `2`, and that total is at most `K`.
private def link (K : ℕ) (x y : Slot) : Bool :=
  decide (mch y = 2 ∧ tot x + chg x ≤ K) || decide (ord y = ord x + 1 ∧ tot x + chg x = tot y)

private def opening : Slot := ((0, 0), (0, 0), (0, 0))

private def closing : Slot := ((0, 2), (0, 0), (0, 0))

-- One slot per job, each fitting its job.
private def jobsFit (i : Inst) (xs : List Slot) : Bool :=
  decide (i.1.length = xs.length) && (i.1.zip xs).all fun q => fits q.1 q.2

private def chained (K : ℕ) (xs : List Slot) : Bool :=
  (List.zip (opening :: xs) (xs ++ [closing])).all fun q => link K q.1 q.2

private def verdict (i : Inst) (xs : List Slot) : Bool :=
  jobsFit i xs && chained i.2 xs && xs.all fun x => xs.all (noClash x)

-- Slots on machines `0` and `1` that pass the links from `x₀` have positions `ord x₀ + 1, …`
-- and total charge at most `K`.
private theorem links_sound (K : ℕ) : ∀ (x₀ : Slot) (ys : List Slot), (∀ y ∈ ys, mch y < 2) →
    ((List.zip (x₀ :: ys) (ys ++ [closing])).all fun q => link K q.1 q.2) = true →
      (∀ k (hk : k < ys.length), ord ys[k] = ord x₀ + k + 1) ∧
        tot x₀ + chg x₀ + (ys.map chg).sum ≤ K
  | x₀, [], _, h => by
    simp only [List.zip_cons_cons, List.zip_nil_right, List.nil_append, List.all_cons,
      List.all_nil, Bool.and_true, link, Bool.or_eq_true, decide_eq_true_eq] at h
    refine ⟨fun k hk => absurd hk (Nat.not_lt_zero k), ?_⟩
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · simpa using h
    · exact absurd h (by simp [closing, ord])
  | x₀, y :: ys, hm, h => by
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h₀, hrest⟩ := h
    have hy := hm y List.mem_cons_self
    simp only [link, Bool.or_eq_true, decide_eq_true_eq] at h₀
    obtain ⟨hord, htot⟩ : ord y = ord x₀ + 1 ∧ tot x₀ + chg x₀ = tot y := by
      rcases h₀ with ⟨h₂, -⟩ | h₀
      · omega
      · exact h₀
    obtain ⟨hks, hsum⟩ := links_sound K y ys (fun z hz => hm z (List.mem_cons_of_mem y hz)) hrest
    refine ⟨fun k hk => ?_, ?_⟩
    · rcases k with _ | k
      · simpa using hord
      · simp only [List.getElem_cons_succ]
        rw [hks k (by simpa using hk), hord]
        omega
    · simp only [List.map_cons, List.sum_cons]
      omega

-- Conversely, slots with these positions and running totals pass the links.
private theorem links_complete (K : ℕ) : ∀ (x₀ : Slot) (ys : List Slot),
    (∀ k (hk : k < ys.length), ord ys[k] = ord x₀ + k + 1 ∧
      tot ys[k] = tot x₀ + chg x₀ + ((ys.map chg).take k).sum) →
    tot x₀ + chg x₀ + (ys.map chg).sum ≤ K →
      ((List.zip (x₀ :: ys) (ys ++ [closing])).all fun q => link K q.1 q.2) = true
  | x₀, [], _, hK => by
    simp only [List.zip_cons_cons, List.zip_nil_right, List.nil_append, List.all_cons,
      List.all_nil, Bool.and_true, link, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl ⟨rfl, by simpa using hK⟩
  | x₀, y :: ys, hk, hK => by
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    obtain ⟨hord, htot⟩ := hk 0 (by simp)
    simp only [List.getElem_cons_zero, List.map_cons, List.take_zero, List.sum_nil,
      Nat.add_zero] at hord htot
    refine ⟨?_, links_complete K y ys (fun k hk' => ?_) ?_⟩
    · simp only [link, Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨hord, htot.symm⟩
    · obtain ⟨h₁, h₂⟩ := hk (k + 1) (by simpa using hk')
      simp only [List.getElem_cons_succ, List.map_cons, List.take_succ_cons, List.sum_cons] at h₁ h₂
      exact ⟨by omega, by omega⟩
    · simp only [List.map_cons, List.sum_cons] at hK
      omega

private theorem verdict_sound (i : Inst) (sl : Fin i.1.length → Slot)
    (h : verdict i (List.ofFn sl) = true) :
    TwoMachineSingleServerUnitWeightedLateJobsFeasible i := by
  simp only [verdict, jobsFit, chained, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlen, hfit⟩, hlink⟩, hpair⟩ := h
  have hfits := (List.forall₂_iff_get.mp (List.forall₂_iff_zip.mpr ⟨hlen, fun hab =>
    List.all_eq_true.mp hfit _ hab⟩)).2
  have hjob (j : Fin i.1.length) : mch (sl j) < 2 ∧ sEnd (sl j) = sBeg (sl j) + (i.1.get j).1 ∧
      chg (sl j) = if (i.1.get j).2.2 < sEnd (sl j) + 1 then (i.1.get j).2.1 else 0 := by
    have hj := hfits j j.isLt (by simp)
    simp only [List.get_eq_getElem, List.getElem_ofFn, Fin.eta, fits, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hj
    obtain ⟨⟨hm, he⟩, hc⟩ := hj
    refine ⟨hm, he, ?_⟩
    simp only [List.get_eq_getElem]
    rcases hc with ⟨hl, hw⟩ | ⟨hl, hz⟩
    · rw [hw, ite_eq_left_iff.mpr fun h => absurd hl h]
    · rw [hz, ite_eq_right_iff.mpr fun h => absurd h hl]
  obtain ⟨hords, hsum⟩ := links_sound i.2 opening (List.ofFn sl) (fun y hy => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    exact (hjob j).1) hlink
  have hord (j : Fin i.1.length) : ord (sl j) = j + 1 := by
    simpa [opening, ord] using hords j (by simp)
  have hap (j k : Fin i.1.length) : noClash (sl j) (sl k) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp hpair _ (List.mem_ofFn.mpr ⟨j, rfl⟩)) _
      (List.mem_ofFn.mpr ⟨k, rfl⟩)
  refine ⟨fun j => ⟨mch (sl j), (hjob j).1⟩, fun j => sBeg (sl j), ⟨fun j k hjk => ?_,
    fun j k hjk hμ => ?_⟩, ?_⟩
  · have hne : ord (sl j) ≠ ord (sl k) := by
      rw [hord, hord]
      exact fun he => hjk (Fin.ext (by omega))
    have hp := hap j k
    simp only [noClash, hne, decide_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hp
    have e₁ := (hjob j).2.1
    have e₂ := (hjob k).2.1
    beta_reduce
    rw [← Finset.disjoint_coe, Finset.coe_Ico, Finset.coe_Ico, Set.Ico_disjoint_Ico, min_le_iff,
      le_max_iff, le_max_iff]
    omega
  · have hne : ord (sl j) ≠ ord (sl k) := by
      rw [hord, hord]
      exact fun he => hjk (Fin.ext (by omega))
    have hm : mch (sl j) = mch (sl k) := congrArg Fin.val hμ
    have hp := hap j k
    simp only [noClash, hne, hm, decide_false, decide_true, Bool.false_or, Bool.not_true,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
    have e₁ := (hjob j).2.1
    have e₂ := (hjob k).2.1
    beta_reduce
    rw [← Finset.disjoint_coe, Finset.coe_Ico, Finset.coe_Ico, Set.Ico_disjoint_Ico, min_le_iff,
      le_max_iff, le_max_iff]
    omega
  · rw [Finset.sum_filter]
    calc ∑ j, (if (i.1.get j).2.2 < sBeg (sl j) + (i.1.get j).1 + 1 then (i.1.get j).2.1 else 0)
        = ∑ j, chg (sl j) := Finset.sum_congr rfl fun j _ => by rw [(hjob j).2.2, (hjob j).2.1]
      _ = ((List.ofFn sl).map chg).sum := by rw [List.map_ofFn, List.sum_ofFn]; rfl
      _ ≤ i.2 := by simpa [opening, tot, chg] using hsum

private theorem verdict_complete {i : Inst}
    (hf : TwoMachineSingleServerUnitWeightedLateJobsFeasible i) :
    ∃ sl : Fin i.1.length → Slot, verdict i (List.ofFn sl) = true ∧
      ∀ j, ∀ v ∈ [ord (sl j), mch (sl j), sBeg (sl j), sEnd (sl j), chg (sl j), tot (sl j)],
        v ≤ i.1.length + ∑ k, ((i.1.get k).1 + 1) + ∑ k, (i.1.get k).2.1 := by
  obtain ⟨μ, t, hsched, hsum⟩ := hf
  obtain ⟨t', hsched', ht'⟩ := exists_isSingleServerSchedule_le_sum hsched
  -- Charge the jobs that are late in the compressed schedule; these were late before as well.
  let ch : Fin i.1.length → ℕ := fun j =>
    if (i.1.get j).2.2 < t' j + (i.1.get j).1 + 1 then (i.1.get j).2.1 else 0
  let sl : Fin i.1.length → Slot := fun j =>
    (((j : ℕ) + 1, (μ j : ℕ)), (t' j, t' j + (i.1.get j).1), (ch j, ((List.ofFn ch).take j).sum))
  have hch : ∑ j, ch j ≤ i.2 := by
    calc ∑ j, ch j = ∑ j ∈ Finset.univ.filter
          (fun j => (i.1.get j).2.2 < t' j + (i.1.get j).1 + 1), (i.1.get j).2.1 :=
          (Finset.sum_filter _ _).symm
      _ ≤ ∑ j ∈ Finset.univ.filter
          (fun j => (i.1.get j).2.2 < t j + (i.1.get j).1 + 1), (i.1.get j).2.1 :=
          Finset.sum_le_sum_of_subset fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            have := (ht' j).1
            omega
      _ ≤ i.2 := hsum
  have hchw (j : Fin i.1.length) : ch j ≤ (i.1.get j).2.1 := by
    simp only [ch]
    split_ifs <;> omega
  have hmap : (List.ofFn sl).map chg = List.ofFn ch := by
    rw [List.map_ofFn]
    rfl
  have hfit (j : Fin i.1.length) : fits (i.1.get j) (sl j) = true := by
    have hm : mch (sl j) < 2 := (μ j).isLt
    simp only [fits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not]
    refine ⟨⟨hm, rfl⟩, ?_⟩
    by_cases hl : (i.1.get j).2.2 < t' j + (i.1.get j).1 + 1
    · refine Or.inl ⟨hl, ?_⟩
      change ch j = _
      simp only [ch]
      split_ifs
      omega
    · refine Or.inr ⟨hl, ?_⟩
      change ch j = _
      simp only [ch]
      split_ifs
      omega
  refine ⟨sl, ?_, fun j v hv => ?_⟩
  · simp only [verdict, jobsFit, chained, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨by simp, ?_⟩, ?_⟩, ?_⟩
    · have hall : List.Forall₂ (fun q x => fits q x = true) i.1 (List.ofFn sl) :=
        List.forall₂_iff_get.mpr ⟨by simp, fun r h₁ h₂ => by
          simpa only [List.get_eq_getElem, List.getElem_ofFn] using hfit ⟨r, h₁⟩⟩
      exact List.all_eq_true.mpr fun q hq => (List.forall₂_iff_zip.mp hall).2 hq
    · refine links_complete i.2 opening (List.ofFn sl) (fun k hk => ?_) ?_
      · simp only [List.getElem_ofFn, hmap]
        exact ⟨by simp [ord, opening, sl], by simp [tot, chg, opening, sl]⟩
      · rw [hmap, List.sum_ofFn]
        simpa [tot, chg, opening] using hch
    · refine List.all_eq_true.mpr fun x hx => List.all_eq_true.mpr fun y hy => ?_
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hy
      by_cases hjk : j = k
      · subst hjk
        simp [noClash]
      · have hd₁ := hsched'.1 j k hjk
        beta_reduce at hd₁
        rw [← Finset.disjoint_coe, Finset.coe_Ico, Finset.coe_Ico, Set.Ico_disjoint_Ico,
          min_le_iff, le_max_iff, le_max_iff] at hd₁
        have hne : (j : ℕ) ≠ k := Fin.val_ne_of_ne hjk
        have e₁ : ord (sl j) = j + 1 := rfl
        have e₂ : ord (sl k) = k + 1 := rfl
        have e₃ : mch (sl j) = μ j := rfl
        have e₄ : mch (sl k) = μ k := rfl
        have e₅ : sBeg (sl j) = t' j := rfl
        have e₆ : sBeg (sl k) = t' k := rfl
        have e₇ : sEnd (sl j) = t' j + (i.1.get j).1 := rfl
        have e₈ : sEnd (sl k) = t' k + (i.1.get k).1 := rfl
        simp only [noClash, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not]
        by_cases hm : (μ j : ℕ) = μ k
        · have hd₂ := hsched'.2 j k hjk (Fin.ext hm)
          beta_reduce at hd₂
          rw [← Finset.disjoint_coe, Finset.coe_Ico, Finset.coe_Ico, Set.Ico_disjoint_Ico,
            min_le_iff, le_max_iff, le_max_iff] at hd₂
          omega
        · omega
  · have hj := j.isLt
    have hS := (ht' j).2
    have hW : (i.1.get j).2.1 ≤ ∑ k, (i.1.get k).2.1 :=
      Finset.single_le_sum (f := fun k => (i.1.get k).2.1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    have hT : ((List.ofFn ch).take j).sum ≤ ∑ k, (i.1.get k).2.1 := by
      have h := List.sum_take_add_sum_drop (List.ofFn ch) j
      rw [List.sum_ofFn] at h
      have : ∑ k, ch k ≤ ∑ k, (i.1.get k).2.1 := Finset.sum_le_sum fun k _ => hchw k
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [ord, sl]
      omega
    · have := (μ j).isLt
      simp only [mch, sl]
      omega
    · simp only [sBeg, sl]
      omega
    · simp only [sEnd, sl]
      omega
    · have := hchw j
      simp only [chg, sl]
      omega
    · simp only [tot, sl]
      omega

/-! ### The verifier on bit strings -/

-- Two numerals framed one after the other; a job frame `(s, (w, d))`; a slot frame of three pairs.
private def natPair (p : List Bool) : ℕ × ℕ := (decodeNat (firstFrame p), decodeNat (afterFrame p))

private def jobOf (p : List Bool) : ℕ × ℕ × ℕ := (decodeNat (firstFrame p), natPair (afterFrame p))

private def slotOf (p : List Bool) : Slot :=
  (natPair (firstFrame p), natPair (firstFrame (afterFrame p)), natPair (afterFrame (afterFrame p)))

-- The three checks on frames: a job frame and its slot frame (the first argument, a context, is
-- unused), two consecutive slot frames with the bound `K` framed as `k`, and two slot frames.
private def fitsFrames (_ a b : List Bool) : Bool := fits (jobOf a) (slotOf b)

private def linkFrames (k a b : List Bool) : Bool := link (decodeNat k) (slotOf a) (slotOf b)

private def clashFrames (a b : List Bool) : Bool := noClash (slotOf a) (slotOf b)

private def jobsLoop (x w : List Bool) : Bool := all2 fitsFrames [] (firstFrame x) w

-- The frames of the opening and the closing slot.
private def openFrame : List Bool := delimit (bitEncode opening)

private def closeFrame : List Bool := delimit (bitEncode closing)

private def linkLoop (x w : List Bool) : Bool :=
  all2 linkFrames (afterFrame x) (openFrame ++ w) (w ++ closeFrame)

private def clashLoop (w : List Bool) : Bool := allF (fun ws a => allF clashFrames a ws) w w

private def rawCheck (x w : List Bool) : Bool := jobsLoop x w && linkLoop x w && clashLoop w

private theorem rawCheck_eq {x w : List Bool} {i : Inst} {xs : List Slot}
    (hx : bitDecode x = some i) (hw : bitDecode w = some xs) : rawCheck x w = verdict i xs := by
  -- What the readers return on decodable frames.
  have rdPair {q : List Bool} {a : ℕ × ℕ} (h : bitDecode q = some a) : natPair q = a :=
    Prod.ext (decodeNat_eq_of_decode (decode_pair_fields h).1)
      (decodeNat_eq_of_decode (decode_pair_fields h).2)
  have rdJob {q : List Bool} {c : ℕ × ℕ × ℕ} (h : bitDecode q = some c) : jobOf q = c :=
    Prod.ext (decodeNat_eq_of_decode (decode_pair_fields h).1) (rdPair (decode_pair_fields h).2)
  have rdSlot {q : List Bool} {y : Slot} (h : bitDecode q = some y) : slotOf q = y := by
    obtain ⟨h₁, h₂⟩ := decode_pair_fields h
    obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
    exact Prod.ext (rdPair h₁) (Prod.ext (rdPair h₃) (rdPair h₄))
  obtain ⟨hj, hk⟩ := decode_pair_fields hx
  obtain ⟨bs, hbs, hbf⟩ := blocks_of_decode hw
  have hK : decodeNat (afterFrame x) = i.2 := decodeNat_eq_of_decode hk
  have hmap : bs.map slotOf = xs := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
    exact hbf.imp fun _ _ hb => rdSlot hb
  have hpre : openFrame ++ w =
      ((bitEncode opening :: bs).map delimit).flatten := by
    rw [hbs]
    rfl
  have hpost : w ++ closeFrame =
      ((bs ++ [bitEncode closing]).map delimit).flatten := by
    rw [hbs]
    simp [closeFrame]
  have hz : (((bitEncode opening :: bs).zip (bs ++ [bitEncode closing])).all fun q =>
      link i.2 (slotOf q.1) (slotOf q.2)) =
      ((List.zip (opening :: xs) (xs ++ [closing])).all fun q => link i.2 q.1 q.2) := by
    have e₁ : opening :: xs = (bitEncode opening :: bs).map slotOf := by
      rw [List.map_cons, rdSlot (bitDecode_bitEncode opening), hmap]
    have e₂ : xs ++ [closing] = (bs ++ [bitEncode closing]).map slotOf := by
      rw [List.map_append, hmap, List.map_cons, List.map_nil,
        rdSlot (bitDecode_bitEncode closing)]
    rw [e₁, e₂, List.zip_map, List.all_map]
    rfl
  unfold rawCheck jobsLoop linkLoop clashLoop verdict jobsFit chained
  rw [all2_decode (Q := fits) hj hw fun a b q y ha hb => by
      rw [fitsFrames, rdJob ha, rdSlot hb],
    hpre, hpost, all2_frames]
  simp only [linkFrames, hK]
  rw [hz, allF_decode (P := fun ws a => allF clashFrames a ws)
      (Q := fun x => xs.all (noClash x)) hw fun p a hp =>
        allF_decode (P := clashFrames) hw fun q b hq => by
          rw [clashFrames, rdSlot hp, rdSlot hq]]
  simp only [List.length_cons, List.length_append, List.length_nil, Nat.zero_add, decide_true,
    Bool.true_and]

open Cslib.Complexity

private theorem polyRawCheck {x w : List Bool → List Bool} (hx : IsPolyTime x)
    (hw : IsPolyTime w) : IsPolyTime fun s => rawCheck (x s) (w s) := by
  have hd (n : ℕ) : decodeNat (encodeNat n) = n := decode_encodeNat n
  have h0 : decodeNat ([] : List Bool) = 0 := rfl
  have zero := polyConst []
  have one := polyConst (encodeNat 1)
  have two := polyConst (encodeNat 2)
  -- The six numerals of a slot frame: two in each of its three pairs.
  have six {g : List Bool → List Bool} (hg : IsPolyTime g) :
      IsPolyTime (fun s => firstFrame (firstFrame (g s))) ∧
      IsPolyTime (fun s => afterFrame (firstFrame (g s))) ∧
      IsPolyTime (fun s => firstFrame (firstFrame (afterFrame (g s)))) ∧
      IsPolyTime (fun s => afterFrame (firstFrame (afterFrame (g s)))) ∧
      IsPolyTime (fun s => firstFrame (afterFrame (afterFrame (g s)))) ∧
      IsPolyTime (fun s => afterFrame (afterFrame (afterFrame (g s)))) := by
    have f := hg.comp polyFirstFrame
    have a := hg.comp polyAfterFrame
    have af := a.comp polyFirstFrame
    have aa := a.comp polyAfterFrame
    exact ⟨f.comp polyFirstFrame, f.comp polyAfterFrame, af.comp polyFirstFrame,
      af.comp polyAfterFrame, aa.comp polyFirstFrame, aa.comp polyAfterFrame⟩
  have hA : IsPolyTime fun s => firstFrame (afterFrame s) := polyAfterFrame.comp polyFirstFrame
  have hB : IsPolyTime fun s => afterFrame (afterFrame s) := polyAfterFrame.comp polyAfterFrame
  have jobTest : IsPolyTime fun s =>
      fitsFrames (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have q₁ : IsPolyTime fun s => firstFrame (firstFrame (afterFrame s)) := hA.comp polyFirstFrame
    have q₂ : IsPolyTime fun s => firstFrame (afterFrame (firstFrame (afterFrame s))) :=
      (hA.comp polyAfterFrame).comp polyFirstFrame
    have q₃ : IsPolyTime fun s => afterFrame (afterFrame (firstFrame (afterFrame s))) :=
      (hA.comp polyAfterFrame).comp polyAfterFrame
    obtain ⟨-, b₁, b₂, b₃, b₄, -⟩ := six hB
    have late := polyNatLt q₃ (polyEncodeAdd b₃ one)
    have h := combine Bool.and
      (combine Bool.and (polyNatLt b₁ two) (polyNatEq b₃ (polyEncodeAdd b₂ q₁)))
      (combine Bool.or (combine Bool.and late (polyNatEq b₄ q₂))
        (combine Bool.and (polyNotB late) (polyNatEq b₄ zero)))
    convert h using 2 with s
    simp only [fitsFrames, fits, jobOf, natPair, slotOf, mch, sBeg, sEnd, chg, hd, h0]
    rfl
  have linkTest : IsPolyTime fun s =>
      linkFrames (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    obtain ⟨a₀, -, -, -, a₄, a₅⟩ := six hA
    obtain ⟨b₀, b₁, -, -, -, b₅⟩ := six hB
    have h := combine Bool.or
      (combine Bool.and (polyNatEq b₁ two)
        (polyNotB (polyNatLt polyFirstFrame (polyEncodeAdd a₅ a₄))))
      (combine Bool.and (polyNatEq b₀ (polyEncodeAdd a₀ one)) (polyAddEq a₅ a₄ b₅))
    convert h using 2 with s
    simp only [linkFrames, link, slotOf, natPair, ord, mch, chg, tot, hd, ← decide_not, Nat.not_lt]
    rfl
  have clashTest : IsPolyTime fun s => clashFrames (firstFrame s) (afterFrame s) := by
    obtain ⟨x₀, x₁, x₂, x₃, -, -⟩ := six polyFirstFrame
    obtain ⟨y₀, y₁, y₂, y₃, -, -⟩ := six polyAfterFrame
    have h := combine Bool.or (polyNatEq x₀ y₀) (combine Bool.and
      (combine Bool.or (combine Bool.or (combine Bool.or (polyNotB (polyNatLt x₂ x₃))
        (polyNotB (polyNatLt y₂ y₃))) (polyNotB (polyNatLt y₂ x₃))) (polyNotB (polyNatLt x₂ y₃)))
      (combine Bool.or (combine Bool.or (combine Bool.or (combine Bool.or
        (polyNotB (polyNatEq x₁ y₁)) (polyNatLt x₃ x₂)) (polyNatLt y₃ y₂)) (polyNatLt x₃ y₂))
        (polyNatLt y₃ x₂)))
    convert h using 2 with s
    simp only [clashFrames, noClash, slotOf, natPair, ord, mch, sBeg, sEnd, ← decide_not,
      Nat.not_lt]
    rfl
  exact combine Bool.and (combine Bool.and
    (polyAll2 (P := fitsFrames) jobTest zero (hx.comp polyFirstFrame) hw)
    (polyAll2 (P := linkFrames) linkTest (hx.comp polyAfterFrame)
      (StreamScan.polyAppend (polyConst openFrame) hw)
      (StreamScan.polyAppend hw (polyConst closeFrame))))
    (polyAllF (P := fun ws a => allF clashFrames a ws)
      (polyAllF clashTest polyAfterFrame polyFirstFrame) hw hw)

-- The verifier on an encoded pair of an instance and a certificate.
private def check (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := List Slot) q.2).isSome && rawCheck q.1 q.2

private theorem polyCheck : IsPolyTime check := by
  have nat := polyDecodable_nat
  have inst : PolyDecodable Inst := polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod nat (polyDecodable_prod nat nat))) nat
  have two := polyDecodable_prod nat nat
  have slots : PolyDecodable (List Slot) :=
    polyDecodable_list (polyDecodable_prod two (polyDecodable_prod two two))
  have split : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have first := polyFirstFrame.comp split
  have rest := polyAfterFrame.comp split
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ first) (slots _ rest))
    (polyRawCheck first rest)) fun q => ?_
  obtain ⟨a, b⟩ := q
  simp only [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl, check,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode]

/-! ### The size of the certificate -/

-- The setup time and the weight of a job block are binary numerals inside it.
private theorem size_setup_weight_le {b : List Bool} {q : ℕ × ℕ × ℕ} (h : bitDecode b = some q) :
    q.1.size + q.2.1.size ≤ b.length := by
  obtain ⟨b₁, r₁, hb, h₁, h₂⟩ := decoded_pair_parts h
  obtain ⟨b₂, r₂, hr, h₃, -⟩ := decoded_pair_parts h₂
  calc q.1.size + q.2.1.size = (decodeNat b₁).size + (decodeNat b₂).size := by
        rw [decodeNat_eq_of_decode h₁, decodeNat_eq_of_decode h₃]
    _ ≤ (b₁.length + 1) + (b₂.length + 1) :=
        Nat.add_le_add (size_decodeNat_le b₁) (size_decodeNat_le b₂)
    _ ≤ b.length := by
        rw [hb, hr]
        simp only [List.length_append, length_delimit]
        omega

private theorem certificate_short {x : List Bool} {i : Inst} (hx : bitDecode x = some i)
    (sl : Fin i.1.length → Slot)
    (hsl : ∀ j, ∀ v ∈ [ord (sl j), mch (sl j), sBeg (sl j), sEnd (sl j), chg (sl j), tot (sl j)],
      v ≤ i.1.length + ∑ k, ((i.1.get k).1 + 1) + ∑ k, (i.1.get k).2.1) :
    (bitEncode (List.ofFn sl)).length ≤ x.length * (60 * x.length + 75) := by
  set L := x.length
  have hn : i.1.length ≤ L := decoded_fst_list_length_le hx
  -- Every setup time and weight is below `2 ^ L`.
  obtain ⟨p, r, hxp, hp, -⟩ := decoded_pair_parts hx
  have hpL : p.length ≤ L := by
    change p.length ≤ x.length
    rw [hxp]
    simp only [List.length_append, length_delimit]
    omega
  have hsum := sum_le_of_decode (fun q : ℕ × ℕ × ℕ => q.1.size + q.2.1.size)
    (fun _ _ hb => size_setup_weight_le hb) hp
  have small (k : Fin i.1.length) : (i.1.get k).1 < 2 ^ L ∧ (i.1.get k).2.1 < 2 ^ L := by
    have hk : (i.1.get k).1.size + (i.1.get k).2.1.size ≤ L :=
      (List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem i.1 k))).trans (hsum.trans hpL)
    exact ⟨(Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)),
      (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
  have hS : ∑ k, ((i.1.get k).1 + 1) ≤ i.1.length * 2 ^ L := by
    calc ∑ k, ((i.1.get k).1 + 1) ≤ ∑ _k : Fin i.1.length, 2 ^ L :=
          Finset.sum_le_sum fun k _ => (small k).1
      _ = i.1.length * 2 ^ L := by simp
  have hW : ∑ k, (i.1.get k).2.1 ≤ i.1.length * 2 ^ L := by
    calc ∑ k, (i.1.get k).2.1 ≤ ∑ _k : Fin i.1.length, 2 ^ L :=
          Finset.sum_le_sum fun k _ => (small k).2.le
      _ = i.1.length * 2 ^ L := by simp
  -- So every field is below `2 ^ (2 L + 2)`, and has at most `2 L + 2` binary digits.
  have hM : i.1.length + ∑ k, ((i.1.get k).1 + 1) + ∑ k, (i.1.get k).2.1 < 2 ^ (2 * L + 2) := by
    have hL : L < 2 ^ L := Nat.lt_two_pow_self
    have h₁ : i.1.length * 2 ^ L ≤ L * 2 ^ L := Nat.mul_le_mul_right _ hn
    have h₂ : L ≤ L * 2 ^ L := Nat.le_mul_of_pos_right L (Nat.two_pow_pos L)
    have h₃ : L * 2 ^ L < 2 ^ L * 2 ^ L := Nat.mul_lt_mul_of_pos_right hL (Nat.two_pow_pos L)
    have h₄ : 2 ^ (2 * L + 2) = 4 * (2 ^ L * 2 ^ L) := by
      rw [pow_add, pow_mul', ← pow_two]
      ring
    omega
  refine (length_encode_list_le _ (15 * (2 * L + 2) + 7) fun y hy => ?_).trans ?_
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    have hz (v : ℕ) (hv : v ∈ [ord (sl j), mch (sl j), sBeg (sl j), sEnd (sl j), chg (sl j),
        tot (sl j)]) : v.size ≤ 2 * L + 2 := Nat.size_le.mpr ((hsl j v hv).trans_lt hM)
    rcases hsj : sl j with ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩
    rw [hsj] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ord, mch,
      sBeg, sEnd, chg, tot] at hz
    change (delimit (delimit (bitEncode a) ++ bitEncode b) ++
      (delimit (delimit (bitEncode c) ++ bitEncode d) ++ (delimit (bitEncode e) ++
        bitEncode f))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  · rw [List.length_ofFn]
    exact Nat.mul_le_mul hn (by omega)

/-- **TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit processing times, weighted number of late
jobs (`P2;S1|p_i=1|Σw_iU_i`) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem twoMachineSingleServerUnitWeightedLateJobs_mem_NP :
    twoMachineSingleServerUnitWeightedLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  open Polynomial in
    refine ⟨X * (C 60 * X + C 75), check, polyCheck, fun x => ?_⟩
  rcases hx : bitDecode (α := Inst) x with _ | i
  · simp [twoMachineSingleServerUnitWeightedLateJobsDec, hx, check]
  simp only [twoMachineSingleServerUnitWeightedLateJobsDec, hx, decide_eq_true_eq]
  refine ⟨fun hf => ?_, fun ⟨w, _, hv⟩ => ?_⟩
  · obtain ⟨sl, hs, hb⟩ := verdict_complete hf
    exact ⟨bitEncode (List.ofFn sl), by simpa using certificate_short hx sl hb, by
      simp [check, hx, rawCheck_eq hx (bitDecode_bitEncode (List.ofFn sl)), hs]⟩
  · rcases hw : bitDecode (α := List Slot) w with _ | xs
    · simp [check, hx, hw] at hv
    have hc : verdict i xs = true := by simpa [check, hx, hw, rawCheck_eq hx hw] using hv
    have hlen : xs.length = i.1.length := by
      simp only [verdict, jobsFit, chained, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hc.1.1.1.symm
    refine verdict_sound i (fun t => xs.get (Fin.cast hlen.symm t)) ?_
    convert hc
    exact List.ext_getElem (by simpa using hlen.symm) fun _ _ _ => by simp

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedLateJobs
