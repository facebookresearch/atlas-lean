/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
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

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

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

attribute [local fun_prop] PolyRaw.le PolyRaw.zip

private theorem polyVerdict : PolyRaw (fun z : Inst × List Slot => verdict z.1 z.2) := by
  unfold verdict jobsFit chained fits link noClash ord mch sBeg sEnd chg tot
  fun_prop

-- Bound the encoding of the slots constructed by `verdict_complete` using its field bounds.
private theorem certificate_short {i : Inst} (sl : Fin i.1.length → Slot)
    (hsl : ∀ j, ∀ v ∈ [ord (sl j), mch (sl j), sBeg (sl j), sEnd (sl j), chg (sl j), tot (sl j)],
      v ≤ i.1.length + ∑ k, ((i.1.get k).1 + 1) + ∑ k, (i.1.get k).2.1) :
    (bitEncode (List.ofFn sl)).length ≤
      (bitEncode i).length * (60 * (bitEncode i).length + 75) := by
  set L := (bitEncode i).length
  have hjobs := PolyRaw.length_encode_fst_le i
  have hn : i.1.length ≤ L := (PolyRaw.length_le_encode_list i.1).trans hjobs
  -- Every setup time and weight is below `2 ^ L`.
  have small (k : Fin i.1.length) : (i.1.get k).1 < 2 ^ L ∧ (i.1.get k).2.1 < 2 ^ L := by
    have hk : (bitEncode (i.1.get k)).length ≤ L :=
      (PolyRaw.length_encode_mem_le (List.get_mem i.1 k)).trans hjobs
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode] at hk
    exact ⟨Nat.size_le.mp (by omega), Nat.size_le.mp (by omega)⟩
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
  refine (PolyRaw.length_encode_list_le _ (15 * (2 * L + 2) + 7) fun y hy => ?_).trans ?_
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    have hz (v : ℕ) (hv : v ∈ [ord (sl j), mch (sl j), sBeg (sl j), sEnd (sl j), chg (sl j),
        tot (sl j)]) : v.size ≤ 2 * L + 2 := Nat.size_le.mpr ((hsl j v hv).trans_lt hM)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ord, mch,
      sBeg, sEnd, chg, tot] at hz
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  · rw [List.length_ofFn]
    exact Nat.mul_le_mul hn (by omega)

/-- **TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit processing times, weighted number of late
jobs (`P2;S1|p_i=1|Σw_iU_i`) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem twoMachineSingleServerUnitWeightedLateJobs_mem_NP :
    twoMachineSingleServerUnitWeightedLateJobsDec ∈ Cslib.Complexity.NP := by
  have cp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  open Polynomial in
    refine mem_NP_of_polyRaw (P := TwoMachineSingleServerUnitWeightedLateJobsFeasible)
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat cp))
        polyCanonical_nat)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat dp))
        polyDecodable_nat)
      (polyCanonical_list (polyCanonical_prod cp (polyCanonical_prod cp cp)))
      (polyDecodable_list (polyDecodable_prod dp (polyDecodable_prod dp dp)))
      (fun x => ?_) polyVerdict (fun i xs h => ?_) (X * (C 60 * X + C 75)) (fun i hf => ?_)
  · cases hx : bitDecode (α := Inst) x <;> simp [twoMachineSingleServerUnitWeightedLateJobsDec, hx]
  · have hlen : xs.length = i.1.length := by
      simp only [verdict, jobsFit, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1.symm
    refine verdict_sound i (fun t => xs.get (Fin.cast hlen.symm t)) ?_
    convert h
    exact List.ext_getElem (by simpa using hlen.symm) fun _ _ _ => by simp
  · obtain ⟨sl, hs, hb⟩ := verdict_complete hf
    exact ⟨List.ofFn sl, hs, by simpa using certificate_short (i := i) sl hb⟩

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedLateJobs
