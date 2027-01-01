/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletionDefs

import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# OPEN SHOP `O3|p_ij=1;chains|Σw_iC_i` belongs to NP

We prove `o3UnitChainsWeightedCompletion_mem_NP`. A certificate lists the start times of the jobs
on each machine. A yes-instance has an accepted certificate whose start times are all below three
times the number of jobs, obtained by compressing a schedule.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion

open F3UnitChainsWeightedCompletion (F3UnitChainsWeightedCompletionInstance WellFormed)
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

section Helpers

private theorem compress {i : F3UnitChainsWeightedCompletionInstance}
    (h : O3UnitChainsWeightedCompletionFeasible i) :
    ∃ s : Fin 3 → Fin i.1.length → ℕ, IsUnitOpenShopSchedule 3 i.1.length i.2.1 s ∧
      (∑ j, i.1.get j * completionTime (fun _ _ => 1) (fun j k => s k j) j) ≤ i.2.2 ∧
      ∀ k j, s k j < 3 * i.1.length := by
  obtain ⟨s, ⟨hm, hj, ha⟩, hc⟩ := h
  let times := Finset.univ.image (fun p : Fin 3 × Fin i.1.length => s p.1 p.2)
  let rank (t : ℕ) := (times.filter (· < t)).card
  have mem (k : Fin 3) (j : Fin i.1.length) : s k j ∈ times :=
    Finset.mem_image.mpr ⟨(k, j), Finset.mem_univ _, rfl⟩
  have mono : StrictMonoOn rank (↑times : Set ℕ) := by
    intro a ha b _ hab
    apply Finset.card_lt_card
    refine ⟨fun _ ht => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2.trans hab⟩, ?_⟩
    intro hsub
    exact (lt_irrefl a) (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨ha, hab⟩))).2
  have rank_le (t : ℕ) : rank t ≤ t := by
    exact (Finset.card_le_card (t := Finset.range t)
      (fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)).trans (Finset.card_range t).le
  refine ⟨fun k j => rank (s k j), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro k j l h
    exact hm k (mono.injOn (mem k j) (mem k l) h)
  · intro j k l h
    exact hj j (mono.injOn (mem k j) (mem l j) h)
  · intro j l e k r
    exact mono (mem k j) (mem r l) (ha j l e k r)
  · refine (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_).trans hc
    unfold completionTime
    exact Finset.sup_le fun k hk =>
      (Nat.succ_le_succ (rank_le _)).trans (Finset.le_sup (f := fun k => s k j + 1) hk)
  · intro k j
    have hcard : times.card ≤ 3 * i.1.length := by
      simpa [times, Fintype.card_prod] using
        (Finset.card_image_le (s := Finset.univ) (f := fun p : Fin 3 × Fin i.1.length => s p.1 p.2))
    refine (Finset.card_lt_card ⟨Finset.filter_subset _ _, ?_⟩).trans_le hcard
    intro hsub
    exact (lt_irrefl _) (Finset.mem_filter.mp (hsub (mem k j))).2

-- The start time of job `j` on machine `k` in the certificate `c`, whose entry `k` lists the start
-- times on machine `k`. A missing entry is read as `0`.
private def start (c : List (List ℕ)) (k j : ℕ) : ℕ := (c.getD k []).getD j 0

-- The check of a certificate `c` for the instance `(ws, es, K)`: no arc is listed twice, the arcs
-- name jobs, arcs with a common first or a common second job are equal, the start times on each
-- machine and within each job are pairwise different, every operation of the first job of an arc
-- starts before every operation of the second one, and the total weighted completion time is at
-- most `K`.
private def check : F3UnitChainsWeightedCompletionInstance × List (List ℕ) → Bool
  | ((ws, es, K), c) =>
    decide (es.dedup = es) &&
    (es.all fun e => decide (e.1 < ws.length) && decide (e.2 < ws.length)) &&
    (es.all fun e => es.all fun f => !decide (e.1 = f.1) || decide (e = f)) &&
    (es.all fun e => es.all fun f => !decide (e.2 = f.2) || decide (e = f)) &&
    ((List.range 3).all fun k => (List.range ws.length).all fun i =>
      (List.range ws.length).all fun j => !decide (start c k i = start c k j) || decide (i = j)) &&
    ((List.range ws.length).all fun j => (List.range 3).all fun k => (List.range 3).all fun l =>
      !decide (start c k j = start c l j) || decide (k = l)) &&
    (es.all fun e => (List.range 3).all fun k => (List.range 3).all fun l =>
      decide (start c k e.1 < start c l e.2)) &&
    decide (((List.range ws.length).map fun j =>
      ws.getD j 0 * (max (start c 0 j) (max (start c 1 j) (start c 2 j)) + 1)).sum ≤ K)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check start
  simp only [max_def]
  fun_prop

-- The certificate `c` passes the check exactly when the instance is well formed and the start times
-- in `c` form a schedule with total weighted completion time at most `K`.
private theorem check_iff {ws : List ℕ} {es : List (ℕ × ℕ)} {K : ℕ} {c : List (List ℕ)} :
    check ((ws, es, K), c) = true ↔ WellFormed (ws, es, K) ∧
      IsUnitOpenShopSchedule 3 ws.length es (fun k j => start c k j) ∧
      (∑ j, ws.get j * completionTime (fun _ _ => 1) (fun j (k : Fin 3) => start c k j) j) ≤ K := by
  have hsum : (∑ j, ws.get j * completionTime (fun _ _ => 1) (fun j (k : Fin 3) => start c k j) j) =
      ((List.range ws.length).map fun j =>
        ws.getD j 0 * (max (start c 0 j) (max (start c 1 j) (start c 2 j)) + 1)).sum := by
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (Finset.sum_range _).symm
    rw [List.getD_eq_getElem _ _ j.2]
    simp [completionTime, Fin.univ_succ, Nat.add_max_add_right]
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq, decide_eq_false_iff_not, List.mem_range, List.dedup_eq_self, ← hsum,
    ← imp_iff_not_or]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨hd, hn⟩, h₁⟩, h₂⟩, hm⟩, hj⟩, ha⟩, hK⟩
    refine ⟨⟨hd, hn, h₁, h₂, fun i hi => ?_⟩, ⟨fun k i j h => Fin.ext (hm k k.2 i i.2 j j.2 h),
      fun j k l h => Fin.ext (hj j j.2 k k.2 l l.2 h), fun i j h k l => ha _ h k k.2 l l.2⟩, hK⟩
    have hlt {a b : ℕ} (p : Relation.TransGen (fun i j => (i, j) ∈ es) a b) :
        start c 0 a < start c 0 b := by
      induction p with
      | single e => exact ha _ e 0 (by decide) 0 (by decide)
      | tail _ e ih => exact ih.trans (ha _ e 0 (by decide) 0 (by decide))
    exact lt_irrefl _ (hlt hi)
  · rintro ⟨⟨hd, hn, h₁, h₂, -⟩, ⟨hm, hj, ha⟩, hK⟩
    exact ⟨⟨⟨⟨⟨⟨⟨hd, hn⟩, h₁⟩, h₂⟩,
      fun k hk i hi j hj h => congrArg Fin.val (@hm ⟨k, hk⟩ ⟨i, hi⟩ ⟨j, hj⟩ h)⟩,
      fun j hj' k hk l hl h => congrArg Fin.val (@hj ⟨j, hj'⟩ ⟨k, hk⟩ ⟨l, hl⟩ h)⟩,
      fun e he k hk l hl => ha ⟨_, (hn e he).1⟩ ⟨_, (hn e he).2⟩ he ⟨k, hk⟩ ⟨l, hl⟩⟩, hK⟩

-- A well-formed feasible instance with an encoding of length `n` has a certificate that passes the
-- check and has an encoding of length at most `3 (2 n (6 n + 1) + 1)`.
private theorem exists_cert (i : F3UnitChainsWeightedCompletionInstance)
    (h : WellFormed i ∧ O3UnitChainsWeightedCompletionFeasible i) :
    ∃ c, check (i, c) = true ∧ (bitEncode c).length ≤
      (3 * (2 * (Polynomial.X * (6 * Polynomial.X + 1)) + 1) : Polynomial ℕ).eval
        (bitEncode i).length := by
  obtain ⟨ws, es, K⟩ := i
  obtain ⟨s, hs, hK, hlt⟩ := compress h.2
  have hc (k : Fin 3) (j : Fin ws.length) :
      start (List.ofFn fun k => List.ofFn (s k)) k j = s k j := by
    simp [start, -List.ofFn_succ]
  refine ⟨List.ofFn fun k => List.ofFn (s k), check_iff.mpr ⟨h.1, ?_, ?_⟩, ?_⟩
  · simpa only [hc] using hs
  · simpa only [hc] using hK
  · have hn : ws.length ≤ (bitEncode (ws, es, K)).length :=
      (PolyRaw.length_le_encode_list ws).trans (PolyRaw.length_encode_fst_le (ws, es, K))
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    refine (PolyRaw.length_encode_list_le _ _ fun r hr => ?_).trans_eq
      (congrArg (· * _) List.length_ofFn)
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
    refine (PolyRaw.length_encode_list_le _ (3 * ws.length) fun t ht => ?_).trans ?_
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (hlt k j).le
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul hn (by omega)

end Helpers

/-- **OPEN SHOP `O3|p_ij=1;chains|Σw_iC_i` belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem o3UnitChainsWeightedCompletion_mem_NP :
    o3UnitChainsWeightedCompletionDec ∈ Cslib.Complexity.NP
    := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ O3UnitChainsWeightedCompletionFeasible i)
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list (polyCanonical_list cn)) (polyDecodable_list (polyDecodable_list dn))
    (fun x => ?_) polyRaw_check (fun i c h => ?_) _ exists_cert
  · unfold o3UnitChainsWeightedCompletionDec
    cases bitDecode (α := F3UnitChainsWeightedCompletionInstance) x <;> simp
  · obtain ⟨wf, hs, hK⟩ := check_iff.mp h
    exact ⟨wf, _, hs, hK⟩

end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion
