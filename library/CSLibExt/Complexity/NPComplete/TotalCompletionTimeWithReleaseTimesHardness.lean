/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimesDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.LiftGroupedPerm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hardness of total completion time with release times

Reduce PARTITION using two jobs per input entry. For a list of sum `S`, take `d = 2S + 1`.
Pair `i` has lengths `(b + i)d` and `(b + i)d + 2xᵢ`. Both jobs are available at zero.
At half their combined load `R` (summed over all pairs), release a block of unit jobs and
one job longer than any pair member.

A partition puts one job from each pair on either side of the block, in index order, with
both sides of load `R`. Conversely, `two_rows` bounds the sum of the two sides' costs for
any split. The unit jobs penalize overrunning `R`, and the long final job penalizes a gap.
Thus `tight` forces the first load to be `R`. Reading it modulo `d` recovers a partition
without needing to prove that this schedule split each pair.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimes

open List BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

/-! ### Lists in order of execution -/

private abbrev Job := ℕ × ℕ
private abbrev Entry := Job × ℕ

private def finish (x : Entry) := x.2 + x.1.1

private def apart (x y : Entry) :=
  (x.2 < y.2 ∧ finish x ≤ y.2) ∨ (y.2 < x.2 ∧ finish y ≤ x.2)

private def cost : ℕ → List Job → ℕ
  | _, [] => 0
  | t, j :: js =>
    let u := max t j.2 + j.1
    u + cost u js

private theorem cost_le {l : List Entry} (ha : l.Pairwise apart)
    (hs : l.Pairwise fun x y => x.2 ≤ y.2) (hr : ∀ x ∈ l, x.1.2 ≤ x.2)
    (t : ℕ) (ht : ∀ x ∈ l, t ≤ x.2) : cost t (l.map Prod.fst) ≤ (l.map finish).sum := by
  induction l generalizing t with
  | nil => exact le_rfl
  | cons x l ih =>
    rw [pairwise_cons] at ha hs
    rw [forall_mem_cons] at hr ht
    have hx : max t x.1.2 + x.1.1 ≤ finish x := Nat.add_le_add_right (max_le ht.1 hr.1) _
    simp only [map_cons, cost, sum_cons]
    refine Nat.add_le_add hx (ih ha.2 hs.2 hr.2 _ fun y hy => hx.trans ?_)
    exact ((ha.1 y hy).resolve_right fun h => (hs.1 y hy).not_gt h.1).2

private theorem order_of_feasible {i : TotalCompletionTimeWithReleaseTimesInstance}
    (h : TotalCompletionTimeWithReleaseTimesFeasible i) :
    ∃ js, js.Perm i.1 ∧ cost 0 js ≤ i.2 := by
  obtain ⟨σ, ⟨hinj, hsep⟩, hr, hsum⟩ := h
  let l := ofFn fun j : Task i => (i.1.get j, σ j)
  let cmp := fun x y : Entry => decide (x.2 ≤ y.2)
  have hp := mergeSort_perm l cmp
  have ha : l.Pairwise apart := by
    rw [pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [l, List.getElem_ofFn]
    have hne : σ ⟨a, by simpa [l] using ha⟩ ≠ σ ⟨b, by simpa [l] using hb⟩ :=
      fun he => hab.ne (congrArg Fin.val (hinj he))
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨h, hsep _ _ h⟩
    · exact Or.inr ⟨h, hsep _ _ h⟩
  have hs : (l.mergeSort cmp).Pairwise fun x y => x.2 ≤ y.2 := by
    have h := pairwise_mergeSort (le := cmp)
      (by simp only [cmp, decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _) l
    simpa only [cmp, decide_eq_true_eq] using h
  refine ⟨_, (hp.map Prod.fst).trans ?_, (cost_le (ha.perm hp.symm (fun h => h.symm)) hs
    (fun x hx => ?_) 0 (fun _ _ => Nat.zero_le _)).trans ?_⟩
  · unfold l
    rw [map_ofFn, show Prod.fst ∘ (fun j : Task i => (i.1.get j, σ j)) = i.1.get from rfl,
      ofFn_get]
  · obtain ⟨j, rfl⟩ := mem_ofFn.mp (hp.mem_iff.mp hx)
    exact hr j
  · rw [(hp.map finish).sum_eq]
    unfold l
    rw [map_ofFn, sum_ofFn]
    exact hsum

private theorem place (js : List Job) (t : ℕ) (hp : ∀ j ∈ js, 0 < j.1) :
    ∃ l : List Entry, l.map Prod.fst = js ∧ l.Pairwise apart ∧
      (∀ x ∈ l, t ≤ x.2 ∧ x.1.2 ≤ x.2) ∧ (l.map finish).sum = cost t js := by
  induction js generalizing t with
  | nil => exact ⟨[], rfl, .nil, by simp, rfl⟩
  | cons j js ih =>
    rw [forall_mem_cons] at hp
    obtain ⟨l, hl, ha, hr, hc⟩ := ih (max t j.2 + j.1) hp.2
    refine ⟨(j, max t j.2) :: l, by simp [hl], pairwise_cons.mpr ⟨?_, ha⟩,
      forall_mem_cons.mpr ⟨⟨le_max_left _ _, le_max_right _ _⟩,
        fun x hx => ⟨le_trans (le_max_left _ _) ((Nat.le_add_right _ _).trans (hr x hx).1),
          (hr x hx).2⟩⟩, by simp [cost, finish, hc]⟩
    intro x hx
    exact Or.inl ⟨lt_of_lt_of_le (Nat.lt_add_of_pos_right hp.1) (hr x hx).1, (hr x hx).1⟩

private theorem feasible_of_order {i : TotalCompletionTimeWithReleaseTimesInstance}
    (hw : WellFormed i) {js : List Job} (hp : js.Perm i.1) (hc : cost 0 js ≤ i.2) :
    TotalCompletionTimeWithReleaseTimesFeasible i := by
  obtain ⟨l, hl, ha, hr, he⟩ := place js 0 fun j hj => hw.1 j (hp.mem_iff.mp hj)
  obtain ⟨g, hg, hm⟩ := lift_grouped_perm Prod.fst l [i.1] (by simpa [hl] using hp.symm)
  let z := g.flatten
  have hz : z.map Prod.fst = i.1 := by simp [z, map_flatten, hm]
  have hs := ha.perm hg.symm (fun h => h.symm)
  have heq : i.1.length = z.length := by rw [← hz, length_map]
  let f := fun j : Task i => z.get (Fin.cast heq j)
  have hf : ∀ j, (f j).1 = i.1.get j := by
    intro j
    have hh := congrArg (fun a : List Job => a[j.val]?) hz
    simpa [getElem?_eq_getElem j.isLt, f, getElem?_eq_getElem (heq ▸ j.isLt : j.val < z.length)]
      using hh
  have hd (a b : Task i) (h : a ≠ b) : apart (f a) (f b) := by
    have hpair := pairwise_iff_get.mp hs
    rcases lt_or_gt_of_ne h with h | h
    · exact hpair (Fin.cast heq a) (Fin.cast heq b) h
    · exact (hpair (Fin.cast heq b) (Fin.cast heq a) h).symm
  refine ⟨fun j => (f j).2, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b hab
    by_contra h
    rcases hd a b h with h | h
    · exact h.1.ne hab
    · exact h.1.ne hab.symm
  · intro a b hab
    have h := hd b a (fun e => by subst b; exact lt_irrefl _ hab)
    simpa only [finish, hf, taskLength] using (h.resolve_right fun e => hab.not_gt e.1).2
  · intro j
    have h := (hr (f j) (hg.mem_iff.mp (get_mem z (Fin.cast heq j)))).2
    rwa [hf] at h
  · have hfn : ofFn f = z := by
      refine ext_getElem (by simp [heq]) fun k hk hk' => ?_
      simp [f]
    have h := (hg.map finish).sum_eq.trans he
    change (z.map finish).sum = _ at h
    rw [← hfn, map_ofFn, sum_ofFn] at h
    simpa only [Function.comp_apply, finish, hf, taskLength] using h.le.trans hc

/-! ### A lower bound for two lists of processing times -/

-- Total completion time with no idle time and all jobs available at time zero.
private def score : List ℕ → ℕ
  | [] => 0
  | x :: xs => (xs.length + 1) * x + score xs

private theorem score_append (xs ys : List ℕ) :
    score (xs ++ ys) = score xs + ys.length * xs.sum + score ys := by
  induction xs with
  | nil => simp [score]
  | cons x xs ih => simp only [cons_append, score, length_append, sum_cons, ih]; ring

-- A job of length x earns min(x,b) for each threshold b. The total credit exceeds
-- the score by at most a fixed allowance, regardless of the number of jobs.
private def credit (bs : List ℕ) (x : ℕ) := (bs.map (min x)).sum

private def allowance : List ℕ → ℕ
  | [] => 0
  | b :: bs => bs.length * b + allowance bs

private theorem credit_le (bs : List ℕ) (x : ℕ) : credit bs x ≤ bs.length * x := by
  simpa only [credit, length_map, smul_eq_mul] using
    (bs.map (min x)).sum_le_length_nsmul x (by simp)

private theorem credit_cons (b : ℕ) (bs xs : List ℕ) :
    (xs.map (credit (b :: bs))).sum =
      (xs.map fun x => min x b).sum + (xs.map (credit bs)).sum := by
  exact sum_map_add (l := xs) (f := fun x => min x b) (g := credit bs)

private theorem row_bound (bs xs : List ℕ) :
    (xs.map (credit bs)).sum ≤ score xs + allowance bs := by
  induction bs generalizing xs with
  | nil => simp [show credit [] = fun _ => 0 from rfl]
  | cons b bs ih =>
    induction xs with
    | nil => simp
    | cons x xs ih' =>
      by_cases h : bs.length ≤ xs.length
      · have hx : credit (b :: bs) x ≤ (xs.length + 1) * x :=
          (credit_le (b :: bs) x).trans (Nat.mul_le_mul_right x (Nat.succ_le_succ h))
        rw [map_cons, sum_cons, score]
        omega
      · have hmin : ((x :: xs).map fun y => min y b).sum ≤ (xs.length + 1) * b := by
          simpa only [length_map, length_cons, smul_eq_mul] using
            ((x :: xs).map fun y => min y b).sum_le_length_nsmul b (by simp)
        rw [credit_cons, allowance]
        have hle := hmin.trans (Nat.mul_le_mul_right b (show xs.length + 1 ≤ bs.length by omega))
        have := ih (x :: xs)
        omega

private theorem row_step {x b : ℕ} {xs bs : List ℕ}
    (hlen : xs.length = bs.length) (hx : ∀ a ∈ b :: bs, x ≤ a) (hb : ∀ y ∈ xs, b ≤ y)
    (h : (xs.map (credit bs)).sum = score xs + allowance bs) :
    ((x :: xs).map (credit (b :: bs))).sum = score (x :: xs) + allowance (b :: bs) := by
  have hc : credit (b :: bs) x = (bs.length + 1) * x := by
    unfold credit
    rw [map_congr_left (g := fun _ => x) (fun a ha => min_eq_left (hx a ha)), map_const',
      sum_replicate_nat, length_cons]
  have hm : (xs.map fun y => min y b).sum = xs.length * b := by
    rw [map_congr_left (g := fun _ => b) (fun y hy => min_eq_right (hb y hy)), map_const',
      sum_replicate_nat]
  rw [map_cons, sum_cons, hc, credit_cons, h, hm, score, allowance, hlen]
  omega

private theorem two_rows {lo hi e l : List ℕ} (hp : (e ++ l).Perm (lo ++ hi))
    (hl : (lo.map (credit hi)).sum = score lo + allowance hi)
    (hh : (hi.map (credit hi)).sum = score hi + allowance hi) :
    score lo + score hi ≤ score e + score l := by
  have h := (hp.map (credit hi)).sum_eq
  simp only [map_append, sum_append, hl, hh] at h
  have := row_bound hi e
  have := row_bound hi l
  omega

/-! ### The cut at the first job released at R -/

private def jobs (r : ℕ) (xs : List ℕ) : List Job := xs.map fun x => (x, r)

private theorem lengths_jobs (r : ℕ) (xs : List ℕ) : (jobs r xs).map Prod.fst = xs := by
  simp [jobs, Function.comp_def]

private theorem cost_ready (js : List Job) (t : ℕ) (h : ∀ j ∈ js, j.2 ≤ t) :
    cost t js = js.length * t + score (js.map Prod.fst) := by
  induction js generalizing t with
  | nil => simp [cost, score]
  | cons j js ih =>
    rw [forall_mem_cons] at h
    rw [cost, max_eq_left h.1, ih _ (fun x hx => (h.2 x hx).trans (Nat.le_add_right _ _)),
      length_cons, map_cons, score, length_map]
    ring

private theorem cost_prefix (e : List ℕ) (js : List Job) (t : ℕ) :
    cost t (jobs 0 e ++ js) = e.length * t + score e + cost (t + e.sum) js := by
  induction e generalizing t with
  | nil => simp [jobs, score]
  | cons x xs ih =>
    change cost t ((x, 0) :: (jobs 0 xs ++ js)) = _
    simp only [cost, Nat.max_zero, ih, length_cons, score, sum_cons, add_assoc]
    ring

private theorem cut {R : ℕ} (js : List Job) (h : ∀ j ∈ js, j.2 = 0 ∨ j.2 = R) :
    ∃ (e : List ℕ) (s : List Job), js = jobs 0 e ++ s ∧
      ∀ t, cost t s = s.length * max t R + score (s.map Prod.fst) := by
  induction js with
  | nil => exact ⟨[], [], rfl, by simp [cost, score]⟩
  | cons j js ih =>
    rw [forall_mem_cons] at h
    rcases h.1 with hj | hj
    · obtain ⟨e, s, he, hs⟩ := ih h.2
      exact ⟨j.1 :: e, s, by simp [jobs, he, ← hj], hs⟩
    · refine ⟨[], j :: js, rfl, fun t => ?_⟩
      have hr : ∀ x ∈ js, x.2 ≤ max t R + j.1 := by
        intro x hx
        rcases h.2 x hx with h | h <;> omega
      rw [cost, hj, cost_ready js _ hr, length_cons, map_cons, score, length_map]
      ring

private theorem split_order {R : ℕ} (hR : 0 < R) {xs us : List ℕ} {js : List Job}
    (hp : js.Perm (jobs 0 xs ++ jobs R us)) :
    ∃ e l s : List ℕ, (e ++ l).Perm xs ∧ s.Perm (l ++ us) ∧
      cost 0 js = score e + (s.length * max e.sum R + score s) := by
  obtain ⟨e, v, rfl, hv⟩ := cut (R := R) js (by
    intro j hj
    have := hp.mem_iff.mp hj
    simp only [jobs, mem_append, mem_map] at this
    rcases this with ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;> simp)
  have hfilter := (hp.filter fun j => j.2 == 0).map Prod.fst
  have h0 (ys : List ℕ) : ((jobs 0 ys).filter fun j => j.2 == 0) = jobs 0 ys :=
    filter_eq_self.mpr (by simp [jobs])
  have h1 : ((jobs R us).filter fun j => j.2 == 0) = [] :=
    filter_eq_nil_iff.mpr (by simp [jobs, hR.ne'])
  simp only [filter_append, h0, h1, append_nil, map_append, lengths_jobs] at hfilter
  refine ⟨e, _, v.map Prod.fst, hfilter, ?_, ?_⟩
  · have hall := hp.map Prod.fst
    simp only [map_append, lengths_jobs] at hall
    have h := hall.trans (hfilter.symm.append_right us)
    rw [append_assoc] at h
    exact (perm_append_left_iff e).mp h
  · rw [cost_prefix, hv, length_map, Nat.mul_zero, zero_add, zero_add]

-- Move a unit job to the front of the remaining list. Each job it passes is at least as long.
private theorem units_first {s rest : List ℕ} {m : ℕ}
    (hp : s.Perm (replicate m 1 ++ rest)) (h : ∀ x ∈ s, 1 ≤ x) :
    ∃ v, v.Perm rest ∧ score (replicate m 1 ++ v) ≤ score s := by
  induction m generalizing s with
  | zero => exact ⟨s, by simpa using hp, le_rfl⟩
  | succ m ih =>
    rw [replicate_succ, cons_append] at hp
    obtain ⟨a, b, rfl⟩ := append_of_mem (hp.mem_iff.mpr mem_cons_self)
    have hp' := (perm_middle.symm.trans hp).cons_inv
    obtain ⟨v, hv, hc⟩ := ih hp' (fun x hx => h x (by
      rw [mem_append] at hx
      simp only [mem_append, mem_cons]
      tauto))
    have ha : a.length ≤ a.sum := by
      simpa using a.length_nsmul_le_sum 1 fun x hx => h x (mem_append_left _ hx)
    refine ⟨v, hv, ?_⟩
    rw [replicate_succ, cons_append, score]
    have he := (hp'.trans ((Perm.refl _).append hv.symm)).length_eq
    rw [← he, length_append]
    rw [score_append a b, score_append (replicate m 1) v] at hc
    simp only [score_append, score, length_cons, Nat.mul_one, Nat.add_mul, Nat.one_mul]
    omega

private theorem long_last {s l : List ℕ} {H : ℕ} (hp : s.Perm (H :: l))
    (h : ∀ x ∈ l, x ≤ H) : ∃ v, v.Perm l ∧ score (v ++ [H]) ≤ score s := by
  obtain ⟨a, b, rfl⟩ := append_of_mem (hp.mem_iff.mpr mem_cons_self)
  have hv := (perm_middle.symm.trans hp).cons_inv
  have hb : b.sum ≤ b.length * H := by
    simpa only [smul_eq_mul] using b.sum_le_length_nsmul H fun x hx =>
      h x (hv.mem_iff.mp (mem_append_right _ hx))
  refine ⟨a ++ b, hv, ?_⟩
  simp only [score_append, score, length_cons, length_nil, sum_append]
  nlinarith

/-! ### The cost of the two parts -/

private def total (m H t k z c : ℕ) :=
  c + score (replicate m 1) + (k + 1) * (t + m) + m * t + z + H

private theorem cost_lower {R H m : ℕ} (hR : 0 < R) (hH : 0 < H) {xs : List ℕ}
    (hb : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ H) {js : List Job}
    (hp : js.Perm (jobs 0 xs ++ jobs R (replicate m 1 ++ [H]))) :
    ∃ e l : List ℕ, (e ++ l).Perm xs ∧
      total m H (max e.sum R) l.length l.sum (score e + score l) ≤ cost 0 js := by
  obtain ⟨e, l, s, he, hs, hc⟩ := split_order hR hp
  have hl (x) (hx : x ∈ l) := hb x (he.mem_iff.mp (mem_append_right _ hx))
  have hs' : s.Perm (replicate m 1 ++ H :: l) := by
    simpa only [append_assoc, singleton_append] using hs.trans perm_append_comm
  obtain ⟨v, hv, hu⟩ := units_first hs' (by
    intro x hx
    rcases mem_append.mp (hs'.mem_iff.mp hx) with hx | hx
    · exact (mem_replicate.mp hx).2.ge
    · rcases mem_cons.mp hx with rfl | hx
      · exact hH
      · exact (hl x hx).1)
  obtain ⟨w, hw, hw'⟩ := long_last hv (fun x hx => (hl x hx).2)
  refine ⟨e, w, (hw.append_left e).trans he, ?_⟩
  · have hlen := hs'.length_eq
    simp only [length_append, length_replicate, length_cons] at hlen
    have hvl := hv.length_eq
    rw [length_cons] at hvl
    rw [hc, hlen, total, hw.length_eq]
    rw [score_append, hvl, sum_replicate_nat] at hu
    simp only [score_append, score, length_cons, length_nil] at hw'
    nlinarith

private theorem cost_upper (e l : List ℕ) (m H R : ℕ) (he : e.sum = R) :
    let u := jobs R (replicate m 1)
    let js := jobs 0 e ++ (u ++ jobs 0 l ++ jobs R [H])
    js.Perm (jobs 0 (e ++ l) ++ jobs R (replicate m 1 ++ [H])) ∧
      cost 0 js = total m H R l.length l.sum (score e + score l) := by
  intro u js
  constructor
  · simp only [js, u, jobs, map_append, append_assoc]
    exact (perm_append_comm_assoc _ _ _).append_left _
  · have hr : ∀ j ∈ u ++ jobs 0 l ++ jobs R [H], j.2 ≤ R := by
      simp only [forall_mem_append]
      simp [u, jobs]
    unfold js
    rw [cost_prefix, he, zero_add, Nat.mul_zero, zero_add, cost_ready _ _ hr]
    simp only [u, map_append, lengths_jobs]
    simp only [length_append, jobs, length_map, length_replicate,
      length_cons, length_nil, score_append, sum_append, sum_replicate_nat, score, total]
    ring

private def count (n : ℕ) := (n + 1) * (2 * n + 2)

-- With more than n early jobs the first part overruns R by at least Z. Otherwise,
-- the final job charges for any idle time up to R, and the unit jobs for lateness.
private theorem tight {n R H Z a k z c d : ℕ} (hZ : 0 < Z)
    (hR : R + count n ≤ (2 * n + 1) * Z) (hwork : a + z = 2 * R)
    (hbig : k < n → R + Z ≤ a) (hcd : c ≤ d)
    (hc : total (count n) H (max a R) k z d ≤ total (count n) H R n R c) : a = R := by
  let t := max a R
  have ha : a ≤ t := le_max_left _ _
  have ht : R ≤ t := le_max_right _ _
  have he : k * (t + count n) + (count n * t) + t + z ≤
      n * (R + count n) + (count n * R) + R + R := by
    unfold total at hc
    dsimp [t]
    nlinarith only [hc, hcd]
  by_cases hk : k < n
  · have h₁ := Nat.mul_le_mul_left (count n) ((hbig hk).trans ha)
    have h₂ := Nat.mul_le_mul_left n hR
    have h₃ : n * ((2 * n + 1) * Z) < count n * Z := by
      rw [← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by unfold count; nlinarith) hZ
    have h₄ : R + R ≤ t + z := by omega
    nlinarith only [he, h₁, h₂, h₃, h₄, Nat.zero_le (k * (t + count n))]
  · have h₁ := Nat.mul_le_mul (le_of_not_gt hk) (Nat.add_le_add_right ht (count n))
    have h₂ := Nat.mul_le_mul_left (count n) ht
    have h₃ : count n * t = count n * R := by omega
    have hm : 0 < count n := by unfold count; exact Nat.mul_pos (by omega) (by omega)
    have := Nat.eq_of_mul_eq_mul_left hm h₃
    omega

/-! ### One pair per input occurrence -/

private def low (d b : ℕ) (xs : List ℕ) := (xs.zipIdx b).map fun p => p.2 * d
private def high (d b : ℕ) (xs : List ℕ) := (xs.zipIdx b).map fun p => p.2 * d + p.1 * 2

private theorem low_cons (d b a : ℕ) (xs : List ℕ) :
    low d b (a :: xs) = b * d :: low d (b + 1) xs := by simp [low, zipIdx_cons]

private theorem high_cons (d b a : ℕ) (xs : List ℕ) :
    high d b (a :: xs) = (b * d + a * 2) :: high d (b + 1) xs := by simp [high, zipIdx_cons]

private theorem high_sum (d b : ℕ) (xs : List ℕ) :
    (high d b xs).sum = (low d b xs).sum + xs.sum * 2 := by
  induction xs generalizing b with
  | nil => rfl
  | cons a xs ih => rw [low_cons, high_cons, sum_cons, sum_cons, sum_cons, ih]; omega

private theorem low_bounds (d b : ℕ) (xs : List ℕ) (x : ℕ) (hx : x ∈ low d b xs) :
    b * d ≤ x ∧ x ≤ (b + xs.length) * d := by
  obtain ⟨⟨a, i⟩, h, rfl⟩ := mem_map.mp hx
  exact ⟨Nat.mul_le_mul_right _ (mem_zipIdx h).1, Nat.mul_le_mul_right _ (mem_zipIdx h).2.1.le⟩

private theorem high_bounds {d : ℕ} {xs : List ℕ} (hd : xs.sum * 2 < d) (b x : ℕ)
    (hx : x ∈ high d b xs) : b * d ≤ x ∧ x ≤ (b + xs.length) * d := by
  obtain ⟨⟨a, i⟩, h, rfl⟩ := mem_map.mp hx
  obtain ⟨h₁, h₂, h₃⟩ := mem_zipIdx h
  have ha : a ≤ xs.sum := by
    have hm : a ∈ xs := h₃ ▸ getElem_mem _
    simpa using (singleton_sublist.mpr hm).sum_le_sum (fun _ _ => Nat.zero_le _)
  refine ⟨(Nat.mul_le_mul_right d h₁).trans (Nat.le_add_right _ _), ?_⟩
  apply le_trans _ (Nat.mul_le_mul_right d (show i + 1 ≤ b + xs.length from h₂))
  simp only [Nat.add_mul, Nat.one_mul]
  omega

private theorem row_equalities {d : ℕ} {xs : List ℕ} (hd : xs.sum * 2 < d) (b : ℕ) :
    let lo := low d b xs
    let hi := high d b xs
    (lo.map (credit hi)).sum = score lo + allowance hi ∧
    (hi.map (credit hi)).sum = score hi + allowance hi := by
  induction xs generalizing b with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    rw [sum_cons] at hd
    have hd' : xs.sum * 2 < d := by omega
    obtain ⟨hl, hh⟩ := ih hd' (b + 1)
    have hb : b * d + x * 2 ≤ (b + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hs (y) (hy : y ∈ high d (b + 1) xs) := hb.trans (high_bounds hd' _ _ hy).1
    simp only [low_cons, high_cons]
    constructor
    · exact row_step (by simp [low, high])
        (forall_mem_cons.mpr ⟨Nat.le_add_right _ _, fun y hy =>
          (Nat.le_add_right _ _).trans (hs y hy)⟩)
        (fun y hy => hb.trans (low_bounds _ _ _ y hy).1) hl
    · exact row_step rfl (forall_mem_cons.mpr ⟨le_rfl, hs⟩) hs hh

private theorem split_pair {u v e l : List ℕ} (hp : (e ++ l).Perm (u ++ v))
    (hc : score e + score l = score u + score v)
    (he : e.length = u.length) (hl : l.length = u.length) (hv : v.length = u.length)
    (a b x y : ℕ) (h : [a, b].Perm [x, y]) :
    ((a :: e) ++ (b :: l)).Perm ((x :: u) ++ (y :: v)) ∧
    score (a :: e) + score (b :: l) = score (x :: u) + score (y :: v) := by
  constructor
  · rw [cons_append, cons_append]
    have h' : (a :: b :: (e ++ l)).Perm (x :: y :: (u ++ v)) := h.append hp
    exact (perm_middle.cons a).trans (h'.trans (perm_middle.symm.cons x))
  · have hs := h.sum_eq
    simp only [sum_cons, sum_nil, add_zero] at hs
    simp only [score, he, hl, hv]
    nlinarith only [hc, congrArg (fun z => (u.length + 1) * z) hs]

private theorem split_pairs {xs ys : List ℕ} (h : ys.Sublist xs) (d b : ℕ) :
    let u := low d b xs
    let v := high d b xs
    ∃ e l : List ℕ, (e ++ l).Perm (u ++ v) ∧ score e + score l = score u + score v ∧
      e.length = xs.length ∧ l.length = xs.length ∧ e.sum = u.sum + ys.sum * 2 := by
  induction h generalizing b with
  | slnil => exact ⟨[], [], .refl _, rfl, rfl, rfl, rfl⟩
  | @cons ys xs a h ih =>
    obtain ⟨e, l, hp, hc, he, hl, hs⟩ := ih (b + 1)
    have hl' : (low d (b + 1) xs).length = xs.length := by simp [low]
    have hh' : (high d (b + 1) xs).length = xs.length := by simp [high]
    have ht := split_pair hp hc (he.trans hl'.symm) (hl.trans hl'.symm) (hh'.trans hl'.symm)
      (b * d) (b * d + a * 2) _ _ (.refl _)
    simp only [low_cons, high_cons]
    refine ⟨b * d :: e, (b * d + a * 2) :: l, ht.1, ht.2, by simp [he], by simp [hl], ?_⟩
    simp only [sum_cons, hs]
    omega
  | @cons_cons ys xs a h ih =>
    obtain ⟨e, l, hp, hc, he, hl, hs⟩ := ih (b + 1)
    have hl' : (low d (b + 1) xs).length = xs.length := by simp [low]
    have hh' : (high d (b + 1) xs).length = xs.length := by simp [high]
    have ht := split_pair hp hc (he.trans hl'.symm) (hl.trans hl'.symm) (hh'.trans hl'.symm)
      (b * d + a * 2) (b * d) _ _ (.swap _ _ [])
    simp only [low_cons, high_cons]
    refine ⟨(b * d + a * 2) :: e, b * d :: l, ht.1, ht.2, by simp [he], by simp [hl], ?_⟩
    simp only [sum_cons, hs]
    omega

-- Reduce the early load modulo d. Only the second member of a pair contributes,
-- and even taking every second member cannot wrap around.
private theorem extract {xs e l : List ℕ} {d b : ℕ} (hd : xs.sum * 2 < d)
    (hp : (e ++ l).Perm (low d b xs ++ high d b xs))
    (he : e.sum = (low d b xs).sum + xs.sum) : Partition.PartitionFeasible xs := by
  obtain ⟨w, hw, hs⟩ := (prefix_append e l).sublist.subperm.trans hp.subperm
  obtain ⟨u, v, rfl, hu, hv⟩ := sublist_append_iff.mp hs
  obtain ⟨i, _, rfl⟩ := sublist_map_iff.mp hu
  obtain ⟨j, hj, rfl⟩ := sublist_map_iff.mp hv
  have hy := hj.map Prod.fst
  rw [zipIdx_map_fst] at hy
  have hy' := hy.sum_le_sum (fun _ _ => Nat.zero_le _)
  refine ⟨_, hy, ?_⟩
  have h := hw.sum_eq.trans he
  rw [sum_append, sum_map_add, sum_map_mul_right i Prod.snd, sum_map_mul_right j Prod.snd,
    sum_map_mul_right j Prod.fst, low, sum_map_mul_right _ Prod.snd] at h
  have hmod := congrArg (· % d) h
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (show (j.map Prod.fst).sum * 2 < d by
    omega), Nat.mod_eq_of_lt (show xs.sum < d by omega)] at hmod
  exact hmod

private def base (n : ℕ) := 2 * (n * n + count n + 2)

private theorem release_bound (xs : List ℕ) {d : ℕ} (hd : xs.sum * 2 < d) :
    let n := xs.length
    let Z := (n * n + count n + 2) * d
    (low d (base n) xs).sum + xs.sum + count n ≤ (2 * n + 1) * Z := by
  intro n Z
  have hb := (low d (base n) xs).sum_le_length_nsmul ((base n + n) * d)
    fun x hx => (low_bounds d (base n) xs x hx).2
  simp only [smul_eq_mul, low, length_map, length_zipIdx] at hb
  have hm := Nat.le_mul_of_pos_right (count n) (show 0 < d by omega)
  change (low d (base n) xs).sum ≤ n * ((base n + n) * d) at hb
  unfold Z
  unfold base at *
  nlinarith only [hb, hm, hd]

private def instanceOf (xs : List ℕ) : TotalCompletionTimeWithReleaseTimesInstance :=
  let n := xs.length
  let d := xs.sum * 2 + 1
  let b := base n
  let u := low d b xs
  let v := high d b xs
  let R := u.sum + xs.sum
  let H := (b + n) * d
  (jobs 0 (u ++ v) ++ jobs R (replicate (count n) 1 ++ [H]),
    total (count n) H R n R (score u + score v))

private theorem instance_correct (xs : List ℕ) :
    (WellFormed (instanceOf xs) ∧ TotalCompletionTimeWithReleaseTimesFeasible (instanceOf xs)) ↔
      Partition.PartitionFeasible xs := by
  let n := xs.length
  let d := xs.sum * 2 + 1
  let b := base n
  let u := low d b xs
  let v := high d b xs
  let R := u.sum + xs.sum
  let H := (b + n) * d
  let m := count n
  let Z := (n * n + count n + 2) * d
  have hd : xs.sum * 2 < d := Nat.lt_succ_self _
  have hZ : 0 < Z := Nat.mul_pos (by omega) (by omega)
  have hb : b * d = 2 * Z := by simp only [b, base, Z, mul_assoc]
  have hH : 0 < H := lt_of_lt_of_le (show 0 < b * d by omega)
    (Nat.mul_le_mul_right d (Nat.le_add_right b n))
  have hlen : u.length = n := by simp [u, low, n]
  have hvlen : v.length = n := by simp [v, high, n]
  have hsum : (u ++ v).sum = 2 * R := by
    unfold R v u
    rw [sum_append, high_sum]
    omega
  have bounds (x) (hx : x ∈ u ++ v) : b * d ≤ x ∧ x ≤ H := by
    rcases mem_append.mp hx with h | h
    · exact low_bounds _ _ _ x h
    · exact high_bounds hd b x h
  have pos (x) (hx : x ∈ u ++ v) : 1 ≤ x ∧ x ≤ H :=
    ⟨le_trans (by omega : 1 ≤ b * d) (bounds x hx).1, (bounds x hx).2⟩
  have hw : WellFormed (instanceOf xs) := by
    constructor
    · change ∀ j ∈ jobs 0 (u ++ v) ++ jobs R (replicate m 1 ++ [H]), 0 < j.1
      intro j hj
      rcases mem_append.mp hj with hj | hj
      · obtain ⟨x, hx, rfl⟩ := mem_map.mp hj
        exact (pos x hx).1
      · obtain ⟨x, hx, rfl⟩ := mem_map.mp hj
        rcases mem_append.mp hx with hx | hx
        · exact (mem_replicate.mp hx).2.ge
        · exact (mem_singleton.mp hx).symm ▸ hH
    · change 0 < total m H R n R (score u + score v)
      exact Nat.add_pos_right _ hH
  rw [and_iff_right hw]
  constructor
  · intro h
    by_cases hR : R = 0
    · have : xs.sum = 0 := by unfold R at hR; omega
      exact ⟨[], nil_sublist _, by simp [this]⟩
    obtain ⟨js, hp, hc⟩ := order_of_feasible h
    change js.Perm (jobs 0 (u ++ v) ++ jobs R (replicate m 1 ++ [H])) at hp
    obtain ⟨e, l, he, hle⟩ := cost_lower (Nat.pos_of_ne_zero hR) hH pos hp
    have hwork := he.sum_eq.trans hsum
    rw [sum_append] at hwork
    have hr : R + count n ≤ (2 * n + 1) * Z := release_bound xs hd
    have hbig : l.length < n → R + Z ≤ e.sum := by
      intro hl
      have hlen' := he.length_eq
      rw [length_append, length_append, hlen, hvlen] at hlen'
      have h₁ : e.length * (b * d) ≤ e.sum := by
        simpa only [smul_eq_mul] using e.length_nsmul_le_sum (b * d) fun x hx =>
          (bounds x (he.mem_iff.mp (mem_append_left _ hx))).1
      rw [hb] at h₁
      have h₂ := Nat.mul_le_mul_right (2 * Z) (show n + 1 ≤ e.length by omega)
      nlinarith only [hr, h₁, h₂, Nat.zero_le (count n)]
    obtain ⟨hu, hv⟩ := row_equalities hd b
    exact extract hd he (tight hZ hr hwork hbig (two_rows he hu hv) (hle.trans hc))
  · rintro ⟨ys, hy, hys⟩
    obtain ⟨e, l, hp, hc, _, hl, hz⟩ := split_pairs hy d b
    have he : e.sum = R := by rw [hz, hys]
    have hwork := hp.sum_eq.trans hsum
    rw [sum_append, he] at hwork
    have hlate : l.sum = R := by omega
    obtain ⟨hperm, heq⟩ := cost_upper e l m H R he
    have hmap := (hp.map fun x => (x, 0)).append_right (jobs R (replicate m 1 ++ [H]))
    refine feasible_of_order hw (hperm.trans hmap) ?_
    rw [heq, hl, hlate, hc]
    exact le_rfl

/-! ### Polynomial time on binary encodings -/

-- The target field of the existing PARTITION to SUBSET-SUM reduction is the list sum.
private theorem poly_sum : PolyRaw (fun xs : List ℕ => xs.sum) := by
  have h : PolyRaw (fun xs : List ℕ => (xs.sum, xs.map (· * 2))) := by
    refine ⟨_, Partition.MembershipMachine.isPolyTime_reduceToSubsetSum, fun xs => ?_⟩
    rw [Partition.reduceToSubsetSum, bitDecode_bitEncode]
    exact (Cslib.Complexity.Karp.SSVerify.bitEncode_cons_eq_encodeSS _ _).symm
  exact h.comp PolyRaw.fst

private theorem score_zip (xs : List ℕ) (b : ℕ) :
    ((xs.zipIdx b).map fun p => (b + xs.length - p.2) * p.1).sum = score xs := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [zipIdx_cons, map_cons, sum_cons, length_cons, score]
    rw [show b + (xs.length + 1) - b = xs.length + 1 by omega,
      show b + (xs.length + 1) = b + 1 + xs.length by omega, ih]

private theorem poly_score : PolyRaw score := by
  have h : PolyRaw (fun xs : List ℕ => xs.zipIdx.map fun p => (xs.length - p.2) * p.1) :=
    PolyRaw.listMapIdx (h := fun xs : List ℕ => xs) PolyRaw.id
      (((PolyRaw.fst.comp PolyRaw.length).natSub (PolyRaw.snd.comp PolyRaw.snd)).natMul
        (PolyRaw.snd.comp PolyRaw.fst))
  exact (h.comp poly_sum).congr fun xs => by simpa using score_zip xs 0

private theorem poly_units : PolyRaw (fun xs : List ℕ => replicate (count xs.length) 1) := by
  have hn : PolyRaw (fun xs : List ℕ => xs.length) := PolyRaw.length
  have hm : PolyRaw (fun xs : List ℕ => count xs.length) :=
    (hn.natAdd (PolyRaw.const 1)).natMul (((PolyRaw.const 2).natMul hn).natAdd (PolyRaw.const 2))
  have hr := hm.range ((Polynomial.X + 1) * (2 * Polynomial.X + 2)) (by
    intro xs
    have h := PolyRaw.length_le_encode_list xs
    simp only [count, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat]
    exact Nat.mul_le_mul (by omega) (by omega))
  exact (PolyRaw.listMap (f := fun _ _ => 1) hr (PolyRaw.const 1)).congr
    fun xs => by simp [map_const']

private theorem poly_instance : PolyRaw instanceOf := by
  have hn : PolyRaw (fun xs : List ℕ => xs.length) := PolyRaw.length
  have hd : PolyRaw (fun xs : List ℕ => xs.sum * 2 + 1) :=
    (poly_sum.natMul (PolyRaw.const 2)).natAdd (PolyRaw.const 1)
  have hm : PolyRaw (fun xs : List ℕ => count xs.length) :=
    (poly_units.comp PolyRaw.length).congr (fun _ => length_replicate)
  have hb : PolyRaw (fun xs : List ℕ => base xs.length) :=
    (PolyRaw.const 2).natMul (((hn.natMul hn).natAdd hm).natAdd (PolyRaw.const 2))
  have hp : PolyRaw (fun xs : List ℕ => xs.zipIdx (base xs.length)) := by
    refine (PolyRaw.listMapIdx (f := fun xs : List ℕ => fun p => (p.1, base xs.length + p.2))
      PolyRaw.id ((PolyRaw.snd.comp PolyRaw.fst).pair
        ((PolyRaw.fst.comp hb).natAdd (PolyRaw.snd.comp PolyRaw.snd)))).congr fun xs => ?_
    rw [zipIdx_eq_map_add (i := base xs.length)]
  have hmul : PolyRaw (fun p : List ℕ × (ℕ × ℕ) => p.2.2 * (p.1.sum * 2 + 1)) :=
    (PolyRaw.snd.comp PolyRaw.snd).natMul (PolyRaw.fst.comp hd)
  have hu : PolyRaw (fun xs : List ℕ => low (xs.sum * 2 + 1) (base xs.length) xs) :=
    PolyRaw.listMap hp hmul
  have hv : PolyRaw (fun xs : List ℕ => high (xs.sum * 2 + 1) (base xs.length) xs) :=
    PolyRaw.listMap hp (hmul.natAdd ((PolyRaw.snd.comp PolyRaw.fst).natMul (PolyRaw.const 2)))
  have hr := (hu.comp poly_sum).natAdd poly_sum
  have hH := (hb.natAdd hn).natMul hd
  have hc := (hu.comp poly_score).natAdd (hv.comp poly_score)
  have hk := (((((hc.natAdd (poly_units.comp poly_score)).natAdd
    ((hn.natAdd (PolyRaw.const 1)).natMul (hr.natAdd hm))).natAdd
    (hm.natMul hr)).natAdd hr).natAdd hH)
  exact ((PolyRaw.listMap (hu.append hv) (PolyRaw.snd.pair (PolyRaw.const 0))).append
    (PolyRaw.listMap (poly_units.append hH.singleton)
      (PolyRaw.snd.pair (PolyRaw.fst.comp hr)))).pair hk

private def reduce (x : List Bool) := bitEncode ((bitDecode x).elim ([], 0) instanceOf)

private theorem reduce_correct (x : List Bool) :
    Partition.partitionDec x = totalCompletionTimeWithReleaseTimesDec (reduce x) := by
  classical
  unfold Partition.partitionDec totalCompletionTimeWithReleaseTimesDec reduce
  rw [bitDecode_bitEncode]
  cases bitDecode (α := List ℕ) x with
  | none => simp [WellFormed]
  | some xs =>
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    exact (instance_correct xs).symm

/-- **SAT reduces to SEQUENCING TO MINIMIZE TOTAL COMPLETION TIME WITH RELEASE TIMES.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS4]; Lenstra, Rinnooy Kan, and
Brucker (1977), Theorem 4(a). -/
public theorem satDec_polyManyOneRed_totalCompletionTimeWithReleaseTimes :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec totalCompletionTimeWithReleaseTimesDec := by
  have hp : IsPolyTime reduce :=
    (PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
      (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat) poly_instance ([], 0)).comp
      KeyTheorems.PHCollapse.polyEncode
  exact Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨reduce, hp, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimes
