/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorFixedAllocationTotalCompletionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hardness of scheduling on two processors with fixed allocations

The decision problem bounds the sum of completion times. The reduction uses binary
processing times and preserves the decision even on malformed bit strings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFixedAllocationTotalCompletion

open Partition BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

private abbrev Job := ℕ × List ℕ
private abbrev Timed := Job × ℕ
private abbrev Instance := TwoProcessorFixedAllocationTotalCompletionInstance
private abbrev Feasible := TwoProcessorFixedAllocationTotalCompletionFeasible
private def solo (p : ℕ) : Job := (p, [0])

-- The joint job cuts the jobs on processor 0 into two lists. Keep their original
-- order in each list, independently of the order in which a schedule runs them.
private inductive Cut : List ℕ → List ℕ → List ℕ → Prop
  | nil : Cut [] [] []
  | left {l u v} (p : ℕ) : Cut l u v → Cut (p :: l) (p :: u) v
  | right {l u v} (p : ℕ) : Cut l u v → Cut (p :: l) u (p :: v)

-- `work` sums completion times in list order from time zero. Splitting every pair
-- between the two lists makes their combined work `ideal`: the two members of
-- each pair have the same rank on their respective sides, whichever one comes first.
private def work : List ℕ → ℕ
  | [] => 0
  | p :: l => p * (l.length + 1) + work l

private def pairs (r d : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: l => d :: (d + 2 * a) :: pairs r (d + r) l

private def half (r d : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => d + a + half r (d + r) l

private def ideal (r d : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => (2 * d + 2 * a) * (l.length + 1) + ideal r (d + r) l

private def gap (xs : List ℕ) := 2 * xs.sum + 1
private def scale (xs : List ℕ) := (xs.length + 2) * half (gap xs) 0 xs + 1
private def base (xs : List ℕ) := (xs.length + 2) * scale xs
private def price (xs : List ℕ) := (xs.length + 1) * scale xs

private def charge (n b q w : ℕ) := w + (n + 2) * (b + q) + 2 * b

private def layout (ps : List ℕ) (b q h : ℕ) : List Job :=
  (q, [0, 1]) :: (b, [1]) :: solo h :: ps.map solo

-- A job of length b on processor 1 can run in parallel with a prefix of the pairs.
-- The joint job lasts q. The last job on processor 0 is longer than the budget for
-- all the other jobs, so its start time charges for the entire suffix too.
private def build (xs : List ℕ) : Instance :=
  let r := gap xs
  let d := base xs
  let b := half r d xs
  let q := price xs
  let c := charge xs.length b q (ideal r d xs)
  (layout (pairs r d xs) b q (c + 1), c + (c + 1))

private theorem Cut.stats {l u v : List ℕ} (h : Cut l u v) :
    u.length + v.length = l.length ∧ u.sum + v.sum = l.sum ∧ u.Sublist l ∧ v.Sublist l := by
  induction h with
  | nil => exact ⟨rfl, rfl, .slnil, .slnil⟩
  | left p _ ih =>
    refine ⟨?_, ?_, ih.2.2.1.cons_cons p, ih.2.2.2.cons p⟩ <;>
      simp only [List.length_cons, List.sum_cons] <;> omega
  | right p _ ih =>
    refine ⟨?_, ?_, ih.2.2.1.cons p, ih.2.2.2.cons_cons p⟩ <;>
      simp only [List.length_cons, List.sum_cons] <;> omega

private theorem pairs_stats (r d : ℕ) (xs : List ℕ) :
    (pairs r d xs).length = 2 * xs.length ∧ (pairs r d xs).sum = 2 * half r d xs ∧
      ∀ p ∈ pairs r d xs, d ≤ p := by
  induction xs generalizing d with
  | nil => simp [pairs, half]
  | cons a xs ih =>
    obtain ⟨hl, hs, hm⟩ := ih (d + r)
    simp only [pairs, half, List.length_cons, List.sum_cons, List.forall_mem_cons]
    exact ⟨by omega, by omega, le_rfl, by omega, fun p hp => by have := hm p hp; omega⟩

private theorem ordered {xs : List ℕ} {r : ℕ} (hr : 2 * xs.sum ≤ r) (d : ℕ) :
    (pairs r d xs).Pairwise (· ≤ ·) := by
  induction xs generalizing d with
  | nil => exact .nil
  | cons a xs ih =>
    rw [List.sum_cons] at hr
    have hm := (pairs_stats r (d + r) xs).2.2
    simp only [pairs, List.pairwise_cons, List.forall_mem_cons]
    exact ⟨⟨by omega, fun p hp => by have := hm p hp; omega⟩,
      fun p hp => by have := hm p hp; omega, ih (by omega) _⟩

private theorem half_add (r d e : ℕ) (xs : List ℕ) :
    half r (d + e) xs = half r d xs + xs.length * e := by
  induction xs generalizing d with
  | nil => simp [half]
  | cons a xs ih =>
    rw [half, half, show d + e + r = d + r + e by omega, ih, List.length_cons]
    ring

private theorem build_valid (xs : List ℕ) (h : xs ≠ []) : WellFormed (build xs) := by
  have hd : 0 < base xs := by unfold base scale; exact Nat.mul_pos (by omega) (by omega)
  have hq : 0 < price xs := by unfold price scale; exact Nat.mul_pos (by omega) (by omega)
  have hb : 0 < half (gap xs) (base xs) xs := by
    cases xs with
    | nil => contradiction
    | cons a xs => rw [half]; omega
  simp only [WellFormed, build, layout, List.forall_mem_cons, List.forall_mem_map]
  have hm (p) (hp : p ∈ pairs (gap xs) (base xs) xs) :=
    hd.trans_le ((pairs_stats _ _ _).2.2 p hp)
  simpa [solo, hq, hb] using hm

private def endAt (j : Timed) := j.2 + j.1.1
private def total (js : List Timed) := (js.map endAt).sum
private def apart (i j : Timed) := endAt i ≤ j.2 ∨ endAt j ≤ i.2
private def compatible (i j : Timed) := (∃ k ∈ i.1.2, k ∈ j.1.2) → apart i j

private theorem timestamps (js : List Job) (ts : List Timed) (h : ts.map Prod.fst = js) :
    ∃ f : Fin js.length → ℕ, ts = List.ofFn fun i => (js.get i, f i) := by
  induction js generalizing ts with
  | nil => exact ⟨Fin.elim0, by simpa using h⟩
  | cons j js ih =>
    obtain ⟨⟨x, s⟩, l, rfl, rfl, he⟩ := List.map_eq_cons_iff.mp h
    obtain ⟨f, rfl⟩ := ih _ he
    refine ⟨Fin.cons s f, ?_⟩
    rw [List.ofFn_succ]
    simp

private theorem feasible_iff (js : List Job) (K : ℕ) :
    Feasible (js, K) ↔ ∃ ts : List Timed, ts.map Prod.fst = js ∧
      ts.Pairwise compatible ∧ total ts ≤ K := by
  constructor
  · rintro ⟨s, hs, ht⟩
    refine ⟨List.ofFn fun i => (js.get i, s i), ?_, ?_, ?_⟩
    · rw [List.map_ofFn]; exact List.ofFn_get js
    · rw [List.pairwise_iff_getElem]
      simp only [List.length_ofFn, List.getElem_ofFn]
      exact fun i j hi hj hij => hs ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij.ne (congrArg Fin.val e))
    · rw [total, List.map_ofFn, List.sum_ofFn]; exact ht
  · rintro ⟨ts, he, hp, ht⟩
    obtain ⟨s, rfl⟩ := timestamps js ts he
    rw [total, List.map_ofFn, List.sum_ofFn] at ht
    rw [List.pairwise_iff_getElem] at hp
    simp only [List.length_ofFn, List.getElem_ofFn] at hp
    refine ⟨s, ?_, ht⟩
    intro i j hij hm
    rcases lt_or_gt_of_ne hij with h | h
    · exact hp i j i.isLt j.isLt h hm
    · obtain ⟨k, hi, hj⟩ := hm
      exact (hp j i j.isLt i.isLt h ⟨k, hj, hi⟩).symm

-- Put each list in its own interval, without changing the order of the input records.
private theorem Cut.place {ps u v : List ℕ} (hc : Cut ps u v) (x y : ℕ) (hxy : x + u.sum ≤ y) :
    ∃ js : List Timed, js.map Prod.fst = ps.map solo ∧ js.Pairwise apart ∧
      (∀ j ∈ js, (x ≤ j.2 ∧ endAt j ≤ x + u.sum) ∨ (y ≤ j.2 ∧ endAt j ≤ y + v.sum)) ∧
      total js = work u + u.length * x + (work v + v.length * y) := by
  induction hc generalizing x y with
  | nil => exact ⟨[], rfl, .nil, by simp, by simp [total, work]⟩
  | @left ps u v p hc ih =>
    rw [List.sum_cons, ← Nat.add_assoc] at hxy
    obtain ⟨js, he, hp, hm, ht⟩ := ih (x + p) y hxy
    refine ⟨(solo p, x) :: js, by simp [he], List.pairwise_cons.mpr ⟨?_, hp⟩, ?_, ?_⟩
    · intro j hj
      exact Or.inl (show x + p ≤ j.2 by have := hm j hj; omega)
    · simp only [List.forall_mem_cons, List.sum_cons]
      exact ⟨Or.inl ⟨le_rfl, show x + p ≤ _ by omega⟩, fun j hj => by have := hm j hj; omega⟩
    · change x + p + total js = _
      rw [ht, work, List.length_cons]; ring
  | @right ps u v p hc ih =>
    obtain ⟨js, he, hp, hm, ht⟩ := ih x (y + p) (by omega)
    refine ⟨(solo p, y) :: js, by simp [he], List.pairwise_cons.mpr ⟨?_, hp⟩, ?_, ?_⟩
    · intro j hj
      change y + p ≤ j.2 ∨ endAt j ≤ y
      have := hm j hj
      omega
    · simp only [List.forall_mem_cons, List.sum_cons]
      exact ⟨Or.inr ⟨le_rfl, show y + p ≤ _ by omega⟩, fun j hj => by have := hm j hj; omega⟩
    · change y + p + total js = _
      rw [ht, work, List.length_cons]; ring

private theorem solo_mem {js : List Timed} {ps : List ℕ} (he : js.map Prod.fst = ps.map solo)
    (j : Timed) (hj : j ∈ js) : j.1.2 = [0] := by
  have hj' := List.mem_map_of_mem (f := Prod.fst) hj
  rw [he] at hj'
  obtain ⟨p, _, eq⟩ := List.mem_map.mp hj'
  rw [← eq]; rfl

private theorem layout_of_cut {ps u v : List ℕ} (hc : Cut ps u v) (b q h : ℕ)
    (hu : u.sum = b) (hv : v.sum = b) :
    Feasible (layout ps b q h, charge v.length b q (work u + work v) + h) := by
  obtain ⟨js, he, hp, hm, ht⟩ := hc.place 0 (b + q) (by omega)
  rw [feasible_iff]
  refine ⟨((q, [0, 1]), b) :: ((b, [1]), 0) :: (solo h, b + q + b) :: js,
    by simp [layout, he], ?_, ?_⟩
  · simp only [List.pairwise_cons, List.forall_mem_cons]
    refine ⟨⟨fun _ => .inr (by simp [endAt]), fun _ => .inl (by simp [endAt]), ?_⟩,
      ⟨?_, ?_⟩, ?_, hp.imp (S := compatible) (fun h _ => h)⟩
    · intro j hj _
      change b + q ≤ j.2 ∨ endAt j ≤ b
      have := hm j hj
      omega
    · simp [compatible, solo]
    · intro j hj
      simp [compatible, solo_mem he j hj]
    · intro j hj _
      exact .inr (show endAt j ≤ b + q + b by have := hm j hj; omega)
  · change b + q + (0 + b + (b + q + b + h + total js)) ≤ _
    rw [ht, charge]
    exact le_of_eq (by ring)

private theorem realise {xs u v : List ℕ} (hc : Cut (pairs (gap xs) (base xs) xs) u v)
    (hu : u.sum = half (gap xs) (base xs) xs) (hv : v.sum = u.sum)
    (hl : v.length = xs.length) (hw : work u + work v = ideal (gap xs) (base xs) xs) :
    Feasible (build xs) := by
  unfold build
  dsimp only
  rw [← hl, ← hw]
  exact layout_of_cut hc _ _ _ hu (hv.trans hu)

private theorem choose_pairs {ys xs : List ℕ} (h : ys.Sublist xs) (r d : ℕ) :
    ∃ u v, Cut (pairs r d xs) u v ∧ u.sum + xs.sum = half r d xs + ys.sum * 2 ∧
      u.length = xs.length ∧ v.length = xs.length ∧ work u + work v = ideal r d xs := by
  induction h generalizing d with
  | slnil => exact ⟨[], [], .nil, rfl, rfl, rfl, rfl⟩
  | cons a _ ih =>
    obtain ⟨u, v, hc, hs, hu, hv, hw⟩ := ih (d + r)
    refine ⟨d :: u, (d + 2 * a) :: v, .left _ (.right _ hc), ?_, ?_, ?_, ?_⟩ <;>
      simp only [half, List.sum_cons, work, List.length_cons, ideal, hu, hv] <;>
      first | omega | linarith only [hw]
  | cons_cons a _ ih =>
    obtain ⟨u, v, hc, hs, hu, hv, hw⟩ := ih (d + r)
    refine ⟨(d + 2 * a) :: u, d :: v, .right _ (.left _ hc), ?_, ?_, ?_, ?_⟩ <;>
      simp only [half, List.sum_cons, work, List.length_cons, ideal, hu, hv] <;>
      first | omega | linarith only [hw]

private theorem select {ys xs : List ℕ} (h : ys.Sublist xs) (hs : ys.sum * 2 = xs.sum)
    (r d : ℕ) : ∃ u v, Cut (pairs r d xs) u v ∧ u.sum = half r d xs ∧ v.sum = u.sum ∧
      v.length = xs.length ∧ work u + work v = ideal r d xs := by
  obtain ⟨u, v, hc, he, _, hv, hw⟩ := choose_pairs h r d
  have ht := hc.stats.2.1.trans (pairs_stats r d xs).2.1
  exact ⟨u, v, hc, by omega, by omega, hv, hw⟩

private theorem square_error (r a z : ℤ) (ha : 0 ≤ a) (hr : 2 * a ≤ r) :
    0 ≤ r * z ^ 2 + 2 * a * z := by
  rcases le_or_gt 0 z with hz | hz
  · exact add_nonneg (mul_nonneg (by omega) (sq_nonneg _)) (mul_nonneg (by omega) hz)
  · have h := mul_nonneg (show 0 ≤ -z by omega)
      (show 0 ≤ r * (-z) - 2 * a by nlinarith only [ha, hr, show z ≤ -1 by omega])
    linarith only [h]

-- The work penalty for unequal counts is quadratic. On removing the two shortest
-- jobs, the coefficient of the square increases by r, enough to absorb the error
-- from the longer member's rank (`square_error`), even if both went to the same side.
private theorem work_lower {xs u v : List ℕ} {r d : ℕ} (hr : 2 * xs.sum ≤ r)
    (hc : Cut (pairs r d xs) u v) :
    (ideal r d xs : ℤ) + d * ((u.length : ℤ) - xs.length) ^ 2 ≤ (work u : ℤ) + work v := by
  induction xs generalizing u v d with
  | nil => cases hc; simp [work, ideal]
  | cons a xs ih =>
    rw [List.sum_cons] at hr
    have step {s t : List ℕ} (h : Cut (pairs r (d + r) xs) s t) :
        (ideal r (d + r) xs : ℤ) + d * ((s.length : ℤ) - xs.length) ^ 2 -
          2 * a * ((s.length : ℤ) - xs.length) ≤ (work s : ℤ) + work t ∧
        (ideal r (d + r) xs : ℤ) + d * ((s.length : ℤ) - xs.length) ^ 2 -
          2 * a * ((t.length : ℤ) - xs.length) ≤ (work s : ℤ) + work t ∧
        (d : ℤ) * t.length = d * (2 * (xs.length : ℤ) - s.length) := by
      have hi := ih (by omega) h
      rw [Nat.cast_add] at hi
      have ht : (t.length : ℤ) = 2 * (xs.length : ℤ) - s.length := by
        have := h.stats.1.trans (pairs_stats _ _ _).1
        omega
      have he (z : ℤ) := square_error r a z (by omega) (by omega)
      rw [ht]
      exact ⟨by linarith only [hi, he (s.length - (xs.length : ℤ))],
        by linarith only [hi, he ((xs.length : ℤ) - s.length)], rfl⟩
    rw [pairs] at hc
    cases hc <;> rename_i h₁ <;> cases h₁ <;> rename_i h₂ <;>
      obtain ⟨hl, hr', he⟩ := step h₂ <;>
      simp only [work, ideal, List.length_cons, Nat.cast_add, Nat.cast_mul,
        Nat.cast_one, Nat.cast_ofNat] <;> linarith only [hl, hr', he]

-- A short prefix pays for too many delayed tasks. A long prefix delays the barrier itself.
private theorem force_load (n k d q b e l t x s : ℤ) (hn : 0 ≤ n) (hk : 0 ≤ k)
    (hk' : k ≤ 2 * n) (he : 0 ≤ e) (hs : 0 ≤ s) (hl : (n + 2) * e < l)
    (hd : d = (n + 2) * l) (hq : q = (n + 1) * l) (hb : b = e + n * d)
    (hx : k * d ≤ x) (ht : x ≤ t) (hsep : s + b ≤ t ∨ t + q ≤ s)
    (hc : d * (k - n) ^ 2 + (2 * n - k + 2) * (t + q) + b + s ≤
      (n + 2) * (b + q) + x) : x = b ∧ k = n := by
  have hl' : 0 < l := (mul_nonneg (by omega : 0 ≤ n + 2) he).trans_lt hl
  have hd' : 0 < d := hd.symm ▸ mul_pos (by omega : 0 < n + 2) hl'
  have hq' : 0 < q := hq.symm ▸ mul_pos (by omega : 0 < n + 1) hl'
  have hb' : 0 ≤ b := by rw [hb]; exact add_nonneg he (mul_nonneg hn hd'.le)
  have hdq : d - q = l := by linarith only [hd, hq]
  have hsmall : (n + 1) * e < l := by linarith only [hl, he]
  rcases hsep with hsep | hsep
  · have ht' : b ≤ t := by omega
    have ht₁ := mul_le_mul_of_nonneg_left ht' (by omega : 0 ≤ 2 * n - k + 1)
    have hsquare := mul_nonneg hd'.le (sq_nonneg (k - n))
    rcases lt_trichotomy k n with h | h | h
    · have h₁ := mul_pos (sub_pos.mpr h) (add_pos_of_nonneg_of_pos hb' hq')
      linarith only [h₁, hsquare, hc, ht₁, ht, hs]
    · subst k
      exact ⟨by linarith only [hc, ht, ht', hs, mul_le_mul_of_nonneg_left ht' hn], rfl⟩
    · have h₁ := mul_le_mul_of_nonneg_left (hx.trans ht) (by omega : 0 ≤ 2 * n - k + 1)
      have h₂ := mul_le_mul_of_nonneg_right (show 1 ≤ k - n by omega) hl'.le
      rw [← hdq] at h₂
      rw [hb] at hc
      linarith only [h₁, h₂, hc, hsmall, ht, hs, hdq]
  · have h₁ := mul_le_mul_of_nonneg_left (hx.trans ht) (by omega : 0 ≤ 2 * n - k + 2)
    have h₂ := mul_nonneg hk (show 0 ≤ 2 * d - q by omega)
    have h₃ : (n + 1) * q - n * d = l := by rw [hd, hq]; ring
    rw [hb] at hc
    linarith only [h₁, h₂, h₃, hc, hsep, ht, hsmall]

private def dur (j : Timed) := j.1.1

-- Disjoint jobs finishing by t fit inside [lo,t).
private def occupied : List Timed → Finset ℕ
  | [] => ∅
  | j :: js => Finset.Ico j.2 (endAt j) ∪ occupied js

private theorem mem_occupied (x : ℕ) (js : List Timed) :
    x ∈ occupied js ↔ ∃ j ∈ js, j.2 ≤ x ∧ x < endAt j := by
  induction js with
  | nil => simp [occupied]
  | cons j js ih => simp [occupied, ih, Finset.mem_Ico]

private theorem occupied_card {js : List Timed} (hp : js.Pairwise apart) :
    (occupied js).card = (js.map dur).sum := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨ha, hp⟩ := List.pairwise_cons.mp hp
    have hd : Disjoint (Finset.Ico j.2 (endAt j)) (occupied js) := by
      refine Finset.disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨k, hk, h₁, h₂⟩ := (mem_occupied x js).mp hx'
      have := ha k hk
      rw [Finset.mem_Ico] at hx
      unfold apart at this
      omega
    rw [occupied, Finset.card_union_of_disjoint hd, ih hp, Nat.card_Ico]
    simp [dur, endAt]

private theorem fits {js : List Timed} {lo t : ℕ} (hp : js.Pairwise apart) (h : lo ≤ t)
    (hm : ∀ j ∈ js, lo ≤ j.2 ∧ endAt j ≤ t) : lo + (js.map dur).sum ≤ t := by
  have hsub : occupied js ⊆ Finset.Ico lo t := by
    intro x hx
    obtain ⟨j, hj, h₁, h₂⟩ := (mem_occupied x js).mp hx
    exact Finset.mem_Ico.mpr ⟨(hm j hj).1.trans h₁, h₂.trans_le (hm j hj).2⟩
  have hc := Finset.card_le_card hsub
  rw [occupied_card hp, Nat.card_Ico] at hc
  omega

private def before (i j : Timed) := if endAt i ≤ j.2 then dur i else 0
private def prior (js : List Timed) (j : Timed) := (js.map fun i => before i j).sum

private theorem prior_le {js : List Timed} {lo : ℕ} (hp : js.Pairwise apart)
    (hm : ∀ j ∈ js, lo ≤ j.2) (j : Timed) (hj : j ∈ js) : lo + prior js j ≤ j.2 := by
  let f (i : Timed) := decide (endAt i ≤ j.2)
  have he : prior js j = ((js.filter f).map dur).sum := by
    clear hp hm hj
    induction js with
    | nil => rfl
    | cons i js ih =>
      change before i j + prior js j = _
      by_cases h : endAt i ≤ j.2 <;> simp [f, before, h, ih]
  rw [he]
  apply fits (hp.filter f) (hm j hj)
  intro i hi
  obtain ⟨hi, ht⟩ := List.mem_filter.mp hi
  exact ⟨hm i hi, of_decide_eq_true ht⟩

-- Each pair contributes the length of the earlier job to the sum of waiting times.
private theorem work_le_prior {js : List Timed} (hp : js.Pairwise apart)
    (ho : (js.map dur).Pairwise (· ≤ ·)) :
    work (js.map dur) ≤ (js.map fun j => dur j + prior js j).sum := by
  induction js with
  | nil => exact le_rfl
  | cons i js ih =>
    obtain ⟨ha, hp⟩ := List.pairwise_cons.mp hp
    rw [List.map_cons, List.pairwise_cons] at ho
    have hx : dur i * js.length ≤ prior js i + (js.map (before i)).sum := by
      unfold prior
      rw [← List.sum_map_add]
      have h := List.sum_le_sum (l := js) (f := fun _ => dur i)
          (g := fun j => before j i + before i j) (by
        intro j hj
        have hd := ho.1 (dur j) (List.mem_map_of_mem hj)
        have h := ha j hj
        unfold apart at h
        unfold before
        split_ifs <;> omega)
      simpa only [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm] using h
    have he (j : Timed) : dur j + prior (i :: js) j = before i j + (dur j + prior js j) := by
      change dur j + (before i j + prior js j) = _
      omega
    rw [List.map_cons, work, List.length_map, List.map_cons, List.sum_cons,
      List.map_congr_left (fun j _ => he j), List.sum_map_add]
    change _ ≤ dur i + (before i i + prior js i) + _
    rw [Nat.mul_add, Nat.mul_one]
    have := ih hp ho.2
    omega

private theorem work_le {js : List Timed} {lo : ℕ} (hp : js.Pairwise apart)
    (ho : (js.map dur).Pairwise (· ≤ ·)) (hm : ∀ j ∈ js, lo ≤ j.2) :
    work (js.map dur) + (js.map dur).length * lo ≤ total js := by
  refine (Nat.add_le_add_right (work_le_prior hp ho) _).trans ?_
  rw [List.length_map, show js.length * lo = (js.map fun _ => lo).sum by
    rw [List.map_const', List.sum_replicate, smul_eq_mul], ← List.sum_map_add]
  apply List.sum_le_sum
  intro j hj
  have := prior_le hp hm j hj
  unfold dur endAt
  omega

private theorem split_at (js : List Timed) (t q : ℕ)
    (h : ∀ j ∈ js, endAt j ≤ t ∨ t + q ≤ j.2) :
    ∃ u v : List Timed, u.Sublist js ∧ v.Sublist js ∧ Cut (js.map dur) (u.map dur) (v.map dur) ∧
      (∀ j ∈ u, endAt j ≤ t) ∧ (∀ j ∈ v, t + q ≤ j.2) ∧ total u + total v = total js := by
  induction js with
  | nil => exact ⟨[], [], .slnil, .slnil, .nil, by simp, by simp, rfl⟩
  | cons j js ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨u, v, hu, hv, hc, h₁, h₂, he⟩ := ih h.2
    rcases h.1 with hj | hj
    · exact ⟨j :: u, v, hu.cons_cons j, hv.cons j, .left _ hc,
        List.forall_mem_cons.mpr ⟨hj, h₁⟩, h₂, by
          change endAt j + total u + total v = endAt j + total js; omega⟩
    · exact ⟨u, j :: v, hu.cons j, hv.cons_cons j, .right _ hc,
        h₁, List.forall_mem_cons.mpr ⟨hj, h₂⟩, by
          change total u + (endAt j + total v) = endAt j + total js; omega⟩

-- The last job costs more than the entire residual budget, so nothing on its processor
-- can follow it. The two groups of short jobs occupy disjoint windows around the joint job.
private theorem layout_bound {ps : List ℕ} {b q c : ℕ} (ho : ps.Pairwise (· ≤ ·))
    (hf : Feasible (layout ps b q (c + 1), c + (c + 1))) :
    ∃ u v t s, Cut ps u v ∧ u.sum ≤ t ∧ (s + b ≤ t ∨ t + q ≤ s) ∧
      work u + work v + (v.length + 2) * (t + q) + b + s + v.sum ≤ c := by
  obtain ⟨ts, hm₀, hp, ht⟩ := (feasible_iff ..).mp hf
  unfold layout at hm₀
  obtain ⟨⟨a, t⟩, ts, rfl, ha, hm₁⟩ := List.map_eq_cons_iff.mp hm₀
  obtain ⟨⟨a', s⟩, ts, rfl, ha', hm₂⟩ := List.map_eq_cons_iff.mp hm₁
  obtain ⟨⟨a'', z⟩, js, rfl, ha'', hm⟩ := List.map_eq_cons_iff.mp hm₂
  dsimp only at ha ha' ha''
  subst a a' a''
  simp only [List.pairwise_cons, List.forall_mem_cons] at hp
  obtain ⟨⟨h₁, h₂, h₃⟩, _, h₄, hp⟩ := hp
  change t + q + (s + b + (z + (c + 1) + total js)) ≤ c + (c + 1) at ht
  have hsep : s + b ≤ t ∨ t + q ≤ s := (h₁ ⟨1, by simp, by simp⟩).symm
  have hz : t + q ≤ z := by
    have h : t + q ≤ z ∨ z + (c + 1) ≤ t := h₂ ⟨0, by simp, by simp [solo]⟩
    omega
  have h0 (j) (hj : j ∈ js) : 0 ∈ j.1.2 := by simp [solo_mem hm j hj]
  have hlast (j) (hj : j ∈ js) : endAt j ≤ z := by
    have h : z + (c + 1) ≤ j.2 ∨ endAt j ≤ z := h₄ j hj ⟨0, by simp [solo], h0 j hj⟩
    have hh : endAt j ≤ total js := by
      have hs := (List.singleton_sublist.mpr (List.mem_map_of_mem (f := endAt) hj)).sum_le_sum
        (fun _ _ => Nat.zero_le _)
      simpa [total] using hs
    unfold endAt at *
    omega
  have hd : js.map dur = ps := by
    have := congrArg (List.map Prod.fst) hm
    change js.map (fun j => j.1.1) = ps
    simpa [List.map_map, Function.comp_def, solo] using this
  have hz' : js.Pairwise apart := hp.imp_of_mem (S := apart)
    (fun hi hj h => h ⟨0, h0 _ hi, h0 _ hj⟩)
  obtain ⟨u, v, hu, hv, hc, hpre, hpost, he⟩ := split_at js t q
    (fun j hj => (h₃ j hj ⟨0, by simp, h0 j hj⟩).symm)
  rw [hd] at hc
  have hsu := fits (hz'.sublist hu) (Nat.zero_le t) (fun j hj => ⟨Nat.zero_le _, hpre j hj⟩)
  have hsv := fits (hz'.sublist hv) hz (fun j hj => ⟨hpost j hj, hlast j (hv.subset hj)⟩)
  have hwu := work_le (lo := 0) (hz'.sublist hu) (ho.sublist hc.stats.2.2.1)
    (fun _ _ => Nat.zero_le _)
  have hwv := work_le (hz'.sublist hv) (ho.sublist hc.stats.2.2.2) hpost
  refine ⟨u.map dur, v.map dur, t, s, hc, by omega, hsep, ?_⟩
  rw [Nat.add_mul, two_mul]
  omega

private theorem forced {xs : List ℕ} (h : Feasible (build xs)) :
    ∃ u v, Cut (pairs (gap xs) (base xs) xs) u v ∧ u.sum = half (gap xs) (base xs) xs ∧
      u.length = xs.length := by
  let r := gap xs
  let d := base xs
  let b := half r d xs
  let q := price xs
  let w := ideal r d xs
  let n := xs.length
  let e := half r 0 xs
  have hr : 2 * xs.sum ≤ r := Nat.le_succ _
  obtain ⟨u, v, t, s, hc, ht, hs, hcost⟩ := layout_bound (ordered hr d) h
  change work u + work v + (v.length + 2) * (t + q) + b + s + v.sum ≤ charge n b q w at hcost
  have hw := work_lower hr hc
  have hlen : u.length + v.length = 2 * n := hc.stats.1.trans (pairs_stats r d xs).1
  have hsum : u.sum + v.sum = 2 * b := hc.stats.2.1.trans (pairs_stats r d xs).2.1
  have hmin : u.length * d ≤ u.sum := by
    have h' := List.sum_le_sum (l := u) (f := fun _ => d) (g := id)
      (fun p hp => (pairs_stats r d xs).2.2 p (hc.stats.2.2.1.subset hp))
    simpa [List.map_const', List.sum_replicate] using h'
  have hb : b = e + n * d := by simpa [b, e, n] using half_add r 0 d xs
  have hl : (n + 2) * e < scale xs := Nat.lt_succ_self _
  have hd : d = (n + 2) * scale xs := rfl
  have hq : q = (n + 1) * scale xs := rfl
  refine ⟨u, v, hc, ?_⟩
  suffices (u.sum : ℤ) = b ∧ (u.length : ℤ) = n by exact_mod_cast this
  apply force_load n u.length d q b e (scale xs) t u.sum s (by omega) (by omega) (by omega)
    (by omega) (by omega) (by exact_mod_cast hl) (by exact_mod_cast hd) (by exact_mod_cast hq)
    (by exact_mod_cast hb) (by exact_mod_cast hmin) (by exact_mod_cast ht) (by exact_mod_cast hs)
  have hcost' := Int.ofNat_le.mpr hcost
  unfold charge at hcost'
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcost'
  rw [show (v.length : ℤ) = 2 * (n : ℤ) - u.length by omega] at hcost'
  have hsum' : (v.sum : ℤ) + u.sum = 2 * (b : ℤ) := by omega
  change (w : ℤ) + d * ((u.length : ℤ) - n) ^ 2 ≤ _ at hw
  linarith only [hw, hcost', hsum']

private theorem cut_value {xs u v : List ℕ} {r d : ℕ} (h : Cut (pairs r d xs) u v) :
    ∃ ys : List ℕ, ys.Sublist xs ∧ ∃ k : ℕ, u.sum = u.length * d + (ys.sum * 2 + k * r) := by
  induction xs generalizing d u v with
  | nil => cases h; exact ⟨[], .slnil, 0, by simp⟩
  | cons a xs ih =>
    have aux {s t : List ℕ} (hc : Cut (pairs r (d + r) xs) s t) :
        ∃ ys : List ℕ, ys.Sublist xs ∧ ∃ k : ℕ, s.sum = s.length * d + (ys.sum * 2 + k * r) := by
      obtain ⟨ys, hy, k, he⟩ := ih hc
      exact ⟨ys, hy, k + s.length, by rw [he]; ring⟩
    rw [pairs] at h
    cases h <;> rename_i h₁ <;> cases h₁ <;> rename_i h₂ <;>
      obtain ⟨ys, hy, k, he⟩ := aux h₂
    · exact ⟨a :: ys, hy.cons_cons _, k, by simp only [List.sum_cons, List.length_cons, he]; ring⟩
    · exact ⟨ys, hy.cons _, k, by simp only [List.sum_cons, List.length_cons, he]; ring⟩
    · exact ⟨a :: ys, hy.cons_cons _, k, by simp only [List.sum_cons, List.length_cons, he]; ring⟩
    · exact ⟨ys, hy.cons _, k, he⟩

private theorem half_value (xs : List ℕ) (r d : ℕ) :
    ∃ k : ℕ, half r d xs = xs.length * d + (xs.sum + k * r) := by
  induction xs generalizing d with
  | nil => exact ⟨0, by simp [half]⟩
  | cons a xs ih =>
    obtain ⟨k, he⟩ := ih (d + r)
    exact ⟨k + xs.length, by rw [half, he, List.length_cons, List.sum_cons]; ring⟩

private theorem extract {xs u v : List ℕ} (h : Cut (pairs (gap xs) (base xs) xs) u v)
    (hu : u.sum = half (gap xs) (base xs) xs) (hl : u.length = xs.length) :
    PartitionFeasible xs := by
  obtain ⟨ys, hy, k, hk⟩ := cut_value h
  obtain ⟨j, hj⟩ := half_value xs (gap xs) (base xs)
  rw [hl, hu, hj] at hk
  have he := congrArg (· % gap xs) (Nat.add_left_cancel hk)
  have ht := hy.sum_le_sum (fun _ _ => Nat.zero_le _)
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (by unfold gap; omega : xs.sum < gap xs),
    Nat.mod_eq_of_lt (by unfold gap; omega : ys.sum * 2 < gap xs)] at he
  exact ⟨ys, hy, he.symm⟩

private theorem build_correct (xs : List ℕ) : Feasible (build xs) ↔ PartitionFeasible xs := by
  constructor
  · intro hf
    obtain ⟨u, v, hc, hu, hl⟩ := forced hf
    exact extract hc hu hl
  · rintro ⟨ys, hy, hs⟩
    obtain ⟨u, v, hc, hu, hv, hl, hw⟩ := select hy hs (gap xs) (base xs)
    exact realise hc hu hv hl hw

/-! ### Binary encoding of the reduction -/

private theorem sum_space (c : ℕ) (xs : List ℕ) :
    (xs.foldl (· + ·) c).size ≤ c.size + (bitEncode xs).length := by
  induction xs generalizing c with
  | nil => simp [PolyRaw.encode_nil]
  | cons a xs ih =>
    have h₁ : c < 2 ^ (c.size + a.size) :=
      (Nat.lt_size_self c).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have h₂ : a < 2 ^ (c.size + a.size) :=
      (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have h₃ : (c + a).size ≤ c.size + a.size + 1 := by
      rw [Nat.size_le, pow_succ]; omega
    rw [List.foldl_cons, PolyRaw.encode_cons, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode]
    exact (ih (c + a)).trans (by omega)

private theorem poly_sum : PolyRaw (List.sum : List ℕ → ℕ) := by
  have h : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) := PolyRaw.fst.natAdd PolyRaw.snd
  have hf := PolyRaw.foldl h Polynomial.X (fun c xs => by
    rw [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.length_bitEncode]
    exact (sum_space c xs).trans (by omega))
  exact ((PolyRaw.pair (PolyRaw.const 0) PolyRaw.id).comp hf).congr fun _ => List.sum_eq_foldl.symm

private def offset (r d : ℕ) (p : ℕ × ℕ) := d + p.2 * r

private theorem indexed (r d k : ℕ) (xs : List ℕ) :
    let zs := xs.zipIdx k
    pairs r (d + k * r) xs = zs.flatMap (fun p => [offset r d p, offset r d p + 2 * p.1]) ∧
    half r (d + k * r) xs = (zs.map fun p => offset r d p + p.1).sum ∧
    ideal r (d + k * r) xs = (zs.map fun p =>
      (2 * offset r d p + 2 * p.1) * (xs.length + k - p.2)).sum := by
  induction xs generalizing k with
  | nil => simp [pairs, half, ideal]
  | cons a xs ih =>
    obtain ⟨hp, hh, hi⟩ := ih (k + 1)
    simp only [List.zipIdx_cons, List.flatMap_cons, List.cons_append, List.nil_append,
      List.map_cons, List.sum_cons, List.length_cons, pairs, half, ideal,
      show d + k * r + r = d + (k + 1) * r by ring, hp, hh, hi,
      show xs.length + 1 + k = xs.length + (k + 1) by omega,
      show xs.length + (k + 1) - k = xs.length + 1 by omega]
    exact ⟨rfl, rfl, rfl⟩

private abbrev Context := List ℕ × ℕ × ℕ

private theorem poly_offset {d : List ℕ → ℕ} (hd : PolyRaw d) (hr : PolyRaw gap) :
    PolyRaw (fun p : Context => offset (gap p.1) (d p.1) p.2) :=
  (PolyRaw.fst.comp hd).natAdd ((PolyRaw.snd.comp PolyRaw.snd).natMul (PolyRaw.fst.comp hr))

private theorem poly_half {d : List ℕ → ℕ} (hd : PolyRaw d) (hr : PolyRaw gap) :
    PolyRaw (fun xs => half (gap xs) (d xs) xs) := by
  have h := PolyRaw.listMapIdx (f := fun xs p => offset (gap xs) (d xs) p + p.1)
    PolyRaw.id ((poly_offset hd hr).natAdd (PolyRaw.snd.comp PolyRaw.fst))
  refine (h.comp poly_sum).congr fun xs => ?_
  simpa only [Nat.zero_mul, Nat.add_zero] using (indexed (gap xs) (d xs) 0 xs).2.1.symm

private theorem poly_build : PolyRaw build := by
  have hn : PolyRaw (fun xs : List ℕ => xs.length) := PolyRaw.length
  have hr : PolyRaw gap := ((PolyRaw.const 2).natMul poly_sum).natAdd (PolyRaw.const 1)
  have hl : PolyRaw scale := ((hn.natAdd (PolyRaw.const 2)).natMul
    (poly_half (PolyRaw.const 0) hr)).natAdd (PolyRaw.const 1)
  have hd : PolyRaw base := (hn.natAdd (PolyRaw.const 2)).natMul hl
  have hq : PolyRaw price := (hn.natAdd (PolyRaw.const 1)).natMul hl
  have hb := poly_half hd hr
  have ho := poly_offset hd hr
  have ha : PolyRaw (fun p : Context => 2 * p.2.1) :=
    (PolyRaw.const 2).natMul (PolyRaw.snd.comp PolyRaw.fst)
  have hp : PolyRaw (fun xs => pairs (gap xs) (base xs) xs) := by
    have h := PolyRaw.listFlatMapIdx (f := fun xs p =>
      [offset (gap xs) (base xs) p, offset (gap xs) (base xs) p + 2 * p.1])
      PolyRaw.id (ho.cons (ho.natAdd ha).singleton)
    refine h.congr fun xs => ?_
    simpa only [Nat.zero_mul, Nat.add_zero] using (indexed (gap xs) (base xs) 0 xs).1.symm
  have hw : PolyRaw (fun xs => ideal (gap xs) (base xs) xs) := by
    have h := PolyRaw.listMapIdx (f := fun xs p =>
      (2 * offset (gap xs) (base xs) p + 2 * p.1) * (xs.length - p.2))
      PolyRaw.id ((((PolyRaw.const 2).natMul ho).natAdd ha).natMul
        ((PolyRaw.fst.comp hn).natSub (PolyRaw.snd.comp PolyRaw.snd)))
    refine (h.comp poly_sum).congr fun xs => ?_
    simpa only [Nat.zero_mul, Nat.add_zero] using (indexed (gap xs) (base xs) 0 xs).2.2.symm
  have hc := (hw.natAdd ((hn.natAdd (PolyRaw.const 2)).natMul (hb.natAdd hq))).natAdd
    ((PolyRaw.const 2).natMul hb)
  have hh := hc.natAdd (PolyRaw.const 1)
  have hj : PolyRaw (fun xs => (pairs (gap xs) (base xs) xs).map solo) :=
    PolyRaw.listMap (f := fun _ => solo) hp (PolyRaw.snd.pair (PolyRaw.const [0]))
  exact ((hq.pair (PolyRaw.const [0, 1])).cons ((hb.pair (PolyRaw.const [1])).cons
    ((hh.pair (PolyRaw.const [0])).cons hj))).pair (hc.natAdd hh)

private theorem pad (xs : List ℕ) : PartitionFeasible (0 :: xs) ↔ PartitionFeasible xs := by
  constructor
  · rintro ⟨ys, hy, hs⟩
    rcases List.sublist_cons_iff.mp hy with h | ⟨zs, rfl, h⟩
    · exact ⟨ys, h, by simpa using hs⟩
    · exact ⟨zs, h, by simpa using hs⟩
  · rintro ⟨ys, hy, hs⟩
    exact ⟨ys, hy.cons _, by simpa using hs⟩

private theorem reduction : Cslib.Complexity.PolyManyOneRed partitionDec
    twoProcessorFixedAllocationTotalCompletionDec := by
  classical
  let bad : Instance := ([(0, [])], 0)
  have hbad : ¬WellFormed bad := by simp [WellFormed, bad]
  have hp : PolyRaw (fun xs : List ℕ => build (0 :: xs)) :=
    ((PolyRaw.const 0).cons PolyRaw.id).comp poly_build
  have h := PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
    (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat) hp bad
  refine ⟨_, h.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := List ℕ) x with
  | none => simp [partitionDec, twoProcessorFixedAllocationTotalCompletionDec, hx, hbad]
  | some xs =>
    rw [Bool.eq_iff_iff]
    have hv := build_valid (0 :: xs) (by simp)
    simp [partitionDec, twoProcessorFixedAllocationTotalCompletionDec, hx, hv,
      show TwoProcessorFixedAllocationTotalCompletionFeasible (build (0 :: xs)) ↔
        PartitionFeasible xs from (build_correct _).trans (pad xs)]

/-- **SAT reduces to TWO-PROCESSOR MULTIPROCESSOR-TASK SCHEDULING TO MINIMIZE TOTAL COMPLETION
TIME (`P2|fixᵢ|∑Cᵢ`).** The reduction is polynomial-time and preserves the decision on every bit
string.

For the underlying NP-hardness result: Cai, Lee and Li (1998); Hoogeveen, van de Velde and Veltman
(1994), Theorem 3.2 (NP-hardness in the ordinary sense). -/
public theorem satDec_polyManyOneRed_twoProcessorFixedAllocationTotalCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorFixedAllocationTotalCompletionDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (partition_npComplete.2 _ cook_levin_SAT_np_complete.1) reduction

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFixedAllocationTotalCompletion
