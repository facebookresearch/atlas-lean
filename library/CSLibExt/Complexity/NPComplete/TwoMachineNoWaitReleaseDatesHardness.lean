/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineNoWaitReleaseDatesDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Data.List.NodupEquivFin

/-!
# SAT reduces to TWO-MACHINE NO-WAIT FLOW SHOP WITH RELEASE DATES

This module proves `satDec_polyManyOneRed_twoMachineNoWaitReleaseDates`: SAT
(`Cslib.CookLevin.satDec`) has a polynomial-time many-one reduction to TWO-MACHINE NO-WAIT FLOW SHOP
WITH RELEASE DATES (F2|r_j;no-wait|C_max), `twoMachineNoWaitReleaseDatesDec`. The reduction is
derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineNoWaitReleaseDates

open BitstringEncoding ComplexityTheory Finset
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Partition (PartitionFeasible)

/-! ### No-wait schedules by the start times of the jobs -/

-- A schedule with makespan at most `K` of jobs `j` with lengths `a j` and `b j` on the two machines
-- and release dates `r j`: job `j` starts at `s j` and moves to the second machine at `s j + a j`.
private def Fits {ι : Type} (a b r : ι → ℕ) (K : ℕ) : Prop :=
  ∃ s : ι → ℕ, (∀ j, r j ≤ s j ∧ s j + a j + b j ≤ K) ∧
    ∀ j k, j ≠ k → (s j + a j ≤ s k ∨ s k + a k ≤ s j) ∧
      (s j + a j + b j ≤ s k + a k ∨ s k + a k + b k ≤ s j + a j)

private theorem feasible_iff_fits {ι : Type} (l : List ι) (hl : l.Nodup) (hm : ∀ x, x ∈ l)
    (a b r : ι → ℕ) (K : ℕ) :
    TwoMachineNoWaitReleaseDatesFeasible ((2, l.map fun x => [a x, b x], K), l.map r) ↔
      Fits a b r K := by
  classical
  let e : Fin (l.map fun x => [a x, b x]).length ≃ ι :=
    (finCongr (List.length_map _)).trans (hl.getEquivOfForallMemList l hm)
  have hlt (k : Fin (l.map fun x => [a x, b x]).length) : k.1 < l.length := by
    simpa using k.isLt
  have hr (k) : (l.map r).getD k.1 0 = r (e k) := by
    simp [e, List.getD_eq_getElem?_getD, hlt k]
  have h₀ (k) : FlowShopScheduling.len (2, l.map fun x => [a x, b x], K) 0 k = a (e k) := by
    simp [FlowShopScheduling.len, e, List.getD_eq_getElem?_getD, hlt k]
  have h₁ (k) : FlowShopScheduling.len (2, l.map fun x => [a x, b x], K) 1 k = b (e k) := by
    simp [FlowShopScheduling.len, e, List.getD_eq_getElem?_getD, hlt k]
  constructor
  · rintro ⟨σ, hK, hs, hw, hrel⟩
    have hw' (k) : σ 1 k = σ 0 k + a (e k) := by
      rw [← h₀]
      exact hw 0 (by simp) k
    refine ⟨fun x => σ 0 (e.symm x), fun x => ⟨?_, ?_⟩, fun x y hxy => ?_⟩
    · simpa only [hr, e.apply_symm_apply] using hrel 0 rfl (e.symm x)
    · simpa only [h₁, hw', e.apply_symm_apply] using hK 1 (e.symm x)
    · have h := hs 0 _ _ (e.symm.injective.ne hxy)
      have h' := hs 1 _ _ (e.symm.injective.ne hxy)
      simp only [h₀, h₁, hw', e.apply_symm_apply] at h h'
      exact ⟨h, h'⟩
  · rintro ⟨s, hK, hs⟩
    refine ⟨fun p k => if p.1 = 0 then s (e k) else s (e k) + a (e k), ?_, ?_, ?_, ?_⟩
    · refine Fin.forall_fin_two.mpr ⟨fun k => ?_, fun k => ?_⟩
      · rw [h₀]
        exact (Nat.le_add_right _ _).trans (hK (e k)).2
      · rw [h₁]
        exact (hK (e k)).2
    · refine Fin.forall_fin_two.mpr ⟨fun j k hjk => ?_, fun j k hjk => ?_⟩
      · rw [h₀, h₀]
        exact (hs _ _ (e.injective.ne hjk)).1
      · rw [h₁, h₁]
        exact (hs _ _ (e.injective.ne hjk)).2
    · intro p (hp : p.1 + 1 < 2) k
      obtain rfl : p = 0 := Fin.ext (show p.1 = 0 by omega)
      rw [h₀]
      rfl
    · intro p hp k
      rw [hr]
      simpa only [hp, ↓reduceIte] using (hK (e k)).1

/-! ### Jobs with one operation of positive length -/

variable {P : Type}

-- Schedules of jobs `.inl p`, with lengths `α p` and `0`, and jobs `.inr q`, with lengths `0` and
-- `β q` and release date `ρ q`.
private def FitsPair (α β ρ : P → ℕ) (K : ℕ) : Prop :=
  Fits (Sum.elim α fun _ => 0) (Sum.elim (fun _ => 0) β) (Sum.elim (fun _ => 0) ρ) K

-- Pairwise disjoint intervals `[u x, v x)` inside `[lo, hi)` have total length at most `hi - lo`.
-- `FlowShop.capacity` states this for `A : Finset ℕ`.
private theorem sum_sub_le {ι : Type} (A : Finset ι) (u v : ι → ℕ) (lo hi : ℕ)
    (hlo : ∀ x ∈ A, lo ≤ u x) (hhi : ∀ x ∈ A, v x ≤ hi)
    (hs : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → v x ≤ u y ∨ v y ≤ u x) :
    ∑ x ∈ A, (v x - u x) ≤ hi - lo := by
  classical
  have hd : (A : Set ι).PairwiseDisjoint fun x => Ico (u x) (v x) := by
    intro x hx y hy hxy
    refine disjoint_left.mpr fun t ht ht' => ?_
    have := hs x hx y hy hxy
    rw [mem_Ico] at ht ht'
    omega
  have hsub : (A.biUnion fun x => Ico (u x) (v x)) ⊆ Ico lo hi :=
    biUnion_subset.mpr fun x hx => Ico_subset_Ico (hlo x hx) (hhi x hx)
  simpa [card_biUnion hd] using card_le_card hsub

-- No operation of length `0` lies strictly inside another operation. Hence when the jobs `.inl p`
-- and `.inr q` overlap in time, `q` starts and ends no later than `p`, and neither of them overlaps
-- a third job. If no `q` fits beside all the jobs `.inl p`, then every `q` overlaps some `f q`, and
-- the unions of the two intervals are pairwise disjoint.
private theorem FitsPair.exists_matching [Fintype P] {α β ρ : P → ℕ} {K : ℕ}
    (h : FitsPair α β ρ K) (hβ : ∀ q, K < β q + ∑ p, α p) :
    ∃ f : P → P, Function.Injective f ∧ ∀ (A : Finset P) (lo : ℕ), (∀ q ∈ A, lo ≤ ρ q) →
      ∑ q ∈ A, max (β q) (α (f q)) ≤ K - lo := by
  obtain ⟨s, hK, hs⟩ := h
  let I p := s (.inl p)
  let J q := s (.inr q)
  have hI (p) : I p + α p ≤ K := by simpa using (hK (.inl p)).2
  have hJ (q) : ρ q ≤ J q ∧ J q + β q ≤ K := by simpa using hK (.inr q)
  have hII {p p'} (h : p ≠ p') : I p + α p ≤ I p' ∨ I p' + α p' ≤ I p := by
    simpa using (hs (.inl p) (.inl p') (by simpa using h)).1
  have hJJ {q q'} (h : q ≠ q') : J q + β q ≤ J q' ∨ J q' + β q' ≤ J q := by
    simpa using (hs (.inr q) (.inr q') (by simpa using h)).2
  have hIJ (p q) : I p + α p ≤ J q ∨ J q ≤ I p ∧ J q + β q ≤ I p + α p := by
    have h : (I p + α p ≤ J q ∨ J q ≤ I p) ∧ (I p + α p ≤ J q ∨ J q + β q ≤ I p + α p) := by
      simpa using hs (.inl p) (.inr q) (by simp)
    omega
  have cover (q) : ∃ p, J q ≤ I p ∧ I p < J q + β q ∧ J q + β q ≤ I p + α p := by
    by_contra! hc
    have hq (p) : I p + α p ≤ J q ∨ J q + β q ≤ I p := by
      have := hc p
      have := hIJ p q
      omega
    have hp := sum_sub_le (univ : Finset (Option P)) (fun o => o.elim (J q) I)
      (fun o => o.elim (J q + β q) fun p => I p + α p) 0 K (fun _ _ => Nat.zero_le _)
      (by rintro (_ | p) -; exacts [(hJ q).2, hI p]) (by
        rintro (_ | p) - (_ | p') - hne
        exacts [(hne rfl).elim, (hq p').symm, hq p, hII (by simpa using hne)])
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Nat.add_sub_cancel_left,
      Nat.sub_zero] at hp
    exact (hβ q).not_ge hp
  choose f h₁ h₂ h₃ using cover
  refine ⟨f, fun q q' hq => ?_, fun A lo hlo => ?_⟩
  · by_contra hne
    have := h₁ q
    have := h₂ q
    have := h₁ q'
    have := h₂ q'
    have := hJJ hne
    rw [hq] at *
    omega
  · refine (sum_le_sum fun q _ => ?_).trans (sum_sub_le A J (fun q => I (f q) + α (f q)) lo K
      (fun q hq => (hlo q hq).trans (hJ q).1) (fun q _ => hI _) fun q _ q' _ hne => ?_)
    · have := h₁ q
      have := h₃ q
      omega
    · have := hJJ hne
      have := hIJ (f q) q'
      have := hIJ (f q') q
      have := h₂ q
      have := h₂ q'
      omega

-- Conversely, let the intervals `[u q, v q)` be pairwise disjoint. Each of them can hold the job
-- `.inr q` at its start and, if `f p = q`, the job `.inl p` at its end.
private theorem fitsPair_of_intervals {α β ρ : P → ℕ} {K : ℕ} {f : P → P}
    (hf : Function.Injective f) (u v : P → ℕ) (hα : ∀ p, u (f p) + α p ≤ v (f p))
    (hβ : ∀ q, u q + β q ≤ v q) (hρ : ∀ q, ρ q ≤ u q) (hK : ∀ q, v q ≤ K)
    (hs : ∀ q q', q ≠ q' → v q ≤ u q' ∨ v q' ≤ u q) : FitsPair α β ρ K := by
  classical
  have mixed (p q) : v (f p) - α p + α p ≤ u q ∨ u q ≤ v (f p) - α p ∧
      u q + β q ≤ v (f p) - α p + α p := by
    have := hα p
    have := hβ q
    by_cases h : f p = q
    · subst h
      omega
    · have := hs _ _ h
      omega
  refine ⟨Sum.elim (fun p => v (f p) - α p) u, ?_, ?_⟩
  · rintro (p | q)
    · have := hα p
      have := hK (f p)
      simp only [Sum.elim_inl]
      omega
    · have := hβ q
      have := hK q
      have := hρ q
      simp only [Sum.elim_inr]
      omega
  · rintro (p | q) (p' | q') hne
    · have := hα p
      have := hα p'
      have := hs _ _ (hf.ne fun h => hne (congrArg _ h) : f p ≠ f p')
      simp only [Sum.elim_inl]
      omega
    · have := mixed p q'
      simp only [Sum.elim_inl, Sum.elim_inr]
      omega
    · have := mixed p' q
      simp only [Sum.elim_inl, Sum.elim_inr]
      omega
    · have := hβ q
      have := hβ q'
      have := hs q q' fun h => hne (congrArg _ h)
      simp only [Sum.elim_inr]
      omega

/-! ### The jobs of a list of weights -/

-- The common part of the lengths of the four jobs of the weight at position `i`, for weights of
-- total `S`. The rest of a length is at most `4 S`, so the lengths of a job determine `i`.
private def base (S i : ℕ) : ℕ := (i + 1) * (5 * S + 1)

private theorem base_add_le {S i j : ℕ} (h : i < j) : base S i + (5 * S + 1) ≤ base S j := by
  have := Nat.mul_le_mul_right (5 * S + 1) (show i + 1 + 1 ≤ j + 1 by omega)
  rwa [Nat.succ_mul] at this

variable {n : ℕ} (w : Fin n → ℕ)

-- The lengths of the first-machine jobs `.inl (i, b)`.
private def firstLen (p : Fin n × Bool) : ℕ := base (∑ i, w i) p.1 + if p.2 then 4 * w p.1 else 0

-- The lengths of the second-machine jobs `.inr (i, b)`.
private def secondLen (q : Fin n × Bool) : ℕ := base (∑ i, w i) q.1 + if q.2 then 2 * w q.1 else 0

private def cut : ℕ := (∑ i : Fin n, base (∑ i, w i) i) + 2 * ∑ i, w i

-- The release dates of the second-machine jobs `.inr (i, b)`.
private def release (q : Fin n × Bool) : ℕ := if q.2 then cut w else 0

private def bound : ℕ := 2 * (∑ i : Fin n, base (∑ i, w i) i) + 5 * ∑ i, w i

/-! ### Recovering a partition from a schedule -/

private theorem add_sum_le {ι : Type} [Fintype ι] {u v m : ι → ℕ} (hu : ∀ x, u x ≤ m x)
    (hv : ∀ x, v x ≤ m x) (x : ι) : u x + ∑ y, v y ≤ v x + ∑ y, m y := by
  classical
  rw [← add_sum_erase _ v (mem_univ x), ← add_sum_erase _ m (mem_univ x)]
  have := hu x
  have := sum_le_sum (s := univ.erase x) fun y _ => hv y
  omega

private theorem split_of_fits (h : FitsPair (firstLen w) (secondLen w) (release w) (bound w)) :
    ∃ A : Finset (Fin n), (∑ i ∈ A, w i) * 2 = ∑ i, w i := by
  have hw (i : Fin n) : w i ≤ ∑ i, w i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hfst : ∑ p, firstLen w p = 2 * (∑ i : Fin n, base (∑ i, w i) i) + 4 * ∑ i, w i := by
    simp only [firstLen, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
      sum_add_distrib, ← mul_sum, sum_const_zero]
    omega
  have hsnd : ∑ q, secondLen w q = 2 * (∑ i : Fin n, base (∑ i, w i) i) + 2 * ∑ i, w i := by
    simp only [secondLen, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
      sum_add_distrib, ← mul_sum, sum_const_zero]
    omega
  obtain ⟨f, hinj, pack⟩ := h.exists_matching fun q => by
    have : 5 * ∑ i, w i + 1 ≤ secondLen w q :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_right _ _)
    rw [hfst, bound]
    omega
  have hf : ∑ q, firstLen w (f q) = ∑ p, firstLen w p :=
    (Finite.injective_iff_bijective.mp hinj).sum_comp (firstLen w)
  have total := pack univ 0 fun _ _ => Nat.zero_le _
  simp only [Nat.sub_zero, bound] at total
  -- Matched jobs have almost equal lengths, so they belong to the same weight.
  have same (q) : (f q).1 = q.1 := by
    have e₁ := add_sum_le (fun q => le_max_left (secondLen w q) (firstLen w (f q)))
      (fun q => le_max_right (secondLen w q) (firstLen w (f q))) q
    have e₂ := add_sum_le (fun q => le_max_right (secondLen w q) (firstLen w (f q)))
      (fun q => le_max_left (secondLen w q) (firstLen w (f q))) q
    have a₁ : base (∑ i, w i) (f q).1 ≤ firstLen w (f q) := Nat.le_add_right _ _
    have a₂ : firstLen w (f q) ≤ base (∑ i, w i) (f q).1 + 4 * ∑ i, w i := by
      have := hw (f q).1
      unfold firstLen
      split <;> omega
    have b₁ : base (∑ i, w i) q.1 ≤ secondLen w q := Nat.le_add_right _ _
    have b₂ : secondLen w q ≤ base (∑ i, w i) q.1 + 2 * ∑ i, w i := by
      have := hw q.1
      unfold secondLen
      split <;> omega
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    all_goals
      have := base_add_le (S := ∑ i, w i) hlt
      omega
  have two (i : Fin n) : f (i, false) = (i, false) ∧ f (i, true) = (i, true) ∨
      f (i, false) = (i, true) ∧ f (i, true) = (i, false) := by
    have hne : f (i, false) ≠ f (i, true) := fun h => by simpa using hinj h
    have g₁ := same (i, false)
    have g₂ := same (i, true)
    generalize f (i, false) = x, f (i, true) = y at *
    obtain ⟨j, b⟩ := x
    obtain ⟨j', b'⟩ := y
    obtain rfl : j = i := g₁
    obtain rfl : j' = j := g₂
    cases b <;> cases b'
    exacts [(hne rfl).elim, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, (hne rfl).elim]
  -- The weights whose longer first-machine job is matched with the job released at time `0`.
  let A := univ.filter fun i => f (i, true) = (i, false)
  have hA : ∑ i, (if f (i, true) = (i, false) then 2 * w i else 0) = 2 * ∑ i ∈ A, w i := by
    rw [mul_sum, sum_filter]
  refine ⟨A, ?_⟩
  have h₁ : ∑ q, max (secondLen w q) (firstLen w (f q)) =
      2 * (∑ i : Fin n, base (∑ i, w i) i) + 4 * (∑ i, w i) + 2 * ∑ i ∈ A, w i := by
    rw [Fintype.sum_prod_type, ← hA, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    rcases two i with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h', firstLen, secondLen] <;> omega
  have late := pack (univ ×ˢ {true}) (cut w) fun q hq => by
    simp only [mem_product, mem_univ, mem_singleton, true_and] at hq
    simp [release, hq]
  have h₂ : ∑ q ∈ univ ×ˢ {true}, max (secondLen w q) (firstLen w (f q)) + 2 * ∑ i ∈ A, w i =
      (∑ i : Fin n, base (∑ i, w i) i) + 4 * ∑ i, w i := by
    rw [sum_product, ← hA, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_singleton]
    rcases two i with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h, firstLen, secondLen]
    omega
  simp only [bound, cut] at late
  omega

/-! ### Scheduling the two halves of a partition -/

private theorem fits_of_split (A : Finset (Fin n)) (hA : (∑ i ∈ A, w i) * 2 = ∑ i, w i) :
    FitsPair (firstLen w) (secondLen w) (release w) (bound w) := by
  -- The interval of `(i, b)` holds the job `.inr (i, b)` and the job `.inl (i, !b)` when `i ∈ A`,
  -- and the jobs `.inr (i, b)` and `.inl (i, b)` otherwise.
  let size (q : Fin n × Bool) : ℕ := base (∑ i, w i) q.1 +
    if q.1 ∈ A then (if q.2 then 2 * w q.1 else 4 * w q.1) else if q.2 then 4 * w q.1 else 0
  let start (q : Fin n × Bool) : ℕ := release w q + ∑ k ∈ Iio q.1, size (k, q.2)
  have hsum : ∑ i, (if i ∈ A then w i else 0) = ∑ i ∈ A, w i := by simp
  have h₀ : ∑ i, size (i, false) = cut w := by
    have : ∑ i, size (i, false) =
        ∑ i : Fin n, base (∑ i, w i) i + 4 * ∑ i, (if i ∈ A then w i else 0) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ A <;> simp [size, hi]
    rw [this, hsum, cut]
    omega
  have h₁ : cut w + ∑ i, size (i, true) = bound w := by
    have : ∑ i, size (i, true) + 2 * ∑ i, (if i ∈ A then w i else 0) =
        ∑ i : Fin n, base (∑ i, w i) i + 4 * ∑ i, w i := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ A <;> simp [size, hi]
      omega
    rw [hsum] at this
    simp only [cut, bound]
    omega
  have hsub (i : Fin n) (b : Bool) (B : Finset (Fin n)) (hB : Iic i ⊆ B) :
      ∑ k ∈ Iio i, size (k, b) + size (i, b) ≤ ∑ k ∈ B, size (k, b) := by
    rw [sum_Iio_add_eq_sum_Iic (f := fun k => size (k, b))]
    exact sum_le_sum_of_subset hB
  have early (i) : start (i, false) + size (i, false) ≤ cut w := by
    have := hsub i false univ (subset_univ _)
    simp only [start, release, Bool.false_eq_true, ↓reduceIte]
    omega
  have late (i) : cut w ≤ start (i, true) ∧ start (i, true) + size (i, true) ≤ bound w := by
    have := hsub i true univ (subset_univ _)
    simp only [start, release, ↓reduceIte]
    omega
  have order {i j : Fin n} (b : Bool) (hij : i < j) :
      start (i, b) + size (i, b) ≤ start (j, b) := by
    have := hsub i b (Iio j) fun k hk => mem_Iio.mpr ((mem_Iic.mp hk).trans_lt hij)
    simp only [start, release]
    omega
  refine fitsPair_of_intervals (f := fun p => (p.1, if p.1 ∈ A then !p.2 else p.2)) ?_ start
    (fun q => start q + size q) (fun p => Nat.add_le_add_left ?_ _)
    (fun q => Nat.add_le_add_left ?_ _) (fun q => Nat.le_add_right _ _) ?_ ?_
  · rintro ⟨i, b⟩ ⟨j, c⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    by_cases hi : i ∈ A <;> simp_all
  · obtain ⟨i, b⟩ := p
    by_cases hi : i ∈ A <;> cases b <;> simp [firstLen, size, hi]
  · simp only [secondLen, size]
    split_ifs <;> omega
  · rintro ⟨i, _ | _⟩
    · have := early i
      omega
    · exact (late i).2
  · rintro ⟨i, b⟩ ⟨j, c⟩ h
    by_cases hbc : b = c
    · subst hbc
      have hij : i ≠ j := fun h' => h (by rw [h'])
      exact (lt_or_gt_of_ne hij).imp (order b) (order b)
    · cases b <;> cases c
      exacts [(hbc rfl).elim, .inl ((early i).trans (late j).1),
        .inr ((early j).trans (late i).1), (hbc rfl).elim]

/-! ### The instance of a list of weights -/

private def baseSum (xs : List ℕ) : ℕ := (xs.zipIdx.map fun p => base xs.sum p.2).sum

private def shop (xs : List ℕ) : TwoMachineNoWaitReleaseDatesInstance :=
  ((2, xs.zipIdx.flatMap fun p => [[base xs.sum p.2, 0], [base xs.sum p.2 + 4 * p.1, 0],
    [0, base xs.sum p.2], [0, base xs.sum p.2 + 2 * p.1]], 2 * baseSum xs + 5 * xs.sum),
    xs.zipIdx.flatMap fun _ => [0, 0, 0, baseSum xs + 2 * xs.sum])

private def jobs (n : ℕ) : List (Fin n × Bool ⊕ Fin n × Bool) :=
  (List.finRange n).flatMap fun i =>
    [.inl (i, false), .inl (i, true), .inr (i, false), .inr (i, true)]

private theorem shop_eq (xs : List ℕ) :
    shop xs = ((2, (jobs xs.length).map fun x => [Sum.elim (firstLen xs.get) (fun _ => 0) x,
      Sum.elim (fun _ => 0) (secondLen xs.get) x], bound xs.get),
      (jobs xs.length).map (Sum.elim (fun _ => 0) (release xs.get))) := by
  have hz : xs.zipIdx = (List.finRange xs.length).map fun i => (xs.get i, i.1) := by
    apply List.ext_getElem <;> simp
  have hS : xs.sum = ∑ i, xs.get i := (Fin.sum_univ_getElem xs).symm
  have hB : ((List.finRange xs.length).map fun i => base (∑ i, xs.get i) i.1).sum =
      ∑ i : Fin xs.length, base (∑ i, xs.get i) i := (Fin.sum_univ_def _).symm
  simp only [shop, baseSum, hz, List.map_map, Function.comp_def, hB, List.flatMap_map, jobs,
    List.map_flatMap, List.map_cons, List.map_nil, Sum.elim_inl, Sum.elim_inr, firstLen, secondLen,
    cut, bound, release, hS, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem shop_correct (xs : List ℕ) :
    (WellFormed (shop xs) ∧ TwoMachineNoWaitReleaseDatesFeasible (shop xs)) ↔
      PartitionFeasible xs := by
  have hw : WellFormed (shop xs) := by
    rw [shop_eq]
    refine ⟨rfl, fun job hj => ?_, by simp⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hj
    rfl
  have hd : (jobs xs.length).Nodup := by
    rw [jobs, List.nodup_flatMap]
    refine ⟨fun i _ => by simp, (List.nodup_finRange _).imp fun h => ?_⟩
    simpa [Function.onFun] using h.symm
  have hm (x) : x ∈ jobs xs.length := by
    rcases x with ⟨i, _ | _⟩ | ⟨i, _ | _⟩ <;> simp [jobs]
  have hS : xs.sum = ∑ i, xs.get i := (Fin.sum_univ_getElem xs).symm
  have sub (z : ℕ) := List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange xs.length)
    xs.get z
  simp only [← List.ofFn_eq_map, List.ofFn_get, List.mem_finRange, implies_true, true_and] at sub
  rw [and_iff_right hw, shop_eq, feasible_iff_fits _ hd hm]
  constructor
  · intro h
    obtain ⟨A, hA⟩ := split_of_fits xs.get h
    obtain ⟨ys, hy, he⟩ := (sub _).mpr ⟨A, rfl⟩
    exact ⟨ys, hy, by rw [he, hA, hS]⟩
  · rintro ⟨ys, hy, he⟩
    obtain ⟨A, hA⟩ := (sub ys.sum).mp ⟨ys, hy, rfl⟩
    exact fits_of_split xs.get A (by rw [hA, he, hS])

/-! ### The instance is computed in polynomial time -/

private theorem polyShop : PolyRaw shop := by
  -- The PARTITION-to-SUBSET-SUM map writes the sum of the list in its first frame.
  have hS : PolyRaw fun xs : List ℕ => xs.sum :=
    ⟨fun x => FrameLoop.firstFrame (Partition.reduceToSubsetSum x),
      Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp FrameLoop.polyFirstFrame,
      fun xs => by simp [Partition.reduceToSubsetSum, Karp.encodeSS]⟩
  -- Functions of a list, one of its entries and the position of that entry.
  have hS' : PolyRaw fun q : List ℕ × (ℕ × ℕ) => q.1.sum := .comp .fst hS
  have hx : PolyRaw fun q : List ℕ × (ℕ × ℕ) => q.2.1 := .comp .snd .fst
  have hi : PolyRaw fun q : List ℕ × (ℕ × ℕ) => q.2.2 := .comp .snd .snd
  have h0 : PolyRaw fun _ : List ℕ × (ℕ × ℕ) => 0 := .const 0
  have hb : PolyRaw fun q : List ℕ × (ℕ × ℕ) => base q.1.sum q.2.2 :=
    .natMul (.comp hi .succ) (.comp (.natMul (.const 5) hS') .succ)
  have hl : PolyRaw fun xs : List ℕ => xs.zipIdx.map fun p => base xs.sum p.2 :=
    .listMapIdx .id hb
  have hB : PolyRaw baseSum := (hl.comp hS :)
  exact .pair (.pair (.const 2) (.pair
    (.listFlatMapIdx .id (.cons (.cons hb (.singleton h0))
      (.cons (.cons (.natAdd hb (.natMul (.const 4) hx)) (.singleton h0))
        (.cons (.cons h0 (.singleton hb))
          (.singleton (.cons h0 (.singleton (.natAdd hb (.natMul (.const 2) hx)))))))))
    (.natAdd (.natMul (.const 2) hB) (.natMul (.const 5) hS))))
    (.listFlatMapIdx .id (.cons h0 (.cons h0 (.cons h0
      (.singleton (.natAdd (.comp .fst hB) (.natMul (.const 2) hS')))))))

/-! ### The reduction -/

-- Bit strings that do not decode to a list of weights go to an instance with no machine.
private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := List ℕ) x).elim ((0, [], 0), []) shop)

private theorem polyReduce : IsPolyTime reduce :=
  (PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
    (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat) polyShop _).comp
    KeyTheorems.PHCollapse.polyEncode

private theorem reduce_correct (x : List Bool) :
    Partition.partitionDec x = twoMachineNoWaitReleaseDatesDec (reduce x) := by
  classical
  simp only [reduce, twoMachineNoWaitReleaseDatesDec, bitDecode_bitEncode, Partition.partitionDec]
  cases bitDecode (α := List ℕ) x with
  | none => simp [WellFormed]
  | some xs => exact decide_eq_decide.mpr (shop_correct xs).symm

/-- **SAT reduces to TWO-MACHINE NO-WAIT FLOW SHOP WITH RELEASE DATES (F2|r_j;no-wait|C_max).**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Röck (1984). -/
public theorem satDec_polyManyOneRed_twoMachineNoWaitReleaseDates :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoMachineNoWaitReleaseDatesDec :=
  (Partition.partition_npComplete.2 _ SatVerifier.Machine.satDec_mem_NP).trans
    ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TwoMachineNoWaitReleaseDates
