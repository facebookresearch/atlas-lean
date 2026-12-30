/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChainsSerialBatchingCompletionTimeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsDefs
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ClampedUnary
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to serial batching with chains and total completion time

This module proves `satDec_polyManyOneRed_chainsSerialBatchingCompletionTime`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsSerialBatchingCompletionTime

open Finset

/-! ### Ranks of batches -/

section Rank

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The rank of the batch of `j`: the number of used batch indices up to `β j`. -/
def rank (β : α → ℕ) (j : α) : ℕ :=
  ((univ.image β).filter fun b => b ≤ β j).card

omit [DecidableEq α] in
theorem rank_le_iff (β : α → ℕ) (i j : α) : rank β i ≤ rank β j ↔ β i ≤ β j := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hss : ((univ.image β).filter fun b => b ≤ β j) ⊂
        ((univ.image β).filter fun b => b ≤ β i) := by
      refine ⟨fun b hb => ?_, fun hsub => ?_⟩
      · obtain ⟨hm, hb⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨hm, hb.trans hlt.le⟩
      · have : β i ∈ (univ.image β).filter fun b => b ≤ β j :=
          hsub (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), le_rfl⟩)
        exact absurd (mem_filter.mp this).2 (not_le.mpr hlt)
    exact absurd (card_lt_card hss) (not_lt.mpr h)
  · intro h
    exact card_le_card fun b hb => by
      obtain ⟨hm, hb⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨hm, hb.trans h⟩

omit [DecidableEq α] in
theorem one_le_rank (β : α → ℕ) (j : α) : 1 ≤ rank β j :=
  card_pos.mpr ⟨β j, mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), le_rfl⟩⟩

end Rank

/-! ### The quadratic lower bound on rank profiles -/

section Profile

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The lower bound `∑ⱼ (s rⱼ + #{i | rᵢ ≤ rⱼ})` of the total completion time. -/
def bound (s : ℕ) (r : α → ℕ) : ℕ :=
  ∑ j, (s * r j + (univ.filter fun i => r i ≤ r j).card)

/-- The target profile: `T k = s (m + 1 - k)` for `1 ≤ k ≤ m`, and `0` otherwise. -/
def target (s m k : ℕ) : ℕ := if 1 ≤ k ∧ k ≤ m then s * (m + 1 - k) else 0

/-- The value of the bound on the target profile. -/
def targetBound (s m : ℕ) : ℕ :=
  ∑ k ∈ range (m + 1), target s m k * (s * k + ∑ k' ∈ range (k + 1), target s m k')

omit [Fintype α] [DecidableEq α] in
private theorem two_mul_tri (f : ℕ → ℕ) (B : ℕ) :
    2 * ∑ k ∈ range B, f k * ∑ k' ∈ range (k + 1), f k' =
      (∑ k ∈ range B, f k) ^ 2 + ∑ k ∈ range B, f k ^ 2 := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [sum_range_succ, mul_add, ih, sum_range_succ, sum_range_succ (fun k => f k ^ 2)]
    ring

omit [Fintype α] [DecidableEq α] in
private theorem target_zero_of_lt {s m k : ℕ} (hk : m < k) : target s m k = 0 := by
  simp [target]; omega

/-- The profile form of the bound. -/
private def prof (s B : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ k ∈ range B, f k * (s * k + ∑ k' ∈ range (k + 1), f k')

omit [Fintype α] [DecidableEq α] in
private theorem two_prof (s B : ℕ) (f : ℕ → ℕ) :
    2 * prof s B f = 2 * s * ∑ k ∈ range B, k * f k + (∑ k ∈ range B, f k) ^ 2 +
      ∑ k ∈ range B, f k ^ 2 := by
  have h := two_mul_tri f B
  unfold prof
  rw [add_assoc, ← h, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => by ring

omit [Fintype α] [DecidableEq α] in
-- The quadratic profile inequality, with equality only at the target.
private theorem prof_ge (s m B : ℕ) (W : ℕ → ℕ) (h0 : W 0 = 0)
    (hsum : ∑ k ∈ range B, W k = ∑ k ∈ range B, target s m k) :
    prof s B (target s m) ≤ prof s B W ∧
      (prof s B W ≤ prof s B (target s m) → ∀ k < B, W k = target s m k) := by
  have hW := two_prof s B W
  have hT := two_prof s B (target s m)
  set T := target s m
  -- per-index inequality in `ℤ`
  have key : ∀ k ∈ range B, ((W k : ℤ) - T k) ^ 2 + (2 * ((s : ℤ) * (m + 1))) * ((W k : ℤ) - T k) ≤
      (2 * (s : ℤ)) * ((k : ℤ) * W k) - (2 * (s : ℤ)) * ((k : ℤ) * T k) +
        ((W k : ℤ) ^ 2 - (T k : ℤ) ^ 2) := by
    intro k _
    have e : (2 * (s : ℤ)) * ((k : ℤ) * W k) - (2 * (s : ℤ)) * ((k : ℤ) * T k) +
        ((W k : ℤ) ^ 2 - (T k : ℤ) ^ 2) - (((W k : ℤ) - T k) ^ 2 +
          (2 * ((s : ℤ) * (m + 1))) * ((W k : ℤ) - T k)) =
        2 * ((s * k : ℤ) + T k - s * (m + 1)) * ((W k : ℤ) - T k) := by ring
    have hnn : 0 ≤ 2 * ((s * k : ℤ) + T k - s * (m + 1)) * ((W k : ℤ) - T k) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [T, target, h0]
      by_cases hkm : k ≤ m
      · have hT' : (T k : ℤ) = s * (m + 1 - k : ℕ) := by
          simp [T, target, show 1 ≤ k from hk, hkm]
        rw [hT', Nat.cast_sub (by omega)]
        push_cast
        ring_nf
        simp
      · have hT' : T k = 0 := target_zero_of_lt (by omega)
        rw [hT']
        push_cast
        apply mul_nonneg
        · have : (s * (m + 1) : ℤ) ≤ s * k := by
            exact_mod_cast Nat.mul_le_mul_left s (by omega)
          linarith
        · simp
    linarith
  have hsumZ : (∑ k ∈ range B, (W k : ℤ)) = ∑ k ∈ range B, (T k : ℤ) := by
    exact_mod_cast hsum
  have htot := sum_le_sum key
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at htot
  rw [hsumZ, sub_self, mul_zero, add_zero] at htot
  have hsq : 0 ≤ ∑ k ∈ range B, ((W k : ℤ) - T k) ^ 2 := sum_nonneg fun k _ => sq_nonneg _
  have hWZ : (2 * prof s B W : ℤ) = 2 * s * ∑ k ∈ range B, ((k : ℤ) * W k) +
      (∑ k ∈ range B, (W k : ℤ)) ^ 2 + ∑ k ∈ range B, (W k : ℤ) ^ 2 := by exact_mod_cast hW
  have hTZ : (2 * prof s B T : ℤ) = 2 * s * ∑ k ∈ range B, ((k : ℤ) * T k) +
      (∑ k ∈ range B, (T k : ℤ)) ^ 2 + ∑ k ∈ range B, (T k : ℤ) ^ 2 := by exact_mod_cast hT
  rw [hsumZ] at hWZ
  constructor
  · have : (prof s B T : ℤ) ≤ prof s B W := by linarith
    exact_mod_cast this
  · intro hle
    have hle' : (prof s B W : ℤ) ≤ prof s B T := by exact_mod_cast hle
    have hzero : ∑ k ∈ range B, ((W k : ℤ) - T k) ^ 2 = 0 := by linarith
    intro k hk
    have := (sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ((W k : ℤ) - T k))).mp hzero k
      (mem_range.mpr hk)
    have : (W k : ℤ) = T k := by nlinarith [sq_nonneg ((W k : ℤ) - T k)]
    exact_mod_cast this

omit [DecidableEq α] in
/-- Any rank function with ranks at least one and `∑ₖ T k` jobs has `bound ≥ targetBound`, with
equality only when exactly `T k` jobs have rank `k`. -/
theorem targetBound_le (s m : ℕ) (r : α → ℕ) (hr : ∀ j, 1 ≤ r j)
    (hcard : Fintype.card α = ∑ k ∈ range (m + 1), target s m k) :
    targetBound s m ≤ bound s r ∧
      (bound s r ≤ targetBound s m → ∀ k, (univ.filter fun j => r j = k).card = target s m k) ∧
      ((∀ k, (univ.filter fun j => r j = k).card = target s m k) →
        bound s r = targetBound s m) := by
  set B := univ.sup r + m + 2 with hBdef
  have hrB : ∀ j, r j < B := fun j => by
    have := le_sup (f := r) (mem_univ j)
    omega
  let W := fun k => (univ.filter fun j => r j = k).card
  have hext : ∀ f : ℕ → ℕ, (∀ k, m < k → f k = 0) →
      ∑ k ∈ range B, f k * (s * k + ∑ k' ∈ range (k + 1), target s m k') =
        ∑ k ∈ range (m + 1), f k * (s * k + ∑ k' ∈ range (k + 1), target s m k') := by
    intro f hf
    refine (sum_subset (fun x hx => mem_range.mpr (by rw [mem_range] at hx; omega))
      fun k _ hk => ?_).symm
    rw [hf k (by rw [mem_range] at hk; omega), zero_mul]
  have hTB : targetBound s m = prof s B (target s m) :=
    (hext _ fun k hk => target_zero_of_lt hk).symm
  have hcount : ∀ k, (univ.filter fun i => r i ≤ k).card = ∑ k' ∈ range (k + 1), W k' := by
    intro k
    rw [card_eq_sum_card_fiberwise (f := r) (t := range (k + 1))]
    · refine sum_congr rfl fun k' hk' => ?_
      congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨by have := mem_range.mp hk'; omega, h⟩
    · intro i hi
      exact mem_range.mpr (by have := (mem_filter.mp hi).2; omega)
  have hbound : bound s r = prof s B W := by
    unfold bound prof
    rw [← sum_fiberwise_of_maps_to (g := r) (t := range B) (fun j _ => mem_range.mpr (hrB j))]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_congr rfl (g := fun _ => s * k + ∑ k' ∈ range (k + 1), W k')]
    · rw [sum_const, smul_eq_mul]
    intro j hj
    have hjk : r j = k := (mem_filter.mp hj).2
    rw [hjk, hcount]
  have hsumW : ∑ k ∈ range B, W k = Fintype.card α := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := r) (t := range B)
      (fun j _ => mem_range.mpr (hrB j))]
  have hsumT : ∑ k ∈ range B, target s m k = ∑ k ∈ range (m + 1), target s m k :=
    (sum_subset (fun x hx => mem_range.mpr (by rw [mem_range] at hx; omega)) fun k _ hk =>
      target_zero_of_lt (by rw [mem_range] at hk; omega)).symm
  have h0 : W 0 = 0 := by
    simp only [W, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies]
    intro j hj
    have := hr j
    omega
  obtain ⟨h1, h2⟩ := prof_ge s m B W h0 (by rw [hsumW, hsumT, hcard])
  refine ⟨by rw [hTB, hbound]; exact h1, fun hle k => ?_, fun hW => ?_⟩
  swap
  · rw [hbound, hTB, show W = target s m from funext hW]
  rw [hbound, hTB] at hle
  by_cases hk : k < B
  · exact h2 hle k hk
  · have hW0 : W k = 0 := by
      simp only [W, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies]
      intro j hj
      have := hrB j
      omega
    exact hW0.trans (target_zero_of_lt (by omega)).symm

end Profile

/-! ### Groups of a head and zero-time jobs -/

section Heads

variable {i : ChainsSerialBatchingCompletionTimeInstance}

/-- A head map: every job points to the head of its group, which precedes it in its chain; only
heads have positive processing time, equal to the size of their group. -/
structure HeadMap (i : ChainsSerialBatchingCompletionTimeInstance) where
  head : Job i → Job i
  head_head : ∀ j, head (head j) = head j
  prec_head : ∀ j, head j ≠ j → Prec i (head j) j
  zero : ∀ j, head j ≠ j → processingTime i j = 0
  size : ∀ h, head h = h → (univ.filter fun j => head j = h).card = processingTime i h

private theorem card_le_sum (H : HeadMap i) (S : Finset (Job i))
    (hS : ∀ x ∈ S, H.head x ∈ S) :
    S.card ≤ ∑ x ∈ S, processingTime i x ∧
      (∑ x ∈ S, processingTime i x ≤ S.card → ∀ x, H.head x ∈ S → x ∈ S) ∧
      ((∀ x, H.head x ∈ S → x ∈ S) → ∑ x ∈ S, processingTime i x = S.card) := by
  let Hs := S.filter fun h => H.head h = h
  have h1 : ∑ x ∈ S, processingTime i x = ∑ h ∈ Hs, processingTime i h := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : H.head x = x
    · rw [ite_eq_left hx]
    · rw [ite_eq_right hx, H.zero x hx]
  have h2 : ∀ h ∈ Hs, (S.filter fun y => H.head y = h).card ≤ processingTime i h :=
    fun h hh => (H.size h (mem_filter.mp hh).2) ▸
      card_le_card (filter_subset_filter _ (subset_univ S))
  have h3 : S.card = ∑ h ∈ Hs, (S.filter fun y => H.head y = h).card :=
    card_eq_sum_card_fiberwise fun y hy => mem_filter.mpr ⟨hS y hy, H.head_head y⟩
  refine ⟨h1 ▸ h3 ▸ sum_le_sum h2, fun hle x hx => ?_, fun hcl => ?_⟩
  swap
  · rw [h1, h3]
    refine sum_congr rfl fun h hh => ?_
    rw [← H.size h (mem_filter.mp hh).2]
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hy => ⟨hcl y (hy ▸ (mem_filter.mp hh).1), hy⟩, fun hy => hy.2⟩
  rw [h1, h3] at hle
  have heq := (sum_eq_sum_iff_of_le h2).mp (le_antisymm (sum_le_sum h2) hle)
  have hh : H.head x ∈ Hs := mem_filter.mpr ⟨hx, H.head_head x⟩
  have hc := heq _ hh
  rw [← H.size _ (mem_filter.mp hh).2] at hc
  have hsub : (S.filter fun y => H.head y = H.head x) = univ.filter fun y => H.head y = H.head x :=
    eq_of_subset_of_card_le (filter_subset_filter _ (subset_univ S)) hc.ge
  have : x ∈ univ.filter fun y => H.head y = H.head x := mem_filter.mpr ⟨mem_univ _, rfl⟩
  rw [← hsub] at this
  exact (mem_filter.mp this).1

/-- Under a head map, the total completion time is at least the rank bound; equality forces
every group into one batch. -/
theorem bound_le_cost (H : HeadMap i) (β : Job i → ℕ) (hβ : ∀ j j', Prec i j j' → β j ≤ β j') :
    bound i.2.2.1 (rank β) ≤ ∑ j, completionTime i β j ∧
      (∑ j, completionTime i β j ≤ bound i.2.2.1 (rank β) → ∀ j, β (H.head j) = β j) := by
  have hhead : ∀ x, β (H.head x) ≤ β x := fun x => by
    by_cases hx : H.head x = x
    · rw [hx]
    · exact hβ _ _ (H.prec_head x hx)
  have hS (j : Job i) : ∀ x ∈ univ.filter (fun y => β y ≤ β j),
      H.head x ∈ univ.filter (fun y => β y ≤ β j) := fun x hx =>
    mem_filter.mpr ⟨mem_univ _, (hhead x).trans (mem_filter.mp hx).2⟩
  have hfil : ∀ j, (univ.filter fun y => rank β y ≤ rank β j) = univ.filter fun y => β y ≤ β j :=
    fun j => by ext y; simp [rank_le_iff]
  have hterm : ∀ j, i.2.2.1 * rank β j + (univ.filter fun y => rank β y ≤ rank β j).card ≤
      completionTime i β j := fun j => by
    unfold completionTime
    rw [hfil]
    exact Nat.add_le_add_left (card_le_sum H _ (hS j)).1 _
  refine ⟨sum_le_sum fun j _ => hterm j, fun hle x => ?_⟩
  have heq := (sum_eq_sum_iff_of_le fun j _ => hterm j).mp (le_antisymm (sum_le_sum fun j _ =>
    hterm j) hle)
  have hx := heq (H.head x) (mem_univ _)
  unfold completionTime at hx
  rw [hfil] at hx
  unfold rank at hx
  have hmem := (card_le_sum H _ (hS (H.head x))).2.1 (by omega) x
    (mem_filter.mpr ⟨mem_univ _, le_rfl⟩)
  exact le_antisymm (hhead x) (mem_filter.mp hmem).2

/-- When every group lies in one batch, the total completion time equals the rank bound. -/
theorem cost_eq_bound (H : HeadMap i) (β : Job i → ℕ) (hβ : ∀ j, β (H.head j) = β j) :
    ∑ j, completionTime i β j = bound i.2.2.1 (rank β) := by
  refine sum_congr rfl fun j _ => ?_
  unfold completionTime
  have hfil : (univ.filter fun y => rank β y ≤ rank β j) = univ.filter fun y => β y ≤ β j := by
    ext y; simp [rank_le_iff]
  rw [hfil]
  have hS : ∀ x ∈ univ.filter (fun y => β y ≤ β j), H.head x ∈ univ.filter (fun y => β y ≤ β j) :=
    fun x hx => mem_filter.mpr ⟨mem_univ _, (hβ x).trans_le (mem_filter.mp hx).2⟩
  rw [(card_le_sum H _ hS).2.2 fun x hx => mem_filter.mpr ⟨mem_univ _,
    (hβ x).symm.trans_le (mem_filter.mp hx).2⟩]
  rfl

end Heads

/-! ### Laying groups out as jobs -/

section Layout

/-- A group of weight `w`: a head of processing time `w`, then `w - 1` jobs of time zero. -/
def block (w : ℕ) : List ℕ := w :: List.replicate (w - 1) 0

/-- The first job of group `u`. -/
def start (us : List ℕ) (u : ℕ) : ℕ := (us.take u).sum

/-- The group of job `x` and its position in the group. -/
def locate : List ℕ → ℕ → ℕ × ℕ
  | [], x => (0, x)
  | w :: us, x => if x < w then (0, x) else ((locate us (x - w)).1 + 1, (locate us (x - w)).2)

theorem start_succ (us : List ℕ) (u : ℕ) (hu : u < us.length) :
    start us (u + 1) = start us u + us.getD u 0 := by
  unfold start
  rw [List.take_add_one, List.sum_append, List.getD_eq_getElem _ _ hu]
  simp [List.getElem?_eq_getElem hu]

theorem start_mono (us : List ℕ) {u v : ℕ} (h : u ≤ v) : start us u ≤ start us v := by
  unfold start
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, List.sum_append]
  exact Nat.le_add_right _ _

theorem locate_spec : ∀ (us : List ℕ) (x : ℕ), x < us.sum →
    (locate us x).1 < us.length ∧ (locate us x).2 < us.getD (locate us x).1 0 ∧
      start us (locate us x).1 + (locate us x).2 = x
  | [], x, h => by simp at h
  | w :: us, x, h => by
    unfold locate
    split_ifs with hx
    · simp [start, hx]
    · obtain ⟨h1, h2, h3⟩ := locate_spec us (x - w) (by simp at h; omega)
      refine ⟨by simpa using h1, by simpa using h2, ?_⟩
      simp only [start, List.take_succ_cons, List.sum_cons] at h3 ⊢
      omega

theorem locate_start : ∀ (us : List ℕ) (u t : ℕ), u < us.length → t < us.getD u 0 →
    locate us (start us u + t) = (u, t)
  | [], _, _, h, _ => by simp at h
  | w :: us, 0, t, _, ht => by simp [locate, start] at ht ⊢; omega
  | w :: us, u + 1, t, hu, ht => by
    have h := locate_start us u t (by simpa using hu) (by simpa using ht)
    have he : start (w :: us) (u + 1) + t = w + (start us u + t) := by
      simp only [start, List.take_succ_cons, List.sum_cons]
      omega
    rw [he]
    unfold locate
    rw [ite_eq_right (by omega), show w + (start us u + t) - w = start us u + t by omega, h]

theorem length_flatMap_block (us : List ℕ) (hpos : ∀ w ∈ us, 1 ≤ w) :
    (us.flatMap block).length = us.sum := by
  induction us with
  | nil => rfl
  | cons w us ih =>
    simp only [List.flatMap_cons, List.length_append, List.sum_cons, block, List.length_cons,
      List.length_replicate]
    rw [ih fun v hv => hpos v (List.mem_cons_of_mem _ hv)]
    have := hpos w List.mem_cons_self
    omega

theorem getD_flatMap_block : ∀ (us : List ℕ), (∀ w ∈ us, 1 ≤ w) → ∀ (u t : ℕ), u < us.length →
    t < us.getD u 0 → (us.flatMap block).getD (start us u + t) 0 = if t = 0 then us.getD u 0 else 0
  | [], _, _, _, h, _ => by simp at h
  | w :: us, hpos, 0, t, _, ht => by
    simp only [List.flatMap_cons, start, List.take_zero, List.sum_nil, zero_add,
      List.getD_cons_zero] at ht ⊢
    have hlen : (block w).length = w := by
      have := hpos w List.mem_cons_self
      simp [block]; omega
    rw [List.getD_append _ _ _ _ (by omega)]
    rcases t with _ | t
    · simp [block]
    · simp only [block, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
        List.getElem?_replicate]
      split <;> rfl
  | w :: us, hpos, u + 1, t, hu, ht => by
    have hlen : (block w).length = w := by
      have := hpos w List.mem_cons_self
      simp [block]; omega
    have h := getD_flatMap_block us (fun v hv => hpos v (List.mem_cons_of_mem _ hv)) u t
      (by simpa using hu) (by simpa using ht)
    simp only [List.flatMap_cons, start, List.take_succ_cons, List.sum_cons,
      List.getD_cons_succ] at h ⊢
    rw [List.getD_append_right _ _ _ _ (by omega), hlen,
      show w + (us.take u).sum + t - w = (us.take u).sum + t by omega]
    exact h

theorem getD_flatMap_const {α : Type} (g : α → List ℕ) (c : ℕ) (hc : ∀ a, (g a).length = c) :
    ∀ (L : List α) (i t : ℕ) (hi : i < L.length), t < c →
      (L.flatMap g).getD (c * i + t) 0 = (g L[i]).getD t 0
  | [], _, _, hi, _ => by simp at hi
  | a :: L, 0, t, _, ht => by
    simp only [List.flatMap_cons, Nat.mul_zero, zero_add, List.getElem_cons_zero]
    rw [List.getD_append _ _ _ _ (by rw [hc]; exact ht)]
  | a :: L, i + 1, t, hi, ht => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [List.getD_append_right _ _ _ _ (by rw [hc]; nlinarith), hc,
      show c * (i + 1) + t - c = c * i + t by rw [Nat.mul_succ]; omega]
    exact getD_flatMap_const g c hc L i t (by simpa using hi) ht

theorem locate_between (us : List ℕ) (x a b : ℕ) (hx : x < us.sum) (ha : start us a ≤ x)
    (hb : x < start us b) : a ≤ (locate us x).1 ∧ (locate us x).1 < b := by
  obtain ⟨h1, h2, h3⟩ := locate_spec us x hx
  have hs := start_succ us _ h1
  constructor
  · by_contra h
    have := start_mono us (show (locate us x).1 + 1 ≤ a by omega)
    omega
  · by_contra h
    have := start_mono us (show b ≤ (locate us x).1 by omega)
    omega

theorem locate_mono (us : List ℕ) {x y : ℕ} (hy : y < us.sum) (h : x ≤ y) :
    (locate us x).1 ≤ (locate us y).1 := by
  obtain ⟨g1, g2, g3⟩ := locate_spec us y hy
  obtain ⟨h1, h2, h3⟩ := locate_spec us x (by omega)
  have hs := start_succ us _ g1
  by_contra hlt
  have := start_mono us (show (locate us y).1 + 1 ≤ (locate us x).1 by omega)
  omega

/-- The pairs `(o + a, o + b)` with `a < b < L`: one chain on the jobs `o, …, o + L - 1`. -/
def chainPairs (o L : ℕ) : List (ℕ × ℕ) :=
  (List.range L).flatMap fun b => (List.range b).map fun a => (o + a, o + b)

theorem mem_chainPairs (o L x y : ℕ) :
    (x, y) ∈ chainPairs o L ↔ o ≤ x ∧ x < y ∧ y < o + L := by
  simp only [chainPairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨b, hb, a, ha, rfl, rfl⟩
    omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨y - o, by omega, x - o, by omega, by omega, by omega⟩

end Layout

/-! ### The gadget at the level of groups -/

section Gadget

/-- The number of batches: one dump batch, one batch per element, one batch of markers. -/
def nBatches (q : ℕ) : ℕ := 3 * q + 2

/-- Base weight of an element group; the group of element `u` has weight `base q + u`. -/
def base (q : ℕ) : ℕ := 3 * q + 1

/-- Base weight of a marker group. -/
def mark0 (q : ℕ) : ℕ := 9 * q ^ 2 + 4 * q + 1

/-- The common weight of the four groups of a set. -/
def setWeight (q : ℕ) : ℕ := 3 * base q + 9 * q + mark0 q

/-- The set-up time. -/
def setup (q n : ℕ) : ℕ := (n + q + 1) * setWeight q

/-- The weight of the marker of a set whose elements sum to `σ`. -/
def markWeight (q σ : ℕ) : ℕ := mark0 q + 9 * q - σ

/-- The weight of the markers of an exact cover. -/
def coverMarks (q : ℕ) : ℕ := q * (mark0 q + 9 * q) - ∑ u ∈ range (3 * q), u

/-- The weight of the groups that batch `k` holds besides its own big group. -/
def slack (q n k : ℕ) : ℕ :=
  if k = 1 then (n - q) * setWeight q else if k = nBatches q then coverMarks q else base q + (k - 2)

/-- The weight of the big group of batch `k`. -/
def big (q n k : ℕ) : ℕ := target (setup q n) (nBatches q) k - slack q n k

theorem setWeight_pos (q : ℕ) : 0 < setWeight q := by simp [setWeight, mark0]

theorem slack_lt_setup (q n k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ nBatches q) :
    slack q n k < setup q n := by
  have hΛpos := setWeight_pos q
  have hcov : coverMarks q ≤ q * setWeight q := by
    unfold coverMarks
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left q (by simp [setWeight]; omega))
  unfold slack setup
  split_ifs with ha hb
  · exact Nat.mul_lt_mul_of_pos_right (by omega) hΛpos
  · exact hcov.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) hΛpos)
  · have : base q + (k - 2) < setWeight q := by
      simp [setWeight, base, nBatches] at h2 ⊢; omega
    nlinarith

theorem setup_le_target (q n k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ nBatches q) :
    setup q n ≤ target (setup q n) (nBatches q) k := by
  simp only [target, h1, h2, and_self, ↓reduceIte]
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem big_add_slack (q n k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ nBatches q) :
    big q n k + slack q n k = target (setup q n) (nBatches q) k := by
  have := slack_lt_setup q n k h1 h2
  have := setup_le_target q n k h1 h2
  unfold big
  omega

/-- Exact batch weights force an exact cover. Here `ρB k`, `ρE j t` and `ρM j` are the batches of
the big group of batch `k`, of the `t`-th element group of set `j` and of the marker of set `j`;
`el j t` are the elements of set `j`, in increasing order. -/
theorem cover_of_exact (q n : ℕ) (hqn : q ≤ n) (el : Fin n → Fin 3 → ℕ)
    (hel : ∀ j t, el j t < 3 * q) (hmono : ∀ j, el j 0 < el j 1 ∧ el j 1 < el j 2)
    (ρB : ℕ → ℕ) (ρE : Fin n → Fin 3 → ℕ) (ρM : Fin n → ℕ)
    (hord : ∀ j, ρE j 0 ≤ ρE j 1 ∧ ρE j 1 ≤ ρE j 2 ∧ ρE j 2 ≤ ρM j)
    (hexact : ∀ k, (∑ k' ∈ Icc 1 (nBatches q) with ρB k' = k, big q n k') +
      (∑ x : Fin n × Fin 3 with ρE x.1 x.2 = k, (base q + el x.1 x.2)) +
      (∑ j : Fin n with ρM j = k, markWeight q (el j 0 + el j 1 + el j 2)) =
        target (setup q n) (nBatches q) k) :
    ∃ C : Finset (Fin n), ∀ u < 3 * q, ∃! j, j ∈ C ∧ ∃ t, el j t = u := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, fun u hu => by have := hqn; omega⟩
  have : Nonempty (Fin n × Fin 3) := ⟨(⟨0, hn⟩, 0)⟩
  set m := nBatches q with hm
  set s := setup q n with hs
  set Λ := setWeight q with hΛ
  set E := fun k => ∑ x : Fin n × Fin 3 with ρE x.1 x.2 = k, (base q + el x.1 x.2) with hE
  set M := fun k => ∑ j : Fin n with ρM j = k, markWeight q (el j 0 + el j 1 + el j 2) with hM
  have hT1 : ∀ k, 1 ≤ k → k ≤ m → target s m k = s * (m + 1 - k) := fun k h1 h2 => by
    simp [target, h1, h2]
  have hT0 : ∀ k, ¬ (1 ≤ k ∧ k ≤ m) → target s m k = 0 := fun k h => by simp [target, h]
  have hσ : ∀ j, el j 0 + el j 1 + el j 2 + 6 ≤ 9 * q := fun j => by
    have := hel j 2
    have := hmono j
    omega
  have hmark : ∀ j, mark0 q + 6 ≤ markWeight q (el j 0 + el j 1 + el j 2) := fun j => by
    have := hσ j
    unfold markWeight
    omega
  have hitems : (∑ x : Fin n × Fin 3, (base q + el x.1 x.2)) +
      ∑ j : Fin n, markWeight q (el j 0 + el j 1 + el j 2) = n * Λ := by
    rw [Fintype.sum_prod_type, ← sum_add_distrib, show n * Λ = ∑ _j : Fin n, Λ by simp]
    refine sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_three]
    have := hσ j
    simp only [hΛ, setWeight, markWeight]
    omega
  have hEle : ∀ k, E k ≤ ∑ x : Fin n × Fin 3, (base q + el x.1 x.2) := fun k =>
    sum_le_sum_of_subset (filter_subset _ _)
  have hMle : ∀ k, M k ≤ ∑ j : Fin n, markWeight q (el j 0 + el j 1 + el j 2) := fun k =>
    sum_le_sum_of_subset (filter_subset _ _)
  have hsΛ : s = (n + q + 1) * Λ := rfl
  have hΛpos : 0 < Λ := setWeight_pos q
  have hslack : ∀ k, 1 ≤ k → k ≤ m → slack q n k < s := fun k h1 h2 => slack_lt_setup q n k h1 h2
  have hsT : ∀ k, 1 ≤ k → k ≤ m → s ≤ target s m k := fun k h1 h2 => setup_le_target q n k h1 h2
  have hbig : ∀ k, 1 ≤ k → k ≤ m → big q n k + slack q n k = target s m k := fun k h1 h2 =>
    big_add_slack q n k h1 h2
  have hbig_gt : ∀ k k', 1 ≤ k → k < k' → k' ≤ m → target s m k' < big q n k := by
    intro k k' h1 hlt h2
    have h3 := hslack k h1 (by omega)
    have h4 := hbig k h1 (by omega)
    rw [hT1 k h1 (by omega)] at h4
    rw [hT1 k' (by omega) h2]
    have : s * (m + 1 - k') + s ≤ s * (m + 1 - k) := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left s (by omega)
    omega
  have hitems_lt : n * Λ < s := by rw [hsΛ]; exact Nat.mul_lt_mul_of_pos_right (by omega) hΛpos
  -- every group lies in a batch `1, …, m`
  have hrankE : ∀ x : Fin n × Fin 3, 1 ≤ ρE x.1 x.2 ∧ ρE x.1 x.2 ≤ m := fun x => by
    by_contra h
    have hx := hexact (ρE x.1 x.2)
    rw [hT0 _ h] at hx
    have : base q + el x.1 x.2 ≤ E (ρE x.1 x.2) :=
      single_le_sum (f := fun y : Fin n × Fin 3 => base q + el y.1 y.2)
        (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ x, rfl⟩)
    have hb : 1 ≤ base q := by unfold base; omega
    simp only [hE] at this
    omega
  have hrankM : ∀ j, 1 ≤ ρM j ∧ ρM j ≤ m := fun j => by
    by_contra h
    have hx := hexact (ρM j)
    rw [hT0 _ h] at hx
    have : markWeight q (el j 0 + el j 1 + el j 2) ≤ M (ρM j) :=
      single_le_sum (f := fun j : Fin n => markWeight q (el j 0 + el j 1 + el j 2))
        (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ j, rfl⟩)
    simp only [hM] at this
    have := hmark j
    omega
  have hbigpos : ∀ k, 1 ≤ k → k ≤ m → 1 ≤ big q n k := fun k h1 h2 => by
    have := hslack k h1 h2
    have := hsT k h1 h2
    change 1 ≤ target s m k - slack q n k
    omega
  have hrankB : ∀ k, 1 ≤ k → k ≤ m → 1 ≤ ρB k ∧ ρB k ≤ m := fun k h1 h2 => by
    by_contra h
    have hx := hexact (ρB k)
    rw [hT0 _ h] at hx
    have : big q n k ≤ ∑ k' ∈ Icc 1 m with ρB k' = ρB k, big q n k' :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, h2⟩, rfl⟩)
    have := hbigpos k h1 h2
    omega
  -- the big groups sit one per batch, in order
  have hB_le : ∀ k, 1 ≤ k → k ≤ m → ρB k ≤ k := fun k h1 h2 => by
    by_contra hlt
    push Not at hlt
    obtain ⟨_, hrm⟩ := hrankB k h1 h2
    have hx := hexact (ρB k)
    have : big q n k ≤ ∑ k' ∈ Icc 1 m with ρB k' = ρB k, big q n k' :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, h2⟩, rfl⟩)
    have := hbig_gt k (ρB k) h1 hlt hrm
    omega
  have hB_some : ∀ k, 1 ≤ k → k ≤ m → ∃ k' ∈ Icc 1 m, ρB k' = k := fun k h1 h2 => by
    by_contra hno
    push Not at hno
    have hzero : (∑ k' ∈ Icc 1 m with ρB k' = k, big q n k') = 0 :=
      sum_eq_zero fun k' hk' => absurd (mem_filter.mp hk').2 (hno k' (mem_filter.mp hk').1)
    have hx := hexact k
    rw [hzero, zero_add] at hx
    have := hEle k
    have := hMle k
    have := hsT k h1 h2
    simp only [hE, hM] at *
    omega
  have hB : ∀ d k, m - k = d → 1 ≤ k → k ≤ m → ρB k = k := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro k hd h1 h2
      obtain ⟨k', hk', hρ⟩ := hB_some k h1 h2
      obtain ⟨h1', h2'⟩ := mem_Icc.mp hk'
      have hle := hB_le k' h1' h2'
      rcases (show k ≤ k' by omega).eq_or_lt with heq | hlt
      · rw [heq]
        exact heq ▸ hρ
      · have := ih (m - k') (by omega) k' rfl h1' h2'
        omega
  -- the other groups of batch `k` weigh exactly its slack
  have hslot : ∀ k, 1 ≤ k → k ≤ m → E k + M k = slack q n k := fun k h1 h2 => by
    have hfil : (Icc 1 m).filter (fun k' => ρB k' = k) = {k} := by
      ext k'
      simp only [mem_filter, mem_Icc, mem_singleton]
      constructor
      · rintro ⟨⟨h1', h2'⟩, hρ⟩
        have := hB _ k' rfl h1' h2'
        omega
      · intro hk'
        rw [hk']
        exact ⟨⟨h1, h2⟩, hB _ k rfl h1 h2⟩
    have hx := hexact k
    rw [hfil, sum_singleton, ← hbig k h1 h2] at hx
    simp only [hE, hM]
    omega
  -- element batches: exactly one element group, of the right element, and no marker
  have hnoMark : ∀ u < 3 * q, ∀ j, ρM j ≠ u + 2 := fun u hu j hj => by
    have h := hslot (u + 2) (by omega) (by simp [hm, nBatches]; omega)
    have hsl : slack q n (u + 2) = base q + u := by
      have h1 : u + 2 ≠ 1 := by omega
      have h2 : u + 2 ≠ nBatches q := by unfold nBatches; omega
      simp only [slack, h1, h2, ↓reduceIte]
      omega
    rw [hsl] at h
    have : markWeight q (el j 0 + el j 1 + el j 2) ≤ M (u + 2) :=
      single_le_sum (f := fun j : Fin n => markWeight q (el j 0 + el j 1 + el j 2))
        (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ j, hj⟩)
    have := hmark j
    simp only [hM, base, mark0] at *
    nlinarith
  have hD : ∀ u, u < 3 * q → ∃ x : Fin n × Fin 3,
      (∀ y : Fin n × Fin 3, ρE y.1 y.2 = u + 2 ↔ y = x) ∧ el x.1 x.2 = u := by
    intro u hu
    have h := hslot (u + 2) (by omega) (by simp [hm, nBatches]; omega)
    have hsl : slack q n (u + 2) = base q + u := by
      have h1 : u + 2 ≠ 1 := by omega
      have h2 : u + 2 ≠ nBatches q := by unfold nBatches; omega
      simp only [slack, h1, h2, ↓reduceIte]
      omega
    have hM0 : M (u + 2) = 0 :=
      sum_eq_zero fun j hj => absurd (mem_filter.mp hj).2 (hnoMark u hu j)
    rw [hsl, hM0, add_zero] at h
    set A := univ.filter fun y : Fin n × Fin 3 => ρE y.1 y.2 = u + 2 with hA
    have hEA : E (u + 2) = ∑ y ∈ A, (base q + el y.1 y.2) := rfl
    have hcard : A.card = 1 := by
      rcases Nat.lt_or_ge A.card 2 with hlt | hge
      · rcases Nat.lt_or_ge A.card 1 with h0 | h1
        · have : A = ∅ := card_eq_zero.mp (by omega)
          rw [hEA, this, sum_empty] at h
          unfold base at h
          omega
        · omega
      · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hge
        have hsub : ({a, b} : Finset _) ⊆ A := by
          intro y hy
          rcases mem_insert.mp hy with rfl | hy
          · exact ha
          · rw [mem_singleton.mp hy]; exact hb
        have := sum_le_sum_of_subset (f := fun y : Fin n × Fin 3 => base q + el y.1 y.2) hsub
        rw [sum_pair hab, ← hEA, h] at this
        unfold base at this
        omega
    obtain ⟨x, hx⟩ := card_eq_one.mp hcard
    refine ⟨x, fun y => ?_, ?_⟩
    · have : y ∈ A ↔ y = x := by rw [hx, mem_singleton]
      simpa [hA] using this
    · rw [hEA, hx, sum_singleton] at h
      omega
  choose! x hxA hxel using hD
  -- the marker batch holds at most `q` markers
  set C := univ.filter fun j => ρM j = m with hC
  have hCcard : C.card ≤ q := by
    have h := hslot m (by simp [hm, nBatches]) le_rfl
    have hsl : slack q n m = coverMarks q := by simp [slack, hm, nBatches]
    rw [hsl] at h
    have hlow : C.card * (mark0 q + 6) ≤ M m := by
      have := card_nsmul_le_sum C (fun j => markWeight q (el j 0 + el j 1 + el j 2))
        (mark0 q + 6) (fun j _ => hmark j)
      simpa [smul_eq_mul] using this
    have hup : coverMarks q ≤ q * (mark0 q + 9 * q) := Nat.sub_le _ _
    by_contra hgt
    push Not at hgt
    have := Nat.mul_le_mul_right (mark0 q + 6) (show q + 1 ≤ C.card by omega)
    unfold mark0 at *
    nlinarith
  -- every element group in an element batch belongs to a set whose marker is in the last batch
  have hEM : ∀ j t, ρE j t ≤ ρM j := fun j t => by
    obtain ⟨a, b, c⟩ := hord j
    fin_cases t <;> simp <;> omega
  have hxC : ∀ u < 3 * q, (x u).1 ∈ C := fun u hu => by
    obtain ⟨_, h2⟩ := hrankM (x u).1
    have hge : u + 2 ≤ ρM (x u).1 := by
      have h := (hxA u hu (x u)).mpr rfl
      have := hEM (x u).1 (x u).2
      omega
    have hne : ¬ ρM (x u).1 < m := fun hlt =>
      hnoMark (ρM (x u).1 - 2) (by simp [hm, nBatches] at hlt; omega) (x u).1 (by omega)
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  -- counting: the `3q` element groups fill the groups of the sets with a marker in the last batch
  have hinj : Set.InjOn x (range (3 * q) : Set ℕ) := fun u hu v hv h => by
    have hu' := hxel u (mem_range.mp hu)
    have hv' := hxel v (mem_range.mp hv)
    rw [h] at hu'
    omega
  have hX : (range (3 * q)).image x = C ×ˢ (univ : Finset (Fin 3)) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
      exact mem_product.mpr ⟨hxC u (mem_range.mp hu), mem_univ _⟩
    · rw [card_image_of_injOn hinj, card_product, card_range, card_univ, Fintype.card_fin]
      omega
  refine ⟨C, fun u hu => ⟨(x u).1, ⟨hxC u hu, (x u).2, hxel u hu⟩, ?_⟩⟩
  rintro j ⟨hj, t, ht⟩
  have hmem : (j, t) ∈ (range (3 * q)).image x := by
    rw [hX]
    exact mem_product.mpr ⟨hj, mem_univ _⟩
  obtain ⟨v, hv, hvx⟩ := mem_image.mp hmem
  have hv' := hxel v (mem_range.mp hv)
  rw [hvx] at hv'
  have hvu : v = u := by simp only at hv'; omega
  rw [← hvu, hvx]

/-- An exact cover gives exact batch weights: the sets of the cover put their element groups in
the batches of their elements and their markers in the last batch, the other sets go to the
first batch, and the big group of batch `k` stays in batch `k`. -/
theorem exact_of_cover (q n : ℕ) (el : Fin n → Fin 3 → ℕ)
    (hel : ∀ j t, el j t < 3 * q) (hmono : ∀ j, el j 0 < el j 1 ∧ el j 1 < el j 2)
    (C : Finset (Fin n)) (hC : ∀ u < 3 * q, ∃! j, j ∈ C ∧ ∃ t, el j t = u) :
    (∀ j, (if j ∈ C then el j 0 + 2 else 1) ≤ (if j ∈ C then el j 1 + 2 else 1) ∧
      (if j ∈ C then el j 1 + 2 else 1) ≤ (if j ∈ C then el j 2 + 2 else 1) ∧
      (if j ∈ C then el j 2 + 2 else 1) ≤ (if j ∈ C then nBatches q else 1)) ∧
    ∀ k, (∑ k' ∈ Icc 1 (nBatches q) with k' = k, big q n k') +
      (∑ x : Fin n × Fin 3 with (if x.1 ∈ C then el x.1 x.2 + 2 else 1) = k,
        (base q + el x.1 x.2)) +
      (∑ j : Fin n with (if j ∈ C then nBatches q else 1) = k,
        markWeight q (el j 0 + el j 1 + el j 2)) = target (setup q n) (nBatches q) k := by
  classical
  set m := nBatches q with hm
  have hσ : ∀ j, el j 0 + el j 1 + el j 2 + 6 ≤ 9 * q := fun j => by
    have := hel j 2
    have := hmono j
    omega
  -- the elements of the cover's sets are exactly `0, …, 3q - 1`, each once
  have hinj : ∀ x ∈ C ×ˢ (univ : Finset (Fin 3)), ∀ y ∈ C ×ˢ (univ : Finset (Fin 3)),
      el x.1 x.2 = el y.1 y.2 → x = y := by
    intro x hx y hy hxy
    obtain ⟨hx1, -⟩ := mem_product.mp hx
    obtain ⟨hy1, -⟩ := mem_product.mp hy
    obtain ⟨j, -, hj⟩ := hC _ (hel x.1 x.2)
    have h1 := hj x.1 ⟨hx1, x.2, rfl⟩
    have h2 := hj y.1 ⟨hy1, y.2, hxy.symm⟩
    have hfst : x.1 = y.1 := h1.trans h2.symm
    have hsnd : x.2 = y.2 := by
      have hxy' : el x.1 x.2 = el x.1 y.2 := by rw [hxy, hfst]
      obtain ⟨a, b⟩ := hmono x.1
      have key : ∀ t t' : Fin 3, el x.1 t = el x.1 t' → t = t' := by
        intro t t' h
        fin_cases t <;> fin_cases t' <;> simp at h ⊢ <;> omega
      exact key _ _ hxy'
    exact Prod.ext hfst hsnd
  have himage : (C ×ˢ (univ : Finset (Fin 3))).image (fun x => el x.1 x.2) = range (3 * q) := by
    ext u
    simp only [mem_image, mem_product, mem_univ, and_true, mem_range]
    constructor
    · rintro ⟨x, -, rfl⟩
      exact hel _ _
    · intro hu
      obtain ⟨j, ⟨hj, t, ht⟩, -⟩ := hC u hu
      exact ⟨(j, t), hj, ht⟩
  have hcard : C.card = q := by
    have := card_image_of_injOn (s := C ×ˢ (univ : Finset (Fin 3))) (f := fun x => el x.1 x.2)
      fun x hx y hy h => hinj x hx y hy h
    rw [himage, card_range, card_product, card_univ, Fintype.card_fin] at this
    omega
  have hsumC : ∑ j ∈ C, (el j 0 + el j 1 + el j 2) = ∑ u ∈ range (3 * q), u := by
    rw [← himage, sum_image fun x hx y hy h => hinj x hx y hy h, sum_product]
    exact sum_congr rfl fun j _ => by rw [Fin.sum_univ_three]
  have hset : ∀ j, (∑ t, (base q + el j t)) + markWeight q (el j 0 + el j 1 + el j 2) =
      setWeight q := fun j => by
    rw [Fin.sum_univ_three]
    have := hσ j
    unfold markWeight setWeight
    omega
  have hm2 : 2 ≤ m := by simp [hm, nBatches]
  have hmq : nBatches q = 3 * q + 2 := rfl
  refine ⟨fun j => ?_, fun k => ?_⟩
  · obtain ⟨a, b⟩ := hmono j
    have := hel j 2
    by_cases hj : j ∈ C <;> simp only [hj, ite_true, ite_false] <;> omega
  have hB : (∑ k' ∈ Icc 1 m with k' = k, big q n k') = if 1 ≤ k ∧ k ≤ m then big q n k else 0 := by
    rw [sum_filter, sum_ite_eq']
    simp [mem_Icc]
  rw [hB]
  have hnoE : ∀ k, (∀ x : Fin n × Fin 3, (if x.1 ∈ C then el x.1 x.2 + 2 else 1) ≠ k) →
      (∑ x : Fin n × Fin 3 with (if x.1 ∈ C then el x.1 x.2 + 2 else 1) = k,
        (base q + el x.1 x.2)) = 0 := fun k h =>
    sum_eq_zero fun x hx => absurd (mem_filter.mp hx).2 (h x)
  have hnoM : ∀ k, (∀ j : Fin n, (if j ∈ C then m else 1) ≠ k) →
      (∑ j : Fin n with (if j ∈ C then m else 1) = k,
        markWeight q (el j 0 + el j 1 + el j 2)) = 0 := fun k h =>
    sum_eq_zero fun j hj => absurd (mem_filter.mp hj).2 (h j)
  rcases Nat.lt_or_ge m k with hk | hk
  · -- beyond the last batch: nothing
    have h1 : ¬ (1 ≤ k ∧ k ≤ m) := by omega
    have hE0 : ∀ x : Fin n × Fin 3, (if x.1 ∈ C then el x.1 x.2 + 2 else 1) ≠ k := fun x => by
      have := hel x.1 x.2
      by_cases hx1 : x.1 ∈ C <;> simp [hx1] <;> omega
    have hM0 : ∀ j : Fin n, (if j ∈ C then m else 1) ≠ k := fun j => by
      by_cases hj : j ∈ C <;> simp [hj]
      all_goals omega
    rw [ite_eq_right h1, show target (setup q n) m k = 0 from target_zero_of_lt hk, zero_add,
      hnoE k hE0, hnoM k hM0]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have hE0 : ∀ x : Fin n × Fin 3, (if x.1 ∈ C then el x.1 x.2 + 2 else 1) ≠ 0 := fun x => by
      by_cases hx1 : x.1 ∈ C <;> simp [hx1]
    have hM0 : ∀ j : Fin n, (if j ∈ C then m else 1) ≠ 0 := fun j => by
      by_cases hj : j ∈ C <;> simp [hj]
      omega
    rw [ite_eq_right (show ¬ (1 ≤ 0 ∧ 0 ≤ m) by omega), zero_add,
      show target (setup q n) m 0 = 0 by simp [target], hnoE 0 hE0, hnoM 0 hM0]
  rw [ite_eq_left ⟨hk0, hk⟩, ← big_add_slack q n k hk0 hk, add_assoc]
  congr 1
  rcases (show k = 1 ∨ k = m ∨ (2 ≤ k ∧ k < m) by omega) with rfl | rfl | ⟨hk2, hkm⟩
  · -- the first batch takes the sets outside the cover
    have hfE : (univ.filter fun x : Fin n × Fin 3 => (if x.1 ∈ C then el x.1 x.2 + 2 else 1) = 1) =
        univ.filter fun x => x.1 ∉ C := by
      ext x
      by_cases hx1 : x.1 ∈ C <;> simp [hx1]
    have hfM : (univ.filter fun j : Fin n => (if j ∈ C then m else 1) = 1) =
        univ.filter fun j => j ∉ C := by
      ext j
      by_cases hj : j ∈ C <;> simp [hj]
      omega
    rw [hfE, hfM, sum_filter, sum_filter, Fintype.sum_prod_type, ← sum_add_distrib]
    have hsl : slack q n 1 = (n - q) * setWeight q := by simp [slack]
    rw [hsl]
    calc ∑ j : Fin n, ((∑ t : Fin 3, if j ∉ C then base q + el j t else 0) +
          if j ∉ C then markWeight q (el j 0 + el j 1 + el j 2) else 0)
        = ∑ j : Fin n, if j ∉ C then setWeight q else 0 := by
          refine sum_congr rfl fun j _ => ?_
          by_cases hj : j ∈ C
          · simp [hj]
          · simp only [hj, not_false_eq_true, ite_true]
            exact hset j
      _ = (n - q) * setWeight q := by
          rw [← sum_filter, sum_const, smul_eq_mul, filter_not, card_sdiff_of_subset
            (filter_subset _ _), card_univ, Fintype.card_fin, filter_mem_eq_inter, univ_inter,
            hcard]
  · -- the last batch takes the markers of the cover
    have hfE : (univ.filter fun x : Fin n × Fin 3 => (if x.1 ∈ C then el x.1 x.2 + 2 else 1) = m) =
        ∅ := by
      ext x
      have := hel x.1 x.2
      by_cases hx1 : x.1 ∈ C <;> simp [hx1] <;> omega
    have hfM : (univ.filter fun j : Fin n => (if j ∈ C then m else 1) = m) = C := by
      ext j
      by_cases hj : j ∈ C <;> simp [hj]
      omega
    rw [hfE, hfM, sum_empty, zero_add]
    have hsl : slack q n m = coverMarks q := by simp [slack, hm, nBatches]
    rw [hsl]
    have hadd : ∑ j ∈ C, markWeight q (el j 0 + el j 1 + el j 2) +
        ∑ j ∈ C, (el j 0 + el j 1 + el j 2) = q * (mark0 q + 9 * q) := by
      rw [← sum_add_distrib, ← hcard, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun j _ => ?_
      have := hσ j
      unfold markWeight
      omega
    rw [hsumC] at hadd
    unfold coverMarks
    omega
  · -- the batch of element `k - 2` takes the one element group of the cover for it
    have hu : k - 2 < 3 * q := by simp [hm, nBatches] at hkm; omega
    obtain ⟨j, ⟨hj, t, ht⟩, -⟩ := hC (k - 2) hu
    have hfE : (univ.filter fun x : Fin n × Fin 3 => (if x.1 ∈ C then el x.1 x.2 + 2 else 1) = k) =
        {(j, t)} := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hy
        have hy1 : y.1 ∈ C := by
          by_contra hy1
          simp [hy1] at hy
          omega
        simp only [hy1, ite_true] at hy
        exact hinj y (mem_product.mpr ⟨hy1, mem_univ _⟩) (j, t)
          (mem_product.mpr ⟨hj, mem_univ _⟩) (by simp only; omega)
      · rintro rfl
        simp only [hj, ite_true]
        omega
    have hfM : (univ.filter fun j : Fin n => (if j ∈ C then m else 1) = k) = ∅ := by
      ext j
      by_cases hj : j ∈ C <;> simp [hj]
      all_goals omega
    rw [hfE, hfM, sum_singleton, sum_empty, add_zero]
    have hsl : slack q n k = base q + (k - 2) := by
      simp only [slack, show k ≠ 1 by omega, show k ≠ nBatches q by omega, ↓reduceIte]
    rw [hsl, ht]

end Gadget

/-! ### The instance -/

section Instance

variable (q n : ℕ) (el : Fin n → Fin 3 → ℕ)

/-- The weights of the groups: the big groups of batches `1, …, m`, then for each set its three
element groups and its marker. -/
def units : List ℕ :=
  (List.range (nBatches q)).map (fun k => big q n (k + 1)) ++
    (List.finRange n).flatMap fun j =>
      [base q + el j 0, base q + el j 1, base q + el j 2, markWeight q (el j 0 + el j 1 + el j 2)]

/-- The chain of group `u`: each big group is a chain, and so are the four groups of a set. -/
def chainOf (u : ℕ) : ℕ := if u < nBatches q then u else nBatches q + (u - nBatches q) / 4

/-- The precedence pairs: all pairs of jobs of a chain, in order. -/
def pairs : List (ℕ × ℕ) :=
  (List.range (nBatches q)).flatMap
      (fun k => chainPairs (start (units q n el) k) (big q n (k + 1))) ++
    (List.range n).flatMap fun j =>
      chainPairs (start (units q n el) (nBatches q + 4 * j)) (setWeight q)

/-- The instance built from an exact-cover instance with sorted sets `el`. -/
def gadget : ChainsSerialBatchingCompletionTimeInstance :=
  ((units q n el).flatMap block, pairs q n el, setup q n, targetBound (setup q n) (nBatches q))

theorem units_length : (units q n el).length = nBatches q + 4 * n := by
  simp [units, List.length_flatMap]
  ring

theorem units_getD_big (k : ℕ) (hk : k < nBatches q) :
    (units q n el).getD k 0 = big q n (k + 1) := by
  rw [units, List.getD_append _ _ _ _ (by simpa using hk), List.getD_eq_getElem _ _ (by simpa)]
  simp

theorem units_getD_set (j : Fin n) (t : ℕ) (ht : t < 4) :
    (units q n el).getD (nBatches q + 4 * j + t) 0 =
      [base q + el j 0, base q + el j 1, base q + el j 2,
        markWeight q (el j 0 + el j 1 + el j 2)].getD t 0 := by
  rw [units, List.getD_append_right _ _ _ _ (by simp; omega), List.length_map, List.length_range,
    show nBatches q + 4 * j + t - nBatches q = 4 * j + t by omega,
    getD_flatMap_const _ 4 (fun _ => rfl) _ _ _ (by simp) ht, List.getElem_finRange]
  rfl

variable {q n el}

theorem units_pos (hel : ∀ j t, el j t < 3 * q) : ∀ w ∈ units q n el, 1 ≤ w := by
  intro w hw
  simp only [units, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with ⟨k, hk, rfl⟩ | ⟨j, h | h | h | h⟩
  · have := slack_lt_setup q n (k + 1) (by omega) (by omega)
    have := setup_le_target q n (k + 1) (by omega) (by omega)
    unfold big
    omega
  all_goals subst h
  · unfold base; omega
  · unfold base; omega
  · unfold base; omega
  · have := hel j 0
    have := hel j 1
    have := hel j 2
    unfold markWeight mark0
    omega

theorem start_set (hel : ∀ j t, el j t < 3 * q) (j : ℕ) (hj : j ≤ n) :
    start (units q n el) (nBatches q + 4 * j) =
      start (units q n el) (nBatches q) + j * setWeight q := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hlen := units_length q n el
    have hj' : j < n := by omega
    have e : nBatches q + 4 * (j + 1) = nBatches q + 4 * j + 3 + 1 := by ring
    have g0 : (units q n el).getD (nBatches q + 4 * j) 0 = base q + el ⟨j, hj'⟩ 0 := by
      simpa using units_getD_set q n el ⟨j, hj'⟩ 0 (by omega)
    have g1 : (units q n el).getD (nBatches q + 4 * j + 1) 0 = base q + el ⟨j, hj'⟩ 1 := by
      simpa using units_getD_set q n el ⟨j, hj'⟩ 1 (by omega)
    have g2 : (units q n el).getD (nBatches q + 4 * j + 2) 0 = base q + el ⟨j, hj'⟩ 2 := by
      simpa using units_getD_set q n el ⟨j, hj'⟩ 2 (by omega)
    have g3 : (units q n el).getD (nBatches q + 4 * j + 3) 0 =
        markWeight q (el ⟨j, hj'⟩ 0 + el ⟨j, hj'⟩ 1 + el ⟨j, hj'⟩ 2) := by
      simpa using units_getD_set q n el ⟨j, hj'⟩ 3 (by omega)
    rw [e, start_succ _ _ (by omega), start_succ _ _ (by omega), start_succ _ _ (by omega),
      start_succ _ _ (by omega), ih (by omega), g0, g1, g2, g3]
    have h0 := hel ⟨j, hj'⟩ 0
    have h1 := hel ⟨j, hj'⟩ 1
    have h2 := hel ⟨j, hj'⟩ 2
    have hw : base q + el ⟨j, hj'⟩ 0 + (base q + el ⟨j, hj'⟩ 1) + (base q + el ⟨j, hj'⟩ 2) +
        markWeight q (el ⟨j, hj'⟩ 0 + el ⟨j, hj'⟩ 1 + el ⟨j, hj'⟩ 2) = setWeight q := by
      unfold markWeight setWeight
      omega
    rw [Nat.succ_mul]
    omega

theorem units_sum (hqn : q ≤ n) (hel : ∀ j t, el j t < 3 * q) :
    (units q n el).sum = ∑ k ∈ range (nBatches q + 1), target (setup q n) (nBatches q) k := by
  have hlen := units_length q n el
  have hsum : (units q n el).sum = start (units q n el) (nBatches q + 4 * n) := by
    rw [start, ← hlen, List.take_length]
  have hbig : start (units q n el) (nBatches q) = ∑ k ∈ range (nBatches q), big q n (k + 1) := by
    have hmap : ∀ M, ((List.range M).map fun k => big q n (k + 1)).sum =
        ∑ k ∈ range M, big q n (k + 1) := by
      intro M
      induction M with
      | zero => rfl
      | succ M ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]
        simp
    rw [start, units, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
      hmap]
  have hslack : ∑ k ∈ range (nBatches q), slack q n (k + 1) = n * setWeight q := by
    have hmid : ∑ u ∈ range (3 * q), slack q n (u + 1 + 1) = ∑ u ∈ range (3 * q), (base q + u) :=
      sum_congr rfl fun u hu => by
        have := mem_range.mp hu
        simp only [slack, nBatches, show u + 1 + 1 ≠ 1 by omega,
          show u + 1 + 1 ≠ 3 * q + 2 by omega, ↓reduceIte]
        omega
    have hS : ∑ u ∈ range (3 * q), u ≤ q * (mark0 q + 9 * q) := by
      have h := sum_le_card_nsmul (range (3 * q)) (fun u => u) (3 * q)
        (fun u hu => (mem_range.mp hu).le)
      rw [card_range, smul_eq_mul] at h
      refine h.trans ?_
      nlinarith
    rw [show nBatches q = 3 * q + 1 + 1 from rfl, sum_range_succ, sum_range_succ', hmid,
      sum_add_distrib, sum_const, card_range, smul_eq_mul]
    simp only [slack, nBatches, ↓reduceIte, show (3 * q + 1 + 1 = 1) = False by simp,
      show 3 * q + 1 + 1 = 3 * q + 2 from rfl]
    unfold coverMarks setWeight
    have hq : q * (3 * base q + 9 * q + mark0 q) = 3 * q * base q + q * (mark0 q + 9 * q) := by
      ring
    have hn : n * (3 * base q + 9 * q + mark0 q) = (n - q) * (3 * base q + 9 * q + mark0 q) +
        q * (3 * base q + 9 * q + mark0 q) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hqn]
    omega
  rw [hsum, start_set hel n le_rfl, hbig, sum_range_succ',
    show target (setup q n) (nBatches q) 0 = 0
    by simp [target], add_zero, ← hslack, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => big_add_slack q n (k + 1) (by omega)
    (by have := mem_range.mp hk; omega)

theorem jobs_length (hel : ∀ j t, el j t < 3 * q) :
    ((units q n el).flatMap block).length = (units q n el).sum :=
  length_flatMap_block _ (units_pos hel)

theorem job_lt (hel : ∀ j t, el j t < 3 * q) (x : Job (gadget q n el)) :
    x.val < (units q n el).sum := by
  have h1 : x.val < ((units q n el).flatMap block).length := x.isLt
  rwa [jobs_length hel] at h1

theorem mem_pairs_iff (hel : ∀ j t, el j t < 3 * q) (x y : ℕ) (hy : y < (units q n el).sum) :
    (x, y) ∈ pairs q n el ↔
      x < y ∧ chainOf q (locate (units q n el) x).1 = chainOf q (locate (units q n el) y).1 := by
  have hlen := units_length q n el
  have hm : nBatches q = 3 * q + 2 := rfl
  have hset (j : ℕ) (hj : j < n) : start (units q n el) (nBatches q + 4 * j) + setWeight q =
      start (units q n el) (nBatches q + 4 * (j + 1)) := by
    rw [start_set hel j hj.le, start_set hel (j + 1) hj, Nat.succ_mul]
    ring
  have hbigs (k : ℕ) (hk : k < nBatches q) :
      start (units q n el) k + big q n (k + 1) = start (units q n el) (k + 1) := by
    rw [start_succ _ _ (by omega), units_getD_big q n el k hk]
  constructor
  · intro h
    simp only [pairs, List.mem_append, List.mem_flatMap, List.mem_range, mem_chainPairs] at h
    rcases h with ⟨k, hk, h1, h2, h3⟩ | ⟨j, hj, h1, h2, h3⟩
    · have hx := locate_between (units q n el) x k (k + 1) (by omega) h1
        (by rw [← hbigs k hk]; omega)
      have hy' := locate_between (units q n el) y k (k + 1) hy (by omega)
        (by rw [← hbigs k hk]; omega)
      refine ⟨h2, ?_⟩
      rw [show (locate (units q n el) x).1 = k by omega,
        show (locate (units q n el) y).1 = k by omega]
    · have hx := locate_between (units q n el) x (nBatches q + 4 * j) (nBatches q + 4 * (j + 1))
        (by omega) h1
        (by rw [← hset j hj]; omega)
      have hy' := locate_between (units q n el) y (nBatches q + 4 * j) (nBatches q + 4 * (j + 1))
        hy (by omega)
        (by rw [← hset j hj]; omega)
      refine ⟨h2, ?_⟩
      unfold chainOf
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
  · rintro ⟨hxy, hc⟩
    obtain ⟨gx1, gx2, gx3⟩ := locate_spec (units q n el) x (by omega)
    obtain ⟨gy1, gy2, gy3⟩ := locate_spec (units q n el) y hy
    have hsx := start_succ (units q n el) _ gx1
    have hsy := start_succ (units q n el) _ gy1
    simp only [pairs, List.mem_append, List.mem_flatMap, List.mem_range, mem_chainPairs]
    unfold chainOf at hc
    by_cases hux : (locate (units q n el) x).1 < nBatches q
    · have huy : (locate (units q n el) y).1 < nBatches q := by
        by_contra h
        rw [ite_eq_left hux, ite_eq_right h] at hc
        omega
      rw [ite_eq_left hux, ite_eq_left huy] at hc
      left
      refine ⟨(locate (units q n el) x).1, hux, by omega, hxy, ?_⟩
      rw [hbigs _ hux]
      rw [hc] at hsx ⊢
      omega
    · have huy : ¬ (locate (units q n el) y).1 < nBatches q := by
        intro h
        rw [ite_eq_right hux, ite_eq_left h] at hc
        omega
      rw [ite_eq_right hux, ite_eq_right huy] at hc
      right
      set j := ((locate (units q n el) x).1 - nBatches q) / 4 with hj
      have hjn : j < n := by omega
      have h1 := start_mono (units q n el)
        (show nBatches q + 4 * j ≤ (locate (units q n el) x).1 by omega)
      have h2 := start_mono (units q n el)
        (show (locate (units q n el) y).1 + 1 ≤ nBatches q + 4 * (j + 1) by omega)
      refine ⟨j, hjn, by omega, hxy, ?_⟩
      rw [hset j hjn]
      omega

theorem prec_iff (hel : ∀ j t, el j t < 3 * q) (x y : Job (gadget q n el)) :
    Prec (gadget q n el) x y ↔
      x.val < y.val ∧
        chainOf q (locate (units q n el) x).1 = chainOf q (locate (units q n el) y).1 := by
  exact mem_pairs_iff hel x y (job_lt hel y)

theorem chainOf_mono {u v : ℕ} (h : u ≤ v) : chainOf q u ≤ chainOf q v := by
  unfold chainOf
  split_ifs <;> omega

theorem pairs_lt (hel : ∀ j t, el j t < 3 * q) (x y : ℕ) (h : (x, y) ∈ pairs q n el) :
    x < y ∧ y < (units q n el).sum := by
  have hlen := units_length q n el
  have hend : (units q n el).sum = start (units q n el) (nBatches q + 4 * n) := by
    rw [start, ← hlen, List.take_length]
  simp only [pairs, List.mem_append, List.mem_flatMap, List.mem_range, mem_chainPairs] at h
  rcases h with ⟨k, hk, h1, h2, h3⟩ | ⟨j, hj, h1, h2, h3⟩
  · have e : start (units q n el) k + big q n (k + 1) = start (units q n el) (k + 1) := by
      rw [start_succ _ _ (by omega), units_getD_big q n el k hk]
    have := start_mono (units q n el) (show k + 1 ≤ nBatches q + 4 * n by omega)
    omega
  · have e := start_set hel j hj.le
    have e' := start_set hel (j + 1) hj
    have := start_mono (units q n el) (show nBatches q + 4 * (j + 1) ≤ nBatches q + 4 * n by omega)
    rw [add_mul, one_mul] at e'
    omega

theorem gadget_wellFormed (hel : ∀ j t, el j t < 3 * q) : WellFormed (gadget q n el) := by
  have hN : (gadget q n el).1.length = (units q n el).sum := jobs_length hel
  -- an immediate predecessor is the previous job
  have himm : ∀ a b : Job (gadget q n el), ImmediatePredecessor (gadget q n el) a b →
      a.val + 1 = b.val := by
    intro a b ⟨hab, hno⟩
    obtain ⟨hlt, hc⟩ := (prec_iff hel a b).mp hab
    by_contra hne
    have hb := job_lt hel b
    let c : Job (gadget q n el) := ⟨a.val + 1, by omega⟩
    have m1 := chainOf_mono (q := q) (locate_mono (units q n el) (job_lt hel c)
      (show a.val ≤ c.val by simp [c]))
    have m2 := chainOf_mono (q := q) (locate_mono (units q n el) hb
      (show c.val ≤ b.val by simp [c]; omega))
    exact hno c ⟨(prec_iff hel a c).mpr ⟨by simp [c], by omega⟩,
      (prec_iff hel c b).mpr ⟨by simp [c]; omega, by omega⟩⟩
  refine ⟨fun p hp => ?_, ?_, fun j a b ha hb => ?_, fun j a b ha hb => ?_⟩
  · have := pairs_lt hel p.1 p.2 hp
    rw [hN]
    omega
  · exact { irrefl := fun a h => by have := ((prec_iff hel a a).mp h).1; omega
            trans := fun a b c h1 h2 => by
              obtain ⟨l1, c1⟩ := (prec_iff hel a b).mp h1
              obtain ⟨l2, c2⟩ := (prec_iff hel b c).mp h2
              exact (prec_iff hel a c).mpr ⟨by omega, c1.trans c2⟩ }
  · exact Fin.ext (by have := himm _ _ ha; have := himm _ _ hb; omega)
  · exact Fin.ext (by have := himm _ _ ha; have := himm _ _ hb; omega)

theorem units_getD_pos (hel : ∀ j t, el j t < 3 * q) (u : ℕ) (hu : u < (units q n el).length) :
    1 ≤ (units q n el).getD u 0 := by
  rw [List.getD_eq_getElem _ _ hu]
  exact units_pos hel _ (List.getElem_mem hu)

theorem proc_eq (hel : ∀ j t, el j t < 3 * q) (x : Job (gadget q n el)) :
    processingTime (gadget q n el) x =
      if (locate (units q n el) x).2 = 0 then (units q n el).getD (locate (units q n el) x).1 0
        else 0 := by
  obtain ⟨h1, h2, h3⟩ := locate_spec _ _ (job_lt hel x)
  have key := getD_flatMap_block _ (units_pos hel) _ _ h1 h2
  rw [h3] at key
  rw [← key]
  have hx : x.val < ((units q n el).flatMap block).length := x.isLt
  change ((units q n el).flatMap block)[x.val]'hx = _
  rw [List.getD_eq_getElem _ _ hx]

/-- The first job of the group of `x`. -/
def headOf (hel : ∀ j t, el j t < 3 * q) (x : Job (gadget q n el)) : Job (gadget q n el) :=
  ⟨start (units q n el) (locate (units q n el) x).1, by
    obtain ⟨h1, h2, h3⟩ := locate_spec _ _ (job_lt hel x)
    have := x.isLt
    omega⟩

theorem locate_headOf (hel : ∀ j t, el j t < 3 * q) (x : Job (gadget q n el)) :
    locate (units q n el) (headOf hel x).val = ((locate (units q n el) x).1, 0) := by
  obtain ⟨h1, h2, h3⟩ := locate_spec _ _ (job_lt hel x)
  have := locate_start (units q n el) _ 0 h1 (by have := units_getD_pos hel _ h1; omega)
  simpa [headOf] using this

theorem card_group (hel : ∀ j t, el j t < 3 * q) (u : ℕ) (h1 : u < (units q n el).length) :
    (univ.filter fun x : Job (gadget q n el) => (locate (units q n el) x.val).1 = u).card =
      (units q n el).getD u 0 := by
  rw [← card_range ((units q n el).getD u 0)]
  refine card_bij (fun x _ => x.val - start (units q n el) u) (fun x hx => ?_)
    (fun x hx y hy hxy => ?_) (fun t ht => ?_)
  · have hx' := (mem_filter.mp hx).2
    obtain ⟨g1, g2, g3⟩ := locate_spec _ _ (job_lt hel x)
    rw [hx'] at g2 g3
    exact mem_range.mpr (by omega)
  · have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    obtain ⟨g1, g2, g3⟩ := locate_spec _ _ (job_lt hel x)
    obtain ⟨k1, k2, k3⟩ := locate_spec _ _ (job_lt hel y)
    rw [hx'] at g3
    rw [hy'] at k3
    exact Fin.ext (by omega)
  · have ht' := mem_range.mp ht
    have hlt : start (units q n el) u + t < (gadget q n el).1.length := by
      have := start_succ (units q n el) _ h1
      have hN : (gadget q n el).1.length = (units q n el).sum := jobs_length hel
      have := start_mono (units q n el) (show u + 1 ≤ (units q n el).length by omega)
      have hend : (units q n el).sum = start (units q n el) (units q n el).length := by
        rw [start, List.take_length]
      omega
    refine ⟨⟨start (units q n el) u + t, hlt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
    simp only
    rw [locate_start _ _ _ h1 ht']

theorem sum_range_four_mul (h : ℕ → ℕ) (N : ℕ) :
    ∑ u ∈ range (4 * N), h u = ∑ j ∈ range N, ∑ i ∈ range 4, h (4 * j + i) := by
  rw [← sum_product (f := fun p : ℕ × ℕ => h (4 * p.1 + p.2))]
  refine sum_nbij' (fun u => (u / 4, u % 4)) (fun p => 4 * p.1 + p.2) (fun u hu => ?_)
    (fun p hp => ?_) (fun u _ => ?_) (fun p hp => ?_) (fun u _ => ?_)
  · have := mem_range.mp hu
    exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
  · obtain ⟨h1, h2⟩ := mem_product.mp hp
    have := mem_range.mp h1
    have := mem_range.mp h2
    exact mem_range.mpr (by omega)
  · change 4 * (u / 4) + u % 4 = u
    omega
  · have := mem_range.mp (mem_product.mp hp).2
    exact Prod.ext (by change (4 * p.1 + p.2) / 4 = p.1; omega)
      (by change (4 * p.1 + p.2) % 4 = p.2; omega)
  · change h u = h (4 * (u / 4) + u % 4)
    congr 1
    omega

/-- The number of jobs in batch `k` when every job of group `u` is put in batch `f u`, split
into the big groups, the element groups and the markers. -/
theorem profile_split (hel : ∀ j t, el j t < 3 * q) (f : ℕ → ℕ) (k : ℕ) :
    (univ.filter fun x : Job (gadget q n el) => f (locate (units q n el) x.val).1 = k).card =
      (∑ k' ∈ Icc 1 (nBatches q) with f (k' - 1) = k, big q n k') +
      (∑ x ∈ univ.filter (fun x : Fin n × Fin 3 => f (nBatches q + 4 * x.1.val + x.2.val) = k),
        (base q + el x.1 x.2)) +
      (∑ j ∈ univ.filter (fun j : Fin n => f (nBatches q + 4 * j.val + 3) = k),
        markWeight q (el j 0 + el j 1 + el j 2)) := by
  have hlen := units_length q n el
  have h1 :
      (univ.filter fun x : Job (gadget q n el) => f (locate (units q n el) x.val).1 = k).card =
      ∑ u ∈ range (units q n el).length, if f u = k then (units q n el).getD u 0 else 0 := by
    rw [card_eq_sum_card_fiberwise (f := fun x : Job (gadget q n el) =>
      (locate (units q n el) x.val).1) (t := range (units q n el).length)
      (fun x _ => mem_range.mpr (locate_spec _ _ (job_lt hel x)).1)]
    refine sum_congr rfl fun u hu => ?_
    rw [filter_filter]
    split_ifs with hf
    · rw [← card_group hel u (mem_range.mp hu)]
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hf, h⟩⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro x _ hx
      exact hf (hx.2 ▸ hx.1)
  rw [h1, hlen, sum_range_add, add_assoc]
  congr 1
  · rw [sum_filter]
    refine sum_nbij' (fun kk => kk + 1) (fun k' => k' - 1) (fun a ha => ?_) (fun b hb => ?_)
      (fun a _ => by simp) (fun b hb => ?_) (fun a ha => ?_)
    · have := mem_range.mp ha
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · obtain ⟨h1, h2⟩ := mem_Icc.mp hb
      exact mem_range.mpr (by omega)
    · obtain ⟨h1, h2⟩ := mem_Icc.mp hb
      show b - 1 + 1 = b
      omega
    · simp only [mem_range] at ha
      simp only [Nat.add_sub_cancel, units_getD_big q n el a ha]
  · simp only [sum_range_four_mul, sum_range_succ, sum_range_zero, zero_add]
    rw [sum_filter, sum_filter, Fintype.sum_prod_type, ← sum_add_distrib,
      ← Fin.sum_univ_eq_sum_range (fun j => _ + _ + _ + _)]
    refine sum_congr rfl fun j _ => ?_
    have g0 := units_getD_set q n el j 0 (by omega)
    have g1 := units_getD_set q n el j 1 (by omega)
    have g2 := units_getD_set q n el j 2 (by omega)
    have g3 := units_getD_set q n el j 3 (by omega)
    simp only [add_zero, List.getD_cons_zero, List.getD_cons_succ] at g0 g1 g2 g3
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero, ← add_assoc, g0, g1, g2, g3]

/-- The head map of the instance: every job points to the first job of its group. -/
def gadgetHeads (hel : ∀ j t, el j t < 3 * q) : HeadMap (gadget q n el) where
  head := headOf hel
  head_head x := by
    apply Fin.ext
    have := locate_headOf hel x
    simp only [headOf] at this ⊢
    rw [this]
  prec_head x hx := by
    obtain ⟨h1, h2, h3⟩ := locate_spec _ _ (job_lt hel x)
    have hne : (headOf hel x).val ≠ x.val := fun h => hx (Fin.ext h)
    refine (prec_iff hel _ _).mpr ⟨?_, by rw [locate_headOf hel x]⟩
    simp only [headOf] at hne ⊢
    omega
  zero x hx := by
    obtain ⟨h1, h2, h3⟩ := locate_spec _ _ (job_lt hel x)
    have hne : (headOf hel x).val ≠ x.val := fun h => hx (Fin.ext h)
    simp only [headOf] at hne
    rw [proc_eq hel, ite_eq_right (by omega)]
  size h hh := by
    have hh' : (headOf hel h).val = h.val := congrArg Fin.val hh
    obtain ⟨h1, h2, h3⟩ := locate_spec _ _ (job_lt hel h)
    simp only [headOf] at hh'
    have ht : (locate (units q n el) h).2 = 0 := by omega
    rw [proc_eq hel, ite_eq_left ht]
    set u := (locate (units q n el) h).1 with hu
    have hpos := units_pos hel
    -- the fiber of `h` is the group `u`
    have hfib : ∀ x : Job (gadget q n el), headOf hel x = h ↔ (locate (units q n el) x).1 = u := by
      intro x
      obtain ⟨g1, g2, g3⟩ := locate_spec _ _ (job_lt hel x)
      constructor
      · intro hx
        have := congrArg Fin.val hx
        simp only [headOf] at this
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · have := start_mono (units q n el) (show (locate (units q n el) x).1 + 1 ≤ u by omega)
          have := start_succ (units q n el) _ g1
          have := units_getD_pos hel _ g1
          omega
        · have := start_mono (units q n el) (show u + 1 ≤ (locate (units q n el) x).1 by omega)
          have := start_succ (units q n el) _ h1
          have := units_getD_pos hel _ h1
          omega
      · intro hx
        apply Fin.ext
        simp only [headOf, hx]
        omega
    rw [show (univ.filter fun x => headOf hel x = h) =
      univ.filter fun x => (locate (units q n el) x.val).1 = u from by
        ext x; simp only [mem_filter, mem_univ, true_and]; exact hfib x]
    exact card_group hel u h1

/-- The first job of group `u`. -/
def jobAt (hel : ∀ j t, el j t < 3 * q) (u : ℕ) (hu : u < (units q n el).length) :
    Job (gadget q n el) :=
  ⟨start (units q n el) u, by
    have := start_succ (units q n el) u hu
    have := units_getD_pos hel u hu
    have := start_mono (units q n el) (show u + 1 ≤ (units q n el).length by omega)
    have hN : (gadget q n el).1.length = (units q n el).sum := jobs_length hel
    have : (units q n el).sum = start (units q n el) (units q n el).length := by
      rw [start, List.take_length]
    omega⟩

theorem locate_jobAt (hel : ∀ j t, el j t < 3 * q) (u : ℕ) (hu : u < (units q n el).length) :
    locate (units q n el) (jobAt hel u hu).val = (u, 0) := by
  have := locate_start (units q n el) u 0 hu (by have := units_getD_pos hel u hu; omega)
  simpa [jobAt] using this

theorem prec_jobAt (hel : ∀ j t, el j t < 3 * q) (j i : ℕ) (hj : j < n) (hi : i < 3) :
    Prec (gadget q n el) (jobAt hel (nBatches q + 4 * j + i) (by rw [units_length]; omega))
      (jobAt hel (nBatches q + 4 * j + i + 1) (by rw [units_length]; omega)) := by
  have hlen := units_length q n el
  refine (prec_iff hel _ _).mpr ⟨?_, ?_⟩
  · simp only [jobAt]
    have := start_succ (units q n el) (nBatches q + 4 * j + i) (by omega)
    have := units_getD_pos hel (nBatches q + 4 * j + i) (by omega)
    omega
  · rw [locate_jobAt, locate_jobAt]
    simp only [chainOf]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    omega

/-- The instance is a yes-instance exactly when the sets have an exact cover. -/
theorem gadget_iff (hqn : q ≤ n) (hel : ∀ j t, el j t < 3 * q)
    (hmono : ∀ j, el j 0 < el j 1 ∧ el j 1 < el j 2) :
    ChainsSerialBatchingCompletionTimeFeasible (gadget q n el) ↔
      ∃ C : Finset (Fin n), ∀ u < 3 * q, ∃! j, j ∈ C ∧ ∃ t, el j t = u := by
  have hlen := units_length q n el
  have hN : Fintype.card (Job (gadget q n el)) =
      ∑ k ∈ range (nBatches q + 1), target (setup q n) (nBatches q) k := by
    rw [Fintype.card_fin, ← units_sum hqn hel]
    exact jobs_length hel
  have hrank : ∀ (β : Job (gadget q n el) → ℕ) (x y : Job (gadget q n el)), β x = β y →
      rank β x = rank β y := fun β x y h => by simp only [rank, h]
  constructor
  · rintro ⟨β, hβ, hcost⟩
    let H := gadgetHeads hel
    obtain ⟨hb1, hb2⟩ := bound_le_cost H β hβ
    obtain ⟨ht1, ht2, -⟩ := targetBound_le (setup q n) (nBatches q) (rank β) (one_le_rank β) hN
    have hK : (gadget q n el).2.2.2 = targetBound (setup q n) (nBatches q) := rfl
    have hs : (gadget q n el).2.2.1 = setup q n := rfl
    rw [hK] at hcost
    rw [hs] at hb1 hb2
    have hwhole := hb2 (by omega)
    have hprof := ht2 (by omega)
    let ρ : ℕ → ℕ := fun u => if h : u < (units q n el).length then rank β (jobAt hel u h) else 0
    have hρ : ∀ x, rank β x = ρ (locate (units q n el) x.val).1 := fun x => by
      have h1 := (locate_spec _ _ (job_lt hel x)).1
      simp only [ρ, dite_eq_left h1]
      exact (hrank β _ _ (hwhole x)).symm
    have hexact : ∀ k, (∑ k' ∈ Icc 1 (nBatches q) with ρ (k' - 1) = k, big q n k') +
        (∑ x ∈ univ.filter (fun x : Fin n × Fin 3 =>
          ρ (nBatches q + 4 * x.1.val + x.2.val) = k), (base q + el x.1 x.2)) +
        (∑ j ∈ univ.filter (fun j : Fin n => ρ (nBatches q + 4 * j.val + 3) = k),
          markWeight q (el j 0 + el j 1 + el j 2)) = target (setup q n) (nBatches q) k := by
      intro k
      rw [← profile_split hel ρ k, ← hprof k]
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and, hρ x]
    have hord : ∀ j : Fin n, ρ (nBatches q + 4 * j.val + (0 : Fin 3).val) ≤
        ρ (nBatches q + 4 * j.val + (1 : Fin 3).val) ∧
        ρ (nBatches q + 4 * j.val + (1 : Fin 3).val) ≤
          ρ (nBatches q + 4 * j.val + (2 : Fin 3).val) ∧
        ρ (nBatches q + 4 * j.val + (2 : Fin 3).val) ≤ ρ (nBatches q + 4 * j.val + 3) := by
      intro j
      have step : ∀ i < 3, ρ (nBatches q + 4 * j.val + i) ≤ ρ (nBatches q + 4 * j.val + i + 1) :=
        fun i hi => by
          simp only [ρ,
            dite_eq_left (show nBatches q + 4 * j.val + i < (units q n el).length by omega),
            dite_eq_left (show nBatches q + 4 * j.val + i + 1 < (units q n el).length by omega)]
          exact (rank_le_iff β _ _).mpr (hβ _ _ (prec_jobAt hel j.val i j.isLt hi))
      exact ⟨by simpa using step 0 (by omega), by simpa using step 1 (by omega),
        by simpa using step 2 (by omega)⟩
    exact cover_of_exact q n hqn el hel hmono (fun k' => ρ (k' - 1))
      (fun j t => ρ (nBatches q + 4 * j.val + t.val)) (fun j => ρ (nBatches q + 4 * j.val + 3))
      hord hexact
  · rintro ⟨C, hC⟩
    obtain ⟨hord, hexact⟩ := exact_of_cover q n el hel hmono C hC
    have hmq : nBatches q = 3 * q + 2 := rfl
    -- the batch of each group
    let ρ : ℕ → ℕ := fun u => if u < nBatches q then u + 1 else
      if h : (u - nBatches q) / 4 < n then
        (if (⟨(u - nBatches q) / 4, h⟩ : Fin n) ∈ C then
          (if h3 : (u - nBatches q) % 4 < 3 then
            el ⟨(u - nBatches q) / 4, h⟩ ⟨(u - nBatches q) % 4, h3⟩ + 2 else nBatches q) else 1)
      else 1
    have el_mono : ∀ (j : Fin n) (t t' : Fin 3), t ≤ t' → el j t ≤ el j t' := by
      intro j t t' h
      obtain ⟨a, b⟩ := hmono j
      fin_cases t <;> fin_cases t' <;> simp at h ⊢ <;> omega
    have hρB : ∀ k < nBatches q, ρ k = k + 1 := fun k hk => by simp only [ρ, ite_eq_left hk]
    have hρE : ∀ (j : Fin n) (t : Fin 3), ρ (nBatches q + 4 * j.val + t.val) =
        if j ∈ C then el j t + 2 else 1 := fun j t => by
      have h1 : (nBatches q + 4 * j.val + t.val - nBatches q) / 4 = j.val := by omega
      have h2 : (nBatches q + 4 * j.val + t.val - nBatches q) % 4 = t.val := by omega
      simp only [ρ, ite_eq_right (show ¬ nBatches q + 4 * j.val + t.val < nBatches q by omega), h1,
        j.isLt, dite_eq_left, h2,
        t.isLt]
    have hρM : ∀ j : Fin n, ρ (nBatches q + 4 * j.val + 3) = if j ∈ C then nBatches q else 1 :=
        fun j => by
      have h1 : (nBatches q + 4 * j.val + 3 - nBatches q) / 4 = j.val := by omega
      have h2 : (nBatches q + 4 * j.val + 3 - nBatches q) % 4 = 3 := by omega
      simp only [ρ, ite_eq_right (show ¬ nBatches q + 4 * j.val + 3 < nBatches q by omega), h1,
        j.isLt, dite_eq_left, h2,
        show ¬ (3 < 3) by omega, dite_false]
    have hρpos : ∀ u, 1 ≤ ρ u ∧ ρ u ≤ nBatches q := fun u => by
      simp only [ρ]
      split_ifs with h1 h2 h3 h4
      all_goals first
        | omega
        | (have := hel ⟨(u - nBatches q) / 4, h2⟩ ⟨(u - nBatches q) % 4, h4⟩; omega)
    let β : Job (gadget q n el) → ℕ := fun x => ρ (locate (units q n el) x.val).1
    have hwhole : ∀ x, β (headOf hel x) = β x := fun x => by
      simp only [β, locate_headOf hel x]
    -- precedence is respected
    have hβ : ∀ x y, Prec (gadget q n el) x y → β x ≤ β y := by
      intro x y hxy
      obtain ⟨hlt, hc⟩ := (prec_iff hel x y).mp hxy
      have hmono' := locate_mono (units q n el) (job_lt hel y) hlt.le
      have hy1 := (locate_spec _ _ (job_lt hel y)).1
      simp only [β]
      set ux := (locate (units q n el) x.val).1
      set uy := (locate (units q n el) y.val).1
      unfold chainOf at hc
      by_cases hux : ux < nBatches q
      · have huy : uy < nBatches q := by
          by_contra h
          rw [ite_eq_left hux, ite_eq_right h] at hc
          omega
        rw [ite_eq_left hux, ite_eq_left huy] at hc
        rw [hc]
      · have huy : ¬ uy < nBatches q := fun h => by
          rw [ite_eq_right hux, ite_eq_left h] at hc
          omega
        rw [ite_eq_right hux, ite_eq_right huy] at hc
        have hj : (ux - nBatches q) / 4 < n := by omega
        simp only [ρ, ite_eq_right hux, ite_eq_right huy, dite_eq_left hj,
          show (uy - nBatches q) / 4 = (ux - nBatches q) / 4 by omega]
        split_ifs with hC1 h3x h3y h3y <;> try omega
        · have hix : (ux - nBatches q) % 4 ≤ (uy - nBatches q) % 4 := by omega
          have := el_mono ⟨(ux - nBatches q) / 4, hj⟩ ⟨(ux - nBatches q) % 4, h3x⟩
            ⟨(uy - nBatches q) % 4, h3y⟩ (Fin.mk_le_mk.mpr hix)
          omega
        · have := hel ⟨(ux - nBatches q) / 4, hj⟩ ⟨(ux - nBatches q) % 4, h3x⟩
          omega
    -- the batches `1, …, nBatches q` are all used, so ranks are batch indices
    have himage : univ.image β = Icc 1 (nBatches q) := by
      ext k
      simp only [mem_image, mem_univ, true_and, mem_Icc]
      constructor
      · rintro ⟨x, rfl⟩
        exact hρpos _
      · rintro ⟨h1, h2⟩
        refine ⟨jobAt hel (k - 1) (by omega), ?_⟩
        simp only [β, locate_jobAt]
        rw [hρB _ (by omega)]
        omega
    have hrankβ : ∀ x, rank β x = β x := fun x => by
      simp only [rank, himage]
      have := hρpos (locate (units q n el) x.val).1
      rw [show (Icc 1 (nBatches q)).filter (fun b => b ≤ β x) = Icc 1 (β x) by
        ext b; simp only [mem_filter, mem_Icc]; constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by simp only [β] at h3 ⊢; omega⟩, h3⟩]
      simp
    have hprof : ∀ k, (univ.filter fun x => rank β x = k).card =
        target (setup q n) (nBatches q) k := by
      intro k
      rw [← hexact k]
      simp only [hrankβ]
      rw [profile_split hel ρ k]
      congr 1
      · congr 1
        · refine sum_congr ?_ fun _ _ => rfl
          ext k'
          simp only [mem_filter, mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            rw [hρB _ (by omega)] at h3
            exact ⟨⟨h1, h2⟩, by omega⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩
            rw [hρB _ (by omega)]
            exact ⟨⟨h1, h2⟩, by omega⟩
        · refine sum_congr ?_ fun _ _ => rfl
          ext x
          simp only [mem_filter, mem_univ, true_and, hρE]
      · refine sum_congr ?_ fun _ _ => rfl
        ext j
        simp only [mem_filter, mem_univ, true_and, hρM]
    refine ⟨β, hβ, ?_⟩
    have hcost := cost_eq_bound (gadgetHeads hel) β hwhole
    rw [hcost]
    exact ((targetBound_le (setup q n) (nBatches q) (rank β) (one_le_rank β) hN).2.2 hprof).le

end Instance

/-! ### From exact-cover instances -/

section Reduction

open ExactCoverBy3Sets

/-- The entries of a three-element list in increasing order. -/
def sorted3 (S : List ℕ) (t : Fin 3) : ℕ :=
  if t = 0 then min (S.getD 0 0) (min (S.getD 1 0) (S.getD 2 0))
  else if t = 1 then S.getD 0 0 + S.getD 1 0 + S.getD 2 0 -
    min (S.getD 0 0) (min (S.getD 1 0) (S.getD 2 0)) -
    max (S.getD 0 0) (max (S.getD 1 0) (S.getD 2 0))
  else max (S.getD 0 0) (max (S.getD 1 0) (S.getD 2 0))

theorem sorted3_spec (S : List ℕ) (hS : S.length = 3) (hnd : S.Nodup) :
    (sorted3 S 0 < sorted3 S 1 ∧ sorted3 S 1 < sorted3 S 2) ∧
      ∀ x, x ∈ S ↔ ∃ t, sorted3 S t = x := by
  rcases S with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, S⟩⟩⟩⟩
  all_goals simp only [List.length_nil, List.length_cons] at hS
  all_goals try omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hab, hac⟩, hbc, -⟩ := hnd
  simp only [sorted3, List.getD_cons_zero, List.getD_cons_succ, Fin.isValue]
  refine ⟨by simp only [ite_true, show (1 : Fin 3) ≠ 0 by decide, ite_false,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]; omega, fun x => ?_⟩
  constructor
  · intro hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rcases (show (x ≤ b ∧ x ≤ c) ∨ (b < x ∧ c < x) ∨ ((b < x ∧ x < c) ∨ (c < x ∧ x < b)) by omega)
        with h | h | h
      · exact ⟨0, by simp; omega⟩
      · exact ⟨2, by simp; omega⟩
      · exact ⟨1, by simp; omega⟩
    · rcases (show (x ≤ a ∧ x ≤ c) ∨ (a < x ∧ c < x) ∨ ((a < x ∧ x < c) ∨ (c < x ∧ x < a)) by omega)
        with h | h | h
      · exact ⟨0, by simp; omega⟩
      · exact ⟨2, by simp; omega⟩
      · exact ⟨1, by simp; omega⟩
    · rcases (show (x ≤ a ∧ x ≤ b) ∨ (a < x ∧ b < x) ∨ ((a < x ∧ x < b) ∨ (b < x ∧ x < a)) by omega)
        with h | h | h
      · exact ⟨0, by simp; omega⟩
      · exact ⟨2, by simp; omega⟩
      · exact ⟨1, by simp; omega⟩
  · rintro ⟨t, rfl⟩
    fin_cases t <;> simp <;> omega

/-- The sorted elements of the sets of an instance. -/
def elOf (i : ExactCoverBy3SetsInstance) (j : Fin i.2.length) (t : Fin 3) : ℕ :=
  sorted3 (i.2.get j) t

theorem elOf_spec (i : ExactCoverBy3SetsInstance) (hw : ExactCoverBy3Sets.WellFormed i) :
    (∀ j t, elOf i j t < 3 * i.1) ∧ (∀ j, elOf i j 0 < elOf i j 1 ∧ elOf i j 1 < elOf i j 2) ∧
      ∀ j x, x ∈ i.2.get j ↔ ∃ t, elOf i j t = x := by
  have h (j : Fin i.2.length) := hw (i.2.get j) (List.get_mem _ _)
  refine ⟨fun j t => ?_, fun j => (sorted3_spec _ (h j).1 (h j).2.1).1,
    fun j => (sorted3_spec _ (h j).1 (h j).2.1).2⟩
  obtain ⟨-, hiff⟩ := sorted3_spec _ (h j).1 (h j).2.1
  exact (h j).2.2 _ ((hiff _).mpr ⟨t, rfl⟩)

/-- An exact cover, as a set of indices, has `q` sets. -/
theorem cover_card (q n : ℕ) (el : Fin n → Fin 3 → ℕ) (hel : ∀ j t, el j t < 3 * q)
    (hmono : ∀ j, el j 0 < el j 1 ∧ el j 1 < el j 2) (C : Finset (Fin n))
    (hC : ∀ u < 3 * q, ∃! j, j ∈ C ∧ ∃ t, el j t = u) : C.card = q := by
  have hinj : ∀ x ∈ C ×ˢ (univ : Finset (Fin 3)), ∀ y ∈ C ×ˢ (univ : Finset (Fin 3)),
      el x.1 x.2 = el y.1 y.2 → x = y := by
    intro x hx y hy hxy
    obtain ⟨j, -, hj⟩ := hC _ (hel x.1 x.2)
    have hfst : x.1 = y.1 :=
      (hj x.1 ⟨(mem_product.mp hx).1, x.2, rfl⟩).trans
        (hj y.1 ⟨(mem_product.mp hy).1, y.2, hxy.symm⟩).symm
    have hxy' : el x.1 x.2 = el x.1 y.2 := by rw [hxy, hfst]
    obtain ⟨a, b⟩ := hmono x.1
    have key : ∀ t t' : Fin 3, el x.1 t = el x.1 t' → t = t' := by
      intro t t' h
      fin_cases t <;> fin_cases t' <;> simp at h ⊢ <;> omega
    exact Prod.ext hfst (key _ _ hxy')
  have himage : (C ×ˢ (univ : Finset (Fin 3))).image (fun x => el x.1 x.2) = range (3 * q) := by
    ext u
    simp only [mem_image, mem_product, mem_univ, and_true, mem_range]
    constructor
    · rintro ⟨x, -, rfl⟩
      exact hel _ _
    · intro hu
      obtain ⟨j, ⟨hj, t, ht⟩, -⟩ := hC u hu
      exact ⟨(j, t), hj, ht⟩
  have := card_image_of_injOn (s := C ×ˢ (univ : Finset (Fin 3))) (f := fun x => el x.1 x.2)
    fun x hx y hy h => hinj x hx y hy h
  rw [himage, card_range, card_product, card_univ, Fintype.card_fin] at this
  omega

/-- For a well-formed instance, an exact cover by a sublist is an exact cover by a set of
indices, and the number of sets is at least `q`. -/
theorem feasible_iff (i : ExactCoverBy3SetsInstance) (hw : ExactCoverBy3Sets.WellFormed i) :
    ExactCoverBy3SetsFeasible i ↔
      i.1 ≤ i.2.length ∧ ∃ C : Finset (Fin i.2.length), ∀ u < 3 * i.1,
        ∃! j, j ∈ C ∧ ∃ t, elOf i j t = u := by
  obtain ⟨hel, hmono, hmem⟩ := elOf_spec i hw
  have hcov : (∃ C : Finset (Fin i.2.length), ∀ u < 3 * i.1,
      ∃! j, j ∈ C ∧ ∃ t, elOf i j t = u) → i.1 ≤ i.2.length := by
    rintro ⟨C, hC⟩
    have := cover_card i.1 i.2.length (elOf i) hel hmono C hC
    have := card_le_univ C
    simp only [Fintype.card_fin] at this
    omega
  suffices h : ExactCoverBy3SetsFeasible i ↔ ∃ C : Finset (Fin i.2.length), ∀ u < 3 * i.1,
      ∃! j, j ∈ C ∧ ∃ t, elOf i j t = u by
    rw [h]
    exact ⟨fun hc => ⟨hcov hc, hc⟩, fun hc => hc.2⟩
  constructor
  · rintro ⟨sub, hsub, hex⟩
    -- the first index of each value of the cover
    let C := univ.filter fun j : Fin i.2.length =>
      i.2.get j ∈ sub ∧ ∀ j' : Fin i.2.length, j' < j → i.2.get j' ≠ i.2.get j
    have hfirst : ∀ s ∈ sub, ∃ j ∈ C, i.2.get j = s := by
      intro s hs
      have hne : (univ.filter fun j : Fin i.2.length => i.2.get j = s).Nonempty := by
        obtain ⟨j, hj⟩ := List.mem_iff_get.mp (hsub.subset hs)
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
      let j := (univ.filter fun j : Fin i.2.length => i.2.get j = s).min' hne
      have hj := (mem_filter.mp (min'_mem _ hne)).2
      refine ⟨j, mem_filter.mpr ⟨mem_univ _, hj ▸ hs, fun j' hj' heq => ?_⟩, hj⟩
      have := min'_le (univ.filter fun j : Fin i.2.length => i.2.get j = s) j'
        (mem_filter.mpr ⟨mem_univ _, heq.trans hj⟩)
      exact absurd hj' (not_lt.mpr this)
    have hCval : ∀ j ∈ C, ∀ j' ∈ C, i.2.get j = i.2.get j' → j = j' := by
      intro j hj j' hj' h
      obtain ⟨-, -, h1⟩ := mem_filter.mp hj
      obtain ⟨-, -, h2⟩ := mem_filter.mp hj'
      rcases lt_trichotomy j j' with hl | he | hl
      · exact absurd h (h2 j hl)
      · exact he
      · exact absurd h.symm (h1 j' hl)
    refine ⟨C, fun u hu => ?_⟩
    obtain ⟨s, ⟨hs, hus⟩, hsu⟩ := hex u hu
    obtain ⟨j, hj, rfl⟩ := hfirst s hs
    refine ⟨j, ⟨hj, (hmem j u).mp hus⟩, fun j' ⟨hj', t, ht⟩ => ?_⟩
    have hj'sub := (mem_filter.mp hj').2.1
    have := hsu (i.2.get j') ⟨hj'sub, (hmem j' u).mpr ⟨t, ht⟩⟩
    exact hCval j' hj' j hj this
  · rintro ⟨C, hC⟩
    refine ⟨((List.finRange i.2.length).filter (· ∈ C)).map i.2.get, ?_, fun u hu => ?_⟩
    · have h := (List.filter_sublist (p := fun j => decide (j ∈ C))
        (l := List.finRange i.2.length)).map i.2.get
      rwa [List.map_get_finRange] at h
    · obtain ⟨j, ⟨hj, t, ht⟩, huniq⟩ := hC u hu
      refine ⟨i.2.get j, ⟨List.mem_map.mpr ⟨j, by simpa using hj, rfl⟩,
        (hmem j u).mpr ⟨t, ht⟩⟩, fun s ⟨hs, hus⟩ => ?_⟩
      obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hs
      obtain ⟨t', ht'⟩ := (hmem j' u).mp hus
      rw [huniq j' ⟨by simpa using hj', t', ht'⟩]

end Reduction

/-! ### Writing the instance in polynomial time -/

section Writer

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
  Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

local notation "Bits" => List Bool

theorem countComp {a : Bits → ℕ} {f : Bits → Bits} (hf : IsPolyTime f) (ha : PolyCount a) :
    PolyCount fun x => a (f x) := hf.comp ha

theorem countSub {a b : Bits → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount fun x => a x - b x := by
  have key : ∀ (A B : ℕ), (List.range A).flatMap (fun i => if decide (B ≤ i) = true then [false]
      else []) = List.replicate (A - B) false := by
    intro A B
    induction A with
    | zero => simp
    | succ A ih =>
      rw [List.range_succ, List.flatMap_append, ih]
      by_cases h : B ≤ A
      · simp [h, Nat.succ_sub h, List.replicate_succ']
      · simp [h, show A + 1 - B = 0 by omega, show A - B = 0 by omega]
  have h := polyFlatMapRange (n := a)
    (f := fun x i => if decide (b x ≤ i) = true then [false] else []) ha
    (polyIte (PolyCount.le (countComp polyAfterFrame hb) (PolyCount.length polyFirstFrame))
      (polyConst [false]) (polyConst []))
  unfold PolyCount
  simpa only [key] using h

theorem countIte {c : Bits → Bool} (hc : IsPolyTime c) {a b : Bits → ℕ} (ha : PolyCount a)
    (hb : PolyCount b) : PolyCount fun x => if c x then a x else b x := by
  unfold PolyCount at *
  have h := polyIte hc ha hb
  convert h using 2 with x
  change List.replicate (if c x then a x else b x) false = _
  split <;> rfl

theorem countSum {N : Bits → ℕ} {g : Bits → ℕ → ℕ} (hN : PolyCount N)
    (hg : PolyCount fun s => g (afterFrame s) (firstFrame s).length) :
    PolyCount fun x => ∑ i ∈ range (N x), g x i := by
  have key : ∀ x, (List.range (N x)).flatMap (fun i => List.replicate (g x i) false) =
      List.replicate (∑ i ∈ range (N x), g x i) false := by
    intro x
    induction N x with
    | zero => simp
    | succ M ih => rw [List.range_succ, List.flatMap_append, ih, sum_range_succ]; simp
  have h := polyFlatMapRange (n := N) (f := fun x i => List.replicate (g x i) false) hN hg
  unfold PolyCount
  simpa only [key] using h

/-- The number `q` of an exact-cover input, clamped by the length of the rest. -/
def qOf (x : Bits) : ℕ := (clampedUnary x).length - 1

/-- The number of sets of an exact-cover input. -/
def nOf (x : Bits) : ℕ := (marks [false] (afterFrame x)).length

/-- Entry `t` of set `j` of an exact-cover input, clamped by three times the input length. -/
def entryOf (x : Bits) (j t : ℕ) : ℕ :=
  (clampedUnary (delimit (frameAt (encodeNat t) (frameAt (encodeNat j) (afterFrame x))) ++
    (x ++ x ++ x))).length - 1

theorem count_qOf : PolyCount qOf :=
  countSub (PolyCount.length Cslib.Complexity.PolynomialEncoding.isPolyTime_clampedUnary)
    (PolyCount.const 1)

theorem count_nOf : PolyCount nOf :=
  PolyCount.length (polyAfterFrame.comp (polyBlocks [] (fun _ => []) (fun _ => [false])))

section Counts

variable {Q N K S M : Bits → ℕ}

theorem countMin {a b : Bits → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount fun x => min (a x) (b x) := by
  have h := countIte (PolyCount.le ha hb) ha hb
  simpa only [decide_eq_true_eq, min_def] using h

theorem countMax {a b : Bits → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount fun x => max (a x) (b x) := by
  have h := countIte (PolyCount.le ha hb) hb ha
  simpa only [decide_eq_true_eq, max_def] using h

theorem count_nBatches (hQ : PolyCount Q) : PolyCount fun x => nBatches (Q x) :=
  ((PolyCount.const 3).mul hQ).add (PolyCount.const 2)

theorem count_base (hQ : PolyCount Q) : PolyCount fun x => base (Q x) :=
  ((PolyCount.const 3).mul hQ).add (PolyCount.const 1)

theorem count_mark0 (hQ : PolyCount Q) : PolyCount fun x => mark0 (Q x) := by
  have h := (((PolyCount.const 9).mul (hQ.mul hQ)).add ((PolyCount.const 4).mul hQ)).add
    (PolyCount.const 1)
  simpa only [mark0, sq] using h

theorem count_setWeight (hQ : PolyCount Q) : PolyCount fun x => setWeight (Q x) :=
  (((PolyCount.const 3).mul (count_base hQ)).add ((PolyCount.const 9).mul hQ)).add
    (count_mark0 hQ)

theorem count_setup (hQ : PolyCount Q) (hN : PolyCount N) : PolyCount fun x => setup (Q x) (N x) :=
  ((hN.add hQ).add (PolyCount.const 1)).mul (count_setWeight hQ)

theorem count_target (hS : PolyCount S) (hM : PolyCount M) (hK : PolyCount K) :
    PolyCount fun x => target (S x) (M x) (K x) := by
  have h := countIte (PolyCount.le (PolyCount.const 1) hK)
    (countIte (PolyCount.le hK hM) (hS.mul (countSub (hM.add (PolyCount.const 1)) hK))
      (PolyCount.const 0)) (PolyCount.const 0)
  convert h using 2 with x
  show target (S x) (M x) (K x) = if decide (1 ≤ K x) = true
    then (if decide (K x ≤ M x) = true then S x * (M x + 1 - K x) else 0) else 0
  unfold target
  by_cases h1 : 1 ≤ K x <;> by_cases h2 : K x ≤ M x <;> simp [h1, h2]

theorem count_coverMarks (hQ : PolyCount Q) : PolyCount fun x => coverMarks (Q x) := by
  have hsum : PolyCount fun x => ∑ u ∈ range (3 * Q x), u :=
    countSum ((PolyCount.const 3).mul hQ) (PolyCount.length polyFirstFrame)
  exact countSub (hQ.mul ((count_mark0 hQ).add ((PolyCount.const 9).mul hQ))) hsum

theorem count_slack (hQ : PolyCount Q) (hN : PolyCount N) (hK : PolyCount K) :
    PolyCount fun x => slack (Q x) (N x) (K x) := by
  unfold slack
  have h := countIte (PolyCount.eq hK (PolyCount.const 1))
    ((countSub hN hQ).mul (count_setWeight hQ))
    (countIte (PolyCount.eq hK (count_nBatches hQ)) (count_coverMarks hQ)
      ((count_base hQ).add (countSub hK (PolyCount.const 2))))
  simpa only [decide_eq_true_eq] using h

theorem count_big (hQ : PolyCount Q) (hN : PolyCount N) (hK : PolyCount K) :
    PolyCount fun x => big (Q x) (N x) (K x) :=
  countSub (count_target (count_setup hQ hN) (count_nBatches hQ) hK) (count_slack hQ hN hK)

theorem count_markWeight (hQ : PolyCount Q) (hS : PolyCount S) :
    PolyCount fun x => markWeight (Q x) (S x) :=
  countSub ((count_mark0 hQ).add ((PolyCount.const 9).mul hQ)) hS

/-- The first job of the big group of batch `k + 1`. -/
def bigStart (q n k : ℕ) : ℕ := ∑ k' ∈ range k, big q n (k' + 1)

theorem count_bigStart (hQ : PolyCount Q) (hN : PolyCount N) (hK : PolyCount K) :
    PolyCount fun x => bigStart (Q x) (N x) (K x) :=
  countSum hK (count_big (countComp polyAfterFrame hQ) (countComp polyAfterFrame hN)
    ((PolyCount.length polyFirstFrame).add (PolyCount.const 1)))

theorem count_targetBound (hS : PolyCount S) (hM : PolyCount M) :
    PolyCount fun x => targetBound (S x) (M x) := by
  have hS' := countComp polyAfterFrame hS
  have hM' := countComp polyAfterFrame hM
  have hi := PolyCount.length polyFirstFrame
  have inner : PolyCount fun s => ∑ k' ∈ range ((firstFrame s).length + 1),
      target (S (afterFrame s)) (M (afterFrame s)) k' :=
    countSum (N := fun s => (firstFrame s).length + 1) (hi.add (PolyCount.const 1))
      (count_target (countComp (a := fun s => S (afterFrame s)) polyAfterFrame hS')
        (countComp (a := fun s => M (afterFrame s)) polyAfterFrame hM')
        (PolyCount.length polyFirstFrame))
  exact countSum (hM.add (PolyCount.const 1))
    ((count_target hS' hM' hi).mul ((hS'.mul hi).add inner))

theorem count_entry {X : Bits → Bits} {J : Bits → ℕ} (hX : IsPolyTime X) (hJ : PolyCount J)
    (t : ℕ) : PolyCount fun x => entryOf (X x) (J x) t := by
  unfold entryOf
  have hf := polyFrameAt (polyConst (encodeNat t))
    (polyFrameAt (hJ.binary) (hX.comp polyAfterFrame))
  have h := (polyAppend (hf.comp polyDelimit) (polyAppend (polyAppend hX hX) hX)).comp
    Cslib.Complexity.PolynomialEncoding.isPolyTime_clampedUnary
  exact countSub (PolyCount.length h) (PolyCount.const 1)

theorem count_sorted3 {a b c : Bits → ℕ} (ha : PolyCount a) (hb : PolyCount b)
    (hc : PolyCount c) (t : Fin 3) : PolyCount fun x => sorted3 [a x, b x, c x] t := by
  have hmin := countMin ha (countMin hb hc)
  have hmax := countMax ha (countMax hb hc)
  unfold sorted3
  fin_cases t
  · simpa using hmin
  · simpa using countSub (countSub ((ha.add hb).add hc) hmin) hmax
  · simpa using hmax

/-- The self-delimited form of the list of `w` jobs of a group of weight `w`. -/
def unitBits (w : ℕ) : Bits :=
  delimit (encodeNat w) ++ (List.replicate (w - 1) (delimit [])).flatten

/-- The self-delimited form of the pair `(a, b)`. -/
def pairBits (a b : ℕ) : Bits := delimit (delimit (encodeNat a) ++ encodeNat b)

/-- The pairs of one chain on the jobs `o, …, o + L - 1`, written out. -/
def chainBits (o L : ℕ) : Bits :=
  (List.range L).flatMap fun b => (List.range b).flatMap fun a => pairBits (o + a) (o + b)

theorem copies_eq (w : ℕ) (u : Bits) :
    (List.range w).flatMap (fun _ => u) = (List.replicate w u).flatten := by
  simp [List.flatMap_def, List.map_const']

theorem poly_unitBits {W : Bits → ℕ} (hW : PolyCount W) : IsPolyTime fun x => unitBits (W x) := by
  have h := polyFlatMapRange (n := fun x => W x - 1) (f := fun _ _ => delimit [])
    (countSub hW (PolyCount.const 1)) (polyConst _)
  simp only [copies_eq] at h
  exact polyAppend (hW.binary.comp polyDelimit) h

theorem poly_pairBits {A B : Bits → ℕ} (hA : PolyCount A) (hB : PolyCount B) :
    IsPolyTime fun x => pairBits (A x) (B x) := by
  have hpack := polyPack hA.binary hB.binary
  exact hpack.comp polyDelimit

theorem poly_chainBits {O L : Bits → ℕ} (hO : PolyCount O) (hL : PolyCount L) :
    IsPolyTime fun x => chainBits (O x) (L x) := by
  have hi := PolyCount.length polyFirstFrame
  have hO1 := countComp polyAfterFrame hO
  have hO2 := countComp polyAfterFrame hO1
  have hi2 := countComp polyAfterFrame hi
  apply polyFlatMapRange hL
  exact polyFlatMapRange hi (poly_pairBits (hO2.add hi) (hO2.add hi2))

end Counts

/-- The sorted entries of set `j` of an exact-cover input. -/
def elIn (x : Bits) (j : ℕ) (t : Fin 3) : ℕ :=
  sorted3 [entryOf x j 0, entryOf x j 1, entryOf x j 2] t

/-- The list of processing times, written out. -/
def jobsBits (x : Bits) : Bits :=
  (List.range (nBatches (qOf x))).flatMap (fun k => unitBits (big (qOf x) (nOf x) (k + 1))) ++
    (List.range (nOf x)).flatMap fun j =>
      unitBits (base (qOf x) + elIn x j 0) ++ unitBits (base (qOf x) + elIn x j 1) ++
        unitBits (base (qOf x) + elIn x j 2) ++
          unitBits (markWeight (qOf x) (elIn x j 0 + elIn x j 1 + elIn x j 2))

/-- The list of precedence pairs, written out. -/
def pairsBits (x : Bits) : Bits :=
  (List.range (nBatches (qOf x))).flatMap
      (fun k => chainBits (bigStart (qOf x) (nOf x) k) (big (qOf x) (nOf x) (k + 1))) ++
    (List.range (nOf x)).flatMap fun j =>
      chainBits (bigStart (qOf x) (nOf x) (nBatches (qOf x)) + j * setWeight (qOf x))
        (setWeight (qOf x))

/-- The instance built from an exact-cover input, written out. -/
def writeGadget (x : Bits) : Bits :=
  delimit (jobsBits x) ++ (delimit (pairsBits x) ++ (delimit (encodeNat (setup (qOf x) (nOf x))) ++
    encodeNat (targetBound (setup (qOf x) (nOf x)) (nBatches (qOf x)))))

theorem poly_writeGadget : IsPolyTime writeGadget := by
  have hq := count_qOf
  have hn := count_nOf
  have hi := PolyCount.length polyFirstFrame
  have hq1 := countComp polyAfterFrame hq
  have hn1 := countComp polyAfterFrame hn
  have hel (t : Fin 3) : PolyCount fun s => elIn (afterFrame s) (firstFrame s).length t :=
    count_sorted3 (count_entry polyAfterFrame hi 0) (count_entry polyAfterFrame hi 1)
      (count_entry polyAfterFrame hi 2) t
  have hjobs : IsPolyTime jobsBits := by
    refine polyAppend (polyFlatMapRange (count_nBatches hq)
      (poly_unitBits (count_big hq1 hn1 (hi.add (PolyCount.const 1))))) ?_
    refine polyFlatMapRange hn ?_
    exact polyAppend (polyAppend (polyAppend (poly_unitBits ((count_base hq1).add (hel 0)))
      (poly_unitBits ((count_base hq1).add (hel 1))))
      (poly_unitBits ((count_base hq1).add (hel 2))))
      (poly_unitBits (count_markWeight hq1 (((hel 0).add (hel 1)).add (hel 2))))
  have hpairs : IsPolyTime pairsBits := by
    refine polyAppend (polyFlatMapRange (count_nBatches hq)
      (poly_chainBits (count_bigStart hq1 hn1 hi) (count_big hq1 hn1 (hi.add (PolyCount.const 1)))))
      ?_
    exact polyFlatMapRange hn (poly_chainBits ((count_bigStart hq1 hn1 (count_nBatches hq1)).add
      (hi.mul (count_setWeight hq1))) (count_setWeight hq1))
  exact polyAppend (hjobs.comp polyDelimit) (polyAppend (hpairs.comp polyDelimit)
    (polyAppend ((count_setup hq hn).binary.comp polyDelimit)
      (count_targetBound (count_setup hq hn) (count_nBatches hq)).binary))

/-- The test that a set is a triple of distinct entries below `c`. -/
def tripleOk (c S : Bits) : Bool :=
  frameCountEq (encodeNat 3) S &&
    (!decide (decodeNat (frameAt (encodeNat 0) S) = decodeNat (frameAt (encodeNat 1) S)) &&
    (!decide (decodeNat (frameAt (encodeNat 0) S) = decodeNat (frameAt (encodeNat 2) S)) &&
    (!decide (decodeNat (frameAt (encodeNat 1) S) = decodeNat (frameAt (encodeNat 2) S)) &&
    (decide (decodeNat (frameAt (encodeNat 0) S) < decodeNat c) &&
    (decide (decodeNat (frameAt (encodeNat 1) S) < decodeNat c) &&
    decide (decodeNat (frameAt (encodeNat 2) S) < decodeNat c))))))

/-- The test that an input is a well-formed exact-cover instance with at least `q` sets. -/
def inputOk (x : Bits) : Bool :=
  (bitDecode (α := ExactCoverBy3Sets.ExactCoverBy3SetsInstance) x).isSome &&
    (allF tripleOk (encodeNat (decodeNat (encodeNat 3) * decodeNat (firstFrame x)))
        (afterFrame x) &&
      !decide (decodeNat (bitEncode (nOf x)) < decodeNat (firstFrame x)))

theorem poly_inputOk : IsPolyTime inputOk := by
  have hid : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime _⟩
  have hdec := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_list polyDecodable_nat)) _ hid
  have hS := polyAfterFrame
  have e (t : ℕ) := polyFrameAt (polyConst (encodeNat t)) hS
  have hneq (a b : ℕ) := polyNotB (polyNatEq (e a) (e b))
  have hlt (a : ℕ) := polyNatLt (e a) polyFirstFrame
  have htriple : IsPolyTime fun s => tripleOk (firstFrame s) (afterFrame s) := by
    unfold tripleOk
    exact MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.and
      (polyFrameCountEq (polyConst _) hS)
      (MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.and (hneq 0 1)
      (MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.and (hneq 0 2)
      (MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.and (hneq 1 2)
      (MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.and (hlt 0)
      (MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.and (hlt 1) (hlt 2))))))
  unfold inputOk
  exact MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.and hdec
    (MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.and
      (polyAllF htriple (polyEncodeMul (polyConst _) polyFirstFrame) polyAfterFrame)
      (polyNotB (polyNatLt count_nOf.binary polyFirstFrame)))

/-! #### The writer on well-formed inputs -/

theorem list_frames {r : Bits} {as : List (List ℕ)}
    (h : bitDecode (α := List (List ℕ)) r = some as) :
    ∃ bs : List Bits, r = (bs.map delimit).flatten ∧ bs.length = as.length := by
  have hc := frameCountEq_decode h (encodeNat as.length)
  rw [decode_encodeNat, decide_eq_true rfl] at hc
  unfold frameCountEq at hc
  split at hc
  · rename_i bs hb
    exact ⟨bs, blocks_decode_sound hb, by simpa [decode_encodeNat] using hc⟩
  · exact absurd hc Bool.false_ne_true

theorem length_frames (bs : List Bits) : bs.length ≤ ((bs.map delimit).flatten).length := by
  rw [List.length_flatten, List.map_map]
  refine le_of_eq_of_le (List.length_map _).symm (List.length_le_sum_of_one_le _ ?_)
  intro i hi
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hi
  simp [length_delimit]

theorem input_parts {x : Bits} {i : ExactCoverBy3Sets.ExactCoverBy3SetsInstance}
    (hx : bitDecode x = some i) :
    ∃ p r, x = delimit p ++ r ∧ decodeNat p = i.1 ∧
      bitDecode (α := List (List ℕ)) r = some i.2 ∧ i.2.length ≤ r.length := by
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
  obtain ⟨bs, hbs, hlen⟩ := list_frames hr
  refine ⟨p, r, rfl, Option.some.inj hp, hr, ?_⟩
  rw [← hlen, hbs]
  exact length_frames bs

theorem nOf_eq {x : Bits} {i : ExactCoverBy3Sets.ExactCoverBy3SetsInstance}
    (hx : bitDecode x = some i) : nOf x = i.2.length := by
  obtain ⟨p, r, rfl, -, hr, -⟩ := input_parts hx
  obtain ⟨bs, hbs, hlen⟩ := list_frames hr
  unfold nOf
  rw [afterFrame_delimit, hbs, marks_frames]
  simp [hlen]

theorem qOf_eq {x : Bits} {i : ExactCoverBy3Sets.ExactCoverBy3SetsInstance}
    (hx : bitDecode x = some i) (hqn : i.1 ≤ i.2.length) : qOf x = i.1 := by
  obtain ⟨p, r, rfl, hp, -, hlen⟩ := input_parts hx
  unfold qOf clampedUnary
  rw [undelimit_delimit]
  simp only [List.length_append, List.length_replicate, List.length_singleton,
    Nat.add_sub_cancel, hp]
  omega

theorem entryOf_eq {x : Bits} {i : ExactCoverBy3Sets.ExactCoverBy3SetsInstance}
    (hx : bitDecode x = some i) (hw : ExactCoverBy3Sets.WellFormed i) (hqn : i.1 ≤ i.2.length)
    (j : ℕ) (hj : j < i.2.length) (t : ℕ) (ht : t < 3) :
    entryOf x j t = (i.2[j]).getD t 0 := by
  obtain ⟨p, r, hxe, hp, hr, hlen⟩ := input_parts hx
  have hS := hw (i.2[j]) (List.getElem_mem hj)
  have h1 := frameAt_decode hr (j := encodeNat j) (by simpa using hj)
  simp only [decode_encodeNat] at h1
  have h2 := frameAt_decode h1 (j := encodeNat t) (by simpa [hS.1] using ht)
  simp only [decode_encodeNat] at h2
  have hval : decodeNat (frameAt (encodeNat t) (frameAt (encodeNat j) r)) = (i.2[j])[t]'(by
      rw [hS.1]; exact ht) := Option.some.inj h2
  have hbound := hS.2.2 _ (List.getElem_mem (by rw [hS.1]; exact ht))
  simp only [entryOf, clampedUnary, undelimit_delimit, hxe, afterFrame_delimit]
  rw [hval]
  simp only [List.length_append, List.length_replicate, List.length_singleton, Nat.add_sub_cancel,
    length_delimit]
  rw [List.getD_eq_getElem _ _ (by rw [hS.1]; exact ht)]
  omega

theorem elIn_eq {x : Bits} {i : ExactCoverBy3Sets.ExactCoverBy3SetsInstance}
    (hx : bitDecode x = some i) (hw : ExactCoverBy3Sets.WellFormed i) (hqn : i.1 ≤ i.2.length)
    (j : Fin i.2.length) (t : Fin 3) : elIn x j t = elOf i j t := by
  unfold elIn elOf sorted3
  rw [entryOf_eq hx hw hqn j j.isLt 0 (by omega), entryOf_eq hx hw hqn j j.isLt 1 (by omega),
    entryOf_eq hx hw hqn j j.isLt 2 (by omega)]
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.get_eq_getElem]

theorem writeGadget_eq {x : Bits} {i : ExactCoverBy3Sets.ExactCoverBy3SetsInstance}
    (hx : bitDecode x = some i) (hw : ExactCoverBy3Sets.WellFormed i) (hqn : i.1 ≤ i.2.length) :
    writeGadget x = bitEncode (gadget i.1 i.2.length (elOf i)) := by
  obtain ⟨hel, hmono, -⟩ := elOf_spec i hw
  have hq := qOf_eq hx hqn
  have hn := nOf_eq hx
  have encList : ∀ L : List ℕ, bitEncode L = L.flatMap fun a => delimit (encodeNat a) := by
    intro L
    change ((L.map encodeNat).map delimit).flatten = _
    simp [List.flatMap_def, Function.comp_def]
  have encPairs : ∀ L : List (ℕ × ℕ), bitEncode L = L.flatMap fun p => pairBits p.1 p.2 := by
    intro L
    change ((L.map bitEncode).map delimit).flatten = _
    simp [List.flatMap_def, Function.comp_def, pairBits]
    rfl
  have hblock : ∀ w, (block w).flatMap (fun a => delimit (encodeNat a)) = unitBits w := by
    intro w
    simp only [block, List.flatMap_cons, unitBits]
    congr 1
    induction w - 1 with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]; rfl
  have hfin : ∀ (F : ℕ → Bits) (G : Fin i.2.length → Bits), (∀ j : Fin i.2.length, G j = F j) →
      (List.finRange i.2.length).flatMap G = (List.range i.2.length).flatMap F := by
    intro F G h
    have hval : (List.finRange i.2.length).map Fin.val = List.range i.2.length :=
      List.ext_getElem (by simp) fun k h1 h2 => by simp
    rw [← hval, List.flatMap_map]
    exact congrArg (List.flatMap · (List.finRange i.2.length)) (funext h)
  have hstart : ∀ k ≤ nBatches i.1,
      start (units i.1 i.2.length (elOf i)) k = bigStart i.1 i.2.length k := by
    intro k hk
    have hmap : ∀ M, ((List.range M).map fun k => big i.1 i.2.length (k + 1)).sum =
        ∑ k ∈ range M, big i.1 i.2.length (k + 1) := by
      intro M
      induction M with
      | zero => rfl
      | succ M ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]
        simp
    rw [start, units, List.take_append_of_le_length (by simpa using hk), bigStart, ← hmap]
    congr 1
    rw [← List.map_take, List.take_range, min_eq_left hk]
  unfold writeGadget
  rw [hq, hn]
  change _ = delimit (bitEncode ((units i.1 i.2.length (elOf i)).flatMap block)) ++
    (delimit (bitEncode (pairs i.1 i.2.length (elOf i))) ++
      (delimit (encodeNat (setup i.1 i.2.length)) ++
      encodeNat (targetBound (setup i.1 i.2.length) (nBatches i.1))))
  congr 3
  · -- the jobs
    rw [encList, List.flatMap_assoc]
    simp only [hblock]
    unfold jobsBits units
    rw [hq, hn, List.flatMap_append, List.flatMap_map, List.flatMap_assoc]
    congr 1
    refine (hfin _ _ fun j => ?_).symm
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, elIn_eq hx hw hqn,
      List.append_assoc]
  · -- the pairs
    rw [encPairs]
    unfold pairsBits pairs
    rw [hq, hn, List.flatMap_append, List.flatMap_assoc, List.flatMap_assoc]
    have hchain : ∀ o L, (chainPairs o L).flatMap (fun p => pairBits p.1 p.2) = chainBits o L := by
      intro o L
      simp only [chainPairs, chainBits, List.flatMap_assoc, List.flatMap_map]
    congr 1
    · refine List.flatMap_congr fun k hk => ?_
      rw [hchain, hstart k (List.mem_range.mp hk).le]
    · refine List.flatMap_congr fun j hj => ?_
      rw [hchain, start_set hel j (List.mem_range.mp hj).le, hstart _ le_rfl]

theorem inputOk_iff (x : Bits) :
    inputOk x = true ↔ ∃ i : ExactCoverBy3Sets.ExactCoverBy3SetsInstance,
    bitDecode x = some i ∧ ExactCoverBy3Sets.WellFormed i ∧ i.1 ≤ i.2.length := by
  cases hx : bitDecode (α := ExactCoverBy3Sets.ExactCoverBy3SetsInstance) x with
  | none => simp [inputOk, hx]
  | some i =>
    obtain ⟨hq, hs⟩ := decode_pair_fields (a := i.1) (b := i.2) hx
    have hqv : decodeNat (firstFrame x) = i.1 := Option.some.inj hq
    have hall : allF tripleOk (encodeNat (decodeNat (encodeNat 3) * decodeNat (firstFrame x)))
        (afterFrame x) =
          i.2.all fun a => decide (a.length = 3 ∧ a.Nodup ∧ ∀ y ∈ a, y < 3 * i.1) := by
      refine allF_decode hs fun b a hba => ?_
      unfold tripleOk
      rw [frameCountEq_decode hba, decode_encodeNat, hqv]
      by_cases hlen : a.length = 3
      · have hv (t : ℕ) (ht : t < 3) : decodeNat (frameAt (encodeNat t) b) = a[t]'(by omega) := by
          have := frameAt_decode hba (j := encodeNat t) (by simpa [hlen] using ht)
          simp only [decode_encodeNat] at this
          exact Option.some.inj this
        rw [hv 0 (by omega), hv 1 (by omega), hv 2 (by omega)]
        rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, a⟩⟩⟩⟩ <;> simp at hlen
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.length_cons,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
          forall_eq_or_imp, forall_eq]
        by_cases h01 : a0 = a1 <;> by_cases h02 : a0 = a2 <;> by_cases h12 : a1 = a2 <;>
          simp [h01, h02, h12]
      · simp [hlen]
    rw [decode_encodeNat, hqv] at hall
    simp only [inputOk, hx, Option.isSome_some, Bool.true_and, hall, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      BinaryNatEncoding.bitEncode_nat, decode_encodeNat, hqv, nOf_eq hx, Option.some.injEq,
      exists_eq_left']
    rfl

/-- The reduction: the gadget of a well-formed input with at least `q` sets, and a fixed
no-instance otherwise. -/
def reduce (x : Bits) : Bits := if inputOk x then writeGadget x else [true]

theorem reduce_correct (x : Bits) :
    ExactCoverBy3Sets.exactCoverBy3SetsDec x =
      chainsSerialBatchingCompletionTimeDec (reduce x) := by
  classical
  by_cases hok : inputOk x = true
  · obtain ⟨i, hx, hw, hqn⟩ := (inputOk_iff x).mp hok
    obtain ⟨hel, hmono, -⟩ := elOf_spec i hw
    rw [reduce, ite_eq_left hok, writeGadget_eq hx hw hqn]
    simp only [ExactCoverBy3Sets.exactCoverBy3SetsDec, hx, chainsSerialBatchingCompletionTimeDec,
      bitDecode_bitEncode, decide_eq_decide]
    rw [feasible_iff i hw, gadget_iff hqn hel hmono]
    exact ⟨fun h => ⟨gadget_wellFormed hel, h.2.2⟩, fun h => ⟨hw, hqn, h.2⟩⟩
  · rw [reduce, ite_eq_right hok]
    have hbad : bitDecode (α := ChainsSerialBatchingCompletionTimeInstance) [true] = none := rfl
    simp only [chainsSerialBatchingCompletionTimeDec, hbad, ExactCoverBy3Sets.exactCoverBy3SetsDec]
    cases hx : bitDecode (α := ExactCoverBy3Sets.ExactCoverBy3SetsInstance) x with
    | none => rfl
    | some i =>
      simp only [decide_eq_false_iff_not, not_and]
      intro hw hf
      exact hok ((inputOk_iff x).mpr ⟨i, hx, hw, ((feasible_iff i hw).mp hf).1⟩)

theorem polyReduce : IsPolyTime reduce :=
  polyIte poly_inputOk poly_writeGadget (polyConst [true])

end Writer

/-- **SAT reduces to SERIAL BATCHING WITH CHAINS TO MINIMIZE TOTAL COMPLETION TIME.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: per Brucker and Knust, *Complexity results for scheduling
problems* (Universität Osnabrück), class "Serial batching problems",
$1|\mathrm{chains}; \text{s-batch}|\sum C_i$ is NP-hard, citing Albers and Brucker (1993). -/
public theorem satDec_polyManyOneRed_chainsSerialBatchingCompletionTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chainsSerialBatchingCompletionTimeDec :=
  Cslib.Complexity.PolyManyOneRed.trans ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets
    ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.ChainsSerialBatchingCompletionTime
