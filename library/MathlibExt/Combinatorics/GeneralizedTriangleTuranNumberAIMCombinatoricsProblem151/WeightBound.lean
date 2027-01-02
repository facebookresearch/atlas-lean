/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.NatFactorial
public import MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151.PartialPacking

/-!
# The weight bound for partial designs

The sum of all links is the weight of the four-faces. This is the derivative when we translate
all weights equally. Subtracting the least weight and inducting on the number of points turns a
bound on this derivative into the sharp bound for blocks, without a choice of maximizer.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted

namespace FiveTriangle

open Finset

variable {α : Type*} [DecidableEq α] {s : Finset α} {D : Finset (Finset α)}

private lemma insert_weight {i : α} (hi : i ∉ s) (x : α → ℝ) (k : ℕ) :
    weight ((insert i s).powersetCard (k + 1)) x = weight (s.powersetCard (k + 1)) x +
      x i * weight (s.powersetCard k) x := by
  have avoid {n : ℕ} {T : Finset α} (ht : T ∈ s.powersetCard n) : i ∉ T :=
    fun h => hi ((mem_powersetCard.mp ht).1 h)
  unfold weight
  rw [powersetCard_succ_insert hi, sum_union, sum_image, mul_sum]
  · congr 1
    exact sum_congr rfl fun T ht => prod_insert (avoid ht)
  · intro T ht U hu e
    simpa [erase_insert (avoid ht), erase_insert (avoid hu)] using
      congrArg (fun V : Finset α => V.erase i) e
  · refine disjoint_left.mpr fun T ht he => ?_
    obtain ⟨U, _, rfl⟩ := mem_image.mp he
    exact avoid ht (mem_insert_self _ _)

private lemma tangent (k : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((k : ℝ) + 1) * v * u ^ k - k * u ^ (k + 1) ≤ v ^ (k + 1) := by
  rcases hu.eq_or_lt with he | hu
  · subst u
    cases k
    · simp
    · simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, sub_zero]
      positivity
  have h := one_add_mul_sub_le_pow (show -1 ≤ v / u by linarith [div_nonneg hv hu.le]) (k + 1)
  rw [div_pow, le_div_iff₀ (by positivity)] at h
  push_cast at h
  rw [pow_succ u, ← mul_assoc, mul_right_comm] at h
  field_simp at h
  convert h using 1
  ring

-- The induction follows the private elementary symmetric sum argument in
-- `MathlibExt.Probability.Sampling.WithoutReplacement`, with Bernoulli's inequality above.
omit [DecidableEq α] in
private lemma mean_bound (s : Finset α) (x : α → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) (n : ℕ) :
    weight (s.powersetCard n) x ≤ s.card.choose n * ((∑ i ∈ s, x i) / s.card) ^ n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    cases n with
    | zero => simp [weight]
    | succ k => simp [weight, powersetCard_eq_empty.mpr (show (∅ : Finset α).card < k + 1 by simp)]
  | @insert i s hi ih =>
    cases n with
    | zero => simp [weight]
    | succ k =>
      have hxi := hx i (mem_insert_self i s)
      have hs : ∀ j ∈ s, 0 ≤ x j := fun j hj => hx j (mem_insert_of_mem hj)
      have hsum := sum_nonneg hs
      let u := (∑ j ∈ s, x j) / (s.card : ℝ)
      let v := (x i + ∑ j ∈ s, x j) / ((s.card : ℝ) + 1)
      have hu : s.card * u = ∑ j ∈ s, x j := by
        by_cases h : s.card = 0
        · simp [card_eq_zero.mp h]
        · have : (s.card : ℝ) ≠ 0 := by exact_mod_cast h
          unfold u
          field_simp
      have hv : ((s.card : ℝ) + 1) * v = x i + ∑ j ∈ s, x j := by
        unfold v
        field_simp
      have h1 : ((s.card : ℝ) + 1) * s.card.choose k =
          ((s.card + 1).choose (k + 1) : ℝ) * (k + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq s.card k
      have h2 : ((s.card + 1).choose (k + 1) : ℝ) =
          (s.card.choose k : ℝ) + s.card.choose (k + 1) := by
        exact_mod_cast Nat.choose_succ_succ s.card k
      rw [insert_weight hi, card_insert_of_notMem hi, sum_insert hi, Nat.cast_add, Nat.cast_one]
      refine (add_le_add (ih hs (k + 1)) (mul_le_mul_of_nonneg_left (ih hs k) hxi)).trans ?_
      calc
        _ = ((s.card + 1).choose (k + 1) : ℝ) *
            (((k : ℝ) + 1) * v * u ^ k - k * u ^ (k + 1)) := by
          change (s.card.choose (k + 1) : ℝ) * u ^ (k + 1) +
            x i * (s.card.choose k * u ^ k) = _
          rw [show x i = ((s.card : ℝ) + 1) * v - s.card * u by linarith]
          linear_combination (v * u ^ k - u ^ (k + 1)) * h1 - u ^ (k + 1) * h2
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (tangent k (u := u) (v := v) (by unfold u; positivity) (by unfold v; positivity))
          (by positivity)

private lemma outside (m : ℕ) (hm : m ≤ 6 ∨ 12 ≤ m) :
    (m.choose 4 : ℝ) ≤ (30 / 11 ^ 4 - 1 / 100000) * m ^ 5 := by
  rcases hm with h | h
  · interval_cases m <;> norm_num [Nat.choose]
  have hf : (m : ℝ) * (m - 1) * (m - 2) * (m - 3) = 24 * m.choose 4 := by
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.descFactorial_eq_factorial_mul_choose m 4)
    norm_num [Nat.descFactorial_succ, Nat.factorial, Nat.cast_sub (show 1 ≤ m by omega),
      Nat.cast_sub (show 2 ≤ m by omega), Nat.cast_sub (show 3 ≤ m by omega)] at e
    linarith
  rw [show (m.choose 4 : ℝ) = (m : ℝ) * (m - 1) * (m - 2) * (m - 3) / 24 by linarith]
  obtain ⟨u, hu, he⟩ := exists_nonneg_add_of_le (show 12 ≤ (m : ℝ) by exact_mod_cast h)
  rw [← he, ← sub_nonneg]
  ring_nf
  positivity

-- For seven to ten points a seven-set count yields a definite number of missing faces.
-- The quartic remaining after bounding their contribution is a sum of two squares
-- (plus a positive multiple of the fourth power of the mean).
private lemma small (m b : ℕ) (hl : 7 ≤ m) (hu : m ≤ 10)
    (hb : b * (m - 5).choose 2 ≤ m.choose 7 * 3) (a r : ℝ) :
    let u := ((m : ℝ) * r - a) / (m - 1 : ℕ)
    ((m - 1).choose 4 : ℝ) * u ^ 4 + a * ((m - 1).choose 3 * u ^ 3) -
      ((m.choose 4 - b * 5 : ℕ) : ℝ) * a ^ 4 ≤ (30 / 11 ^ 4 * m ^ 5 - 1 / 20) * r ^ 4 := by
  dsimp only
  interval_cases m
  · have hloss : (20 : ℝ) ≤ ((Nat.choose 7 4 - b * 5 : ℕ) : ℝ) := by
      exact_mod_cast (show 20 ≤ Nat.choose 7 4 - b * 5 by norm_num [Nat.choose] at *; omega)
    have hl := mul_le_mul_of_nonneg_right hloss (show 0 ≤ a ^ 4 by positivity)
    norm_num [Nat.choose] at hl ⊢
    linarith only [hl,
      sq_nonneg (a ^ 2 - 14 / 347 * a * r - r ^ 2 / 5),
      sq_nonneg (a * r - 60725 / 136473 * r ^ 2), show 0 ≤ r ^ 4 by positivity]
  · have hloss : (30 : ℝ) ≤ ((Nat.choose 8 4 - b * 5 : ℕ) : ℝ) := by
      exact_mod_cast (show 30 ≤ Nat.choose 8 4 - b * 5 by norm_num [Nat.choose] at *; omega)
    have hl := mul_le_mul_of_nonneg_right hloss (show 0 ≤ a ^ 4 by positivity)
    norm_num [Nat.choose] at hl ⊢
    linarith only [hl,
      sq_nonneg (a ^ 2 - 17 / 516 * a * r - r ^ 2 / 5),
      sq_nonneg (a * r - 504132 / 1150267 * r ^ 2), show 0 ≤ r ^ 4 by positivity]
  · have hloss : (36 : ℝ) ≤ ((Nat.choose 9 4 - b * 5 : ℕ) : ℝ) := by
      exact_mod_cast (show 36 ≤ Nat.choose 9 4 - b * 5 by norm_num [Nat.choose] at *; omega)
    have hl := mul_le_mul_of_nonneg_right hloss (show 0 ≤ a ^ 4 by positivity)
    norm_num [Nat.choose] at hl ⊢
    linarith only [hl,
      sq_nonneg (a ^ 2 - 266 / 8213 * a * r - r ^ 2 / 5),
      sq_nonneg (a * r - 35471947 / 76325307 * r ^ 2), show 0 ≤ r ^ 4 by positivity]
  · have hloss : (30 : ℝ) ≤ ((Nat.choose 10 4 - b * 5 : ℕ) : ℝ) := by
      exact_mod_cast (show 30 ≤ Nat.choose 10 4 - b * 5 by norm_num [Nat.choose] at *; omega)
    have hl := mul_le_mul_of_nonneg_right hloss (show 0 ≤ a ^ 4 by positivity)
    norm_num [Nat.choose] at hl ⊢
    linarith only [hl,
      sq_nonneg (a ^ 2 - 49 / 1097 * a * r - r ^ 2 / 5),
      sq_nonneg (a * r - 1297751 / 2334071 * r ^ 2), show 0 ≤ r ^ 4 by positivity]

private lemma min_bound (h : Packing s D) (x : α → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    {i : α} (hi : i ∈ s) (hmin : ∀ j ∈ s, x i ≤ x j) :
    let u := ((∑ j ∈ s, x j) - x i) / (s.card - 1 : ℕ)
    weight (faces D) x ≤ ((s.card - 1).choose 4 : ℝ) * u ^ 4 +
      x i * ((s.card - 1).choose 3 * u ^ 3) -
      ((s.card.choose 4 - D.card * 5 : ℕ) : ℝ) * x i ^ 4 := by
  intro u
  have hxi := hx i hi
  have he : ∀ j ∈ s.erase i, 0 ≤ x j := fun j hj => hx j (mem_erase.mp hj).2
  have h4 := mean_bound (s.erase i) x he 4
  have h3 := mean_bound (s.erase i) x he 3
  rw [card_erase_of_mem hi, sum_erase_eq_sub hi] at h4 h3
  have hsum := add_le_add h4 (mul_le_mul_of_nonneg_left h3 hxi)
  rw [← insert_weight (notMem_erase i s), insert_erase hi] at hsum
  let holes := s.powersetCard 4 \ faces D
  have hholes : holes.card = s.card.choose 4 - D.card * 5 := by
    unfold holes
    rw [card_sdiff_of_subset h.faces_subset, card_powersetCard, h.card_faces]
  have hloss : (holes.card : ℝ) * x i ^ 4 ≤ weight holes x := by
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun T ht => ?_
    obtain ⟨hts, ht4⟩ := mem_powersetCard.mp (mem_sdiff.mp ht).1
    rw [← ht4, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => hxi) fun j hj => hmin j (hts hj)
  have htotal : weight holes x + weight (faces D) x = weight (s.powersetCard 4) x :=
    sum_sdiff h.faces_subset
  rw [hholes] at hloss
  exact le_sub_iff_add_le.mpr ((add_comm _ _).le.trans
    ((add_le_add hloss le_rfl).trans (htotal.le.trans hsum)))

private lemma strict_elsewhere (h : Packing s D) (x : α → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hne : s.card ≠ 11) :
    weight (faces D) x ≤ (5 * (66 - 1 / 10 ^ 150) / 11 ^ 5) * s.card * (∑ i ∈ s, x i) ^ 4 := by
  let r := (∑ i ∈ s, x i) / s.card
  have he : s.card * r = ∑ i ∈ s, x i := by
    by_cases hs : s.card = 0
    · simp [card_eq_zero.mp hs]
    · have : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs
      unfold r
      field_simp
  let c : ℝ := 5 * (66 - 1 / 10 ^ 150) / 11 ^ 5
  change _ ≤ c * s.card * (∑ i ∈ s, x i) ^ 4
  rw [← he, mul_pow, ← mul_assoc,
    show c * (s.card : ℝ) * s.card ^ 4 = c * (s.card : ℝ) ^ 5 by ring]
  by_cases hm : 7 ≤ s.card ∧ s.card ≤ 10
  · obtain ⟨i, hi, hmin⟩ := exists_min_image s x (card_pos.mp (by omega))
    have hq := small s.card D.card hm.1 hm.2 h.sevens (x i) r
    rw [he] at hq
    apply (min_bound h x hx hi hmin).trans
    apply hq.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) s.card)
      (show (s.card : ℝ) ≤ 10 by exact_mod_cast hm.2) 5
    unfold c
    linarith only [hs]
  have hbase : weight (faces D) x ≤ weight (s.powersetCard 4) x := by
    refine sum_le_sum_of_subset_of_nonneg h.faces_subset fun T ht _ => ?_
    exact prod_nonneg fun i hi => hx i ((mem_powersetCard.mp ht).1 hi)
  refine hbase.trans ((mean_bound s x hx 4).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  exact (outside s.card (by omega)).trans
    (mul_le_mul_of_nonneg_right (by unfold c; norm_num) (by positivity))

private lemma Packing.faces_bound (h : Packing s D) (x : α → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    weight (faces D) x ≤ 30 / 11 ^ 4 * s.card * (∑ i ∈ s, x i) ^ 4 := by
  by_cases hs : s.card = 11
  · have hbase : weight (faces D) x ≤ weight (s.powersetCard 4) x := by
      refine sum_le_sum_of_subset_of_nonneg h.faces_subset fun T ht _ => ?_
      exact prod_nonneg fun i hi => hx i ((mem_powersetCard.mp ht).1 hi)
    apply (hbase.trans (mean_bound s x hx 4)).trans
    rw [hs, show Nat.choose 11 4 = 330 by decide]
    norm_num
    ring_nf
    exact le_rfl
  apply (strict_elsewhere h x hx hs).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)

private lemma translate_deriv (h : Packing s D) (x : α → ℝ) (t : ℝ) :
    HasDerivAt (fun u => weight D (fun i => x i - u))
      (-weight (faces D) (fun i => x i - t)) t := by
  unfold weight faces
  rw [sum_biUnion h.disjoint, ← sum_neg_distrib]
  refine HasDerivAt.fun_sum fun B hb => ?_
  have he : B.powersetCard 4 = B.image B.erase := by
    symm
    apply eq_of_subset_of_card_le
    · intro U hu
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
      exact mem_powersetCard.mpr ⟨erase_subset _ _, by rw [card_erase_of_mem hi, (h.1 B hb).2]⟩
    · rw [card_image_of_injOn B.erase_injOn, card_powersetCard, (h.1 B hb).2]
      decide
  rw [he, sum_image B.erase_injOn]
  simpa only [smul_eq_mul, mul_neg, mul_one, sum_neg_distrib] using
    (HasDerivAt.fun_finsetProd (u := B) (f := fun j u => x j - u) (f' := fun _ => (-1 : ℝ))
      (fun j _ => (hasDerivAt_id' t).const_sub (x j)))

private lemma translate_step (h : Packing s D) (x : α → ℝ) {i : α} (hi : i ∈ s)
    (hx : 0 ≤ x i) (c : ℝ)
    (hface : ∀ t ∈ Set.Icc 0 (x i), weight (faces D) (fun j => x j - t) ≤
      5 * c / 11 ^ 5 * s.card * (∑ j ∈ s, (x j - t)) ^ 4) :
    let y := fun j => x j - x i
    let E := D.filter (i ∉ ·)
    Packing (s.erase i) E ∧ (weight D x - c * ((∑ j ∈ s, x j) / 11) ^ 5 ≤
      weight E y - c * ((∑ j ∈ s.erase i, y j) / 11) ^ 5) := by
  let y := fun t j => x j - t
  let F := fun t => weight D (y t) - c * ((∑ j ∈ s, y t j) / 11) ^ 5
  let L := fun t => (5 * c / 11 ^ 5) * s.card * (∑ j ∈ s, y t j) ^ 4 - weight (faces D) (y t)
  have derivF (t : ℝ) : HasDerivAt F (L t) t := by
    have hsum : HasDerivAt (fun u => ∑ j ∈ s, y u j) (-(s.card : ℝ)) t := by
      simpa [y] using (HasDerivAt.fun_sum (u := s) (A := fun j u => x j - u)
        (A' := fun _ => (-1 : ℝ)) (fun j _ => (hasDerivAt_id' t).const_sub (x j)))
    convert (translate_deriv h x t).sub (((hsum.div_const 11).pow 5).const_mul c) using 1
    unfold L y
    norm_num
    ring
  have hmono : MonotoneOn F (Set.Icc 0 (x i)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ => (derivF t).continuousAt.continuousWithinAt)
      (fun t _ => (derivF t).hasDerivWithinAt)
    intro t ht
    exact sub_nonneg.mpr (hface t (interior_subset ht))
  let E := D.filter (i ∉ ·)
  have hp : Packing (s.erase i) E := by
    constructor
    · intro B hb
      obtain ⟨hb, hiB⟩ := mem_filter.mp hb
      exact ⟨subset_erase.mpr ⟨(h.1 B hb).1, hiB⟩, (h.1 B hb).2⟩
    · exact fun B hb C hc => h.2 B (mem_filter.mp hb).1 C (mem_filter.mp hc).1
  have hy : y (x i) i = 0 := sub_self _
  have hw : weight E (y (x i)) = weight D (y (x i)) := by
    apply sum_subset (filter_subset _ _)
    intro B hb he
    exact prod_eq_zero (show i ∈ B by by_contra h'; exact he (mem_filter.mpr ⟨hb, h'⟩)) hy
  refine ⟨hp, ?_⟩
  change _ ≤ weight E (y (x i)) - _
  rw [hw, sum_erase_eq_sub hi, sub_self, sub_zero]
  have hm := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  simpa only [F, y, sub_zero] using hm

omit [DecidableEq α] in
/-- The block weight of a packing on a finite ground set with nonnegative point weights
is at most the balanced eleven-point value for the same total weight. -/
lemma Packing.weight_bound (h : Packing s D) (x : α → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    weight D x ≤ 66 * ((∑ i ∈ s, x i) / 11) ^ 5 := by
  classical
  induction s using Finset.strongInductionOn generalizing D x with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs | hs
    · have hd : D = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro B hb
        have hle := card_le_card (h.1 B hb).1
        simp [hs, (h.1 B hb).2] at hle
      simp [weight, hd, hs]
    obtain ⟨i, hi, hmin⟩ := exists_min_image s x hs
    obtain ⟨hp, hle⟩ := translate_step h x hi (hx i hi) 66 (by
      intro t ht
      rw [show 5 * (66 : ℝ) / 11 ^ 5 = 30 / 11 ^ 4 by norm_num]
      exact h.faces_bound _ fun j hj => sub_nonneg.mpr (ht.2.trans (hmin j hj)))
    have hrec := ih _ (erase_ssubset hi) hp (fun j => x j - x i)
      (fun j hj => sub_nonneg.mpr (hmin j (mem_erase.mp hj).2))
    exact sub_nonpos.mp (hle.trans (sub_nonpos.mpr hrec))

private lemma eleven_gap (a r : ℝ) :
    210 * ((11 * r - a) / 10) ^ 4 + a * (120 * ((11 * r - a) / 10) ^ 3) ≤
      330 * r ^ 4 - (r - a) ^ 2 * r ^ 2 := by
  have he : 0 ≤ (r - a) ^ 2 * (11 * (3 * a - 43 * r) ^ 2 + 1200 * r ^ 2) / 1000 :=
    by positivity
  linarith only [he]

private lemma strict_eleven (h : Packing s D) (x : α → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    {i : α} (hi : i ∈ s) (hmin : ∀ j ∈ s, x i ≤ x j) (hs : s.card = 11)
    (hbad : D.card ≠ 66 ∨ x i < (1 - 1 / 10 ^ 70) * ((∑ j ∈ s, x j) / 11)) :
    weight (faces D) x ≤ (5 * (66 - 1 / 10 ^ 150) / 11 ^ 5) * s.card * (∑ i ∈ s, x i) ^ 4 := by
  let r := (∑ i ∈ s, x i) / 11
  have hr : 0 ≤ r := div_nonneg (sum_nonneg hx) (by norm_num)
  have he : (∑ j ∈ s, x j) = 11 * r := by unfold r; ring
  apply (min_bound h x hx hi hmin).trans
  rw [hs, he]
  norm_num [Nat.choose]
  have he' := eleven_gap (x i) r
  by_cases hlow : x i ≤ (1 - 1 / 10 ^ 70) * r
  · have hsq : (r / 10 ^ 70) ^ 2 ≤ (r - x i) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hlow]) _
    have h0 : 0 ≤ ((330 - D.card * 5 : ℕ) : ℝ) * x i ^ 4 := by positivity
    linarith only [he', h0, mul_le_mul_of_nonneg_right hsq (sq_nonneg r),
      show 0 ≤ r ^ 4 by positivity]
  · have hn : D.card ≠ 66 := hbad.resolve_right (not_lt.mpr (not_le.mp hlow).le)
    have hl := card_le_card h.faces_subset
    rw [h.card_faces, card_powersetCard, hs, show Nat.choose 11 4 = 330 by decide] at hl
    have h1 : (1 : ℝ) ≤ ((330 - D.card * 5 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 330 - D.card * 5 by omega)
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ x i ^ 4 by positivity)
    have h3 := pow_le_pow_left₀ (show 0 ≤ r / 2 by positivity)
      (show r / 2 ≤ x i by linarith only [hlow, hr]) 4
    linarith only [he', h2, h3, mul_nonneg (sq_nonneg (r - x i)) (sq_nonneg r),
      show 0 ≤ r ^ 4 by positivity]

-- The surplus over the weaker coefficient can only increase when a least-weight point
-- is removed from a support that is not already a nearly balanced full design.
section
omit [DecidableEq α]

set_option maxHeartbeats 900000 in
-- Strong induction tracks the polynomial loss and the mass retained after translation.
private lemma extract (h : Packing s D) (x : α → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    {r : ℝ} (hr : 0 < r)
    (hw : (1 / 10 ^ 150 - 1 / 10 ^ 240) * r ^ 5 ≤
      weight D x - (66 - 1 / 10 ^ 150) * ((∑ j ∈ s, x j) / 11) ^ 5) :
    ∃ U ⊆ s, U.card = 11 ∧ ∃ E ⊆ D, Packing U E ∧ E.card = 66 ∧
      ∀ j ∈ U, (1 - 1 / 10 ^ 68) * r ≤ x j := by
  classical
  induction s using Finset.strongInductionOn generalizing D x with
  | _ s ih =>
    let a := (∑ j ∈ s, x j) / 11
    have ha : (1 - 1 / 10 ^ 70) * r ≤ a := by
      have ha0 : 0 ≤ a := div_nonneg (sum_nonneg hx) (by norm_num)
      have hb : weight D x ≤ 66 * a ^ 5 := h.weight_bound x hx
      change _ ≤ weight D x - _ * a ^ 5 at hw
      by_contra! hl
      have hh := pow_le_pow_left₀ ha0 hl.le 5
      linarith only [hb, hw, hh, show 0 < r ^ 5 by positivity]
    have hs : s.Nonempty := by
      by_contra! hs
      simp [a, hs] at ha
      linarith
    obtain ⟨i, hi, hmin⟩ := exists_min_image s x hs
    by_cases hdone : s.card = 11 ∧ D.card = 66 ∧ (1 - 1 / 10 ^ 70) * a ≤ x i
    · refine ⟨s, Subset.rfl, hdone.1, D, Subset.rfl, h, hdone.2.1, fun j hj => ?_⟩
      linarith only [hdone.2.2, ha, hr, hmin j hj]
    obtain ⟨hp, hle⟩ := translate_step h x hi (hx i hi) (66 - 1 / 10 ^ 150) (by
      intro t ht
      have hy (j) (hj : j ∈ s) : 0 ≤ x j - t := sub_nonneg.mpr (ht.2.trans (hmin j hj))
      by_cases heq : s.card = 11
      · apply strict_eleven h _ hy hi (fun j hj => by linarith only [hmin j hj]) heq
        by_cases hd : D.card = 66
        · right
          have hl : x i < (1 - 1 / 10 ^ 70) * a := lt_of_not_ge fun e => hdone ⟨heq, hd, e⟩
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul, heq, Nat.cast_ofNat]
          unfold a at hl
          linarith only [hl, ht.1]
        · exact .inl hd
      · exact strict_elsewhere h _ hy heq)
    obtain ⟨U, hU, hu, E, hE, he, hcard, hmin'⟩ := ih _ (erase_ssubset hi) hp
      (fun j => x j - x i) (fun j hj => sub_nonneg.mpr (hmin j (mem_erase.mp hj).2)) (hw.trans hle)
    exact ⟨U, hU.trans (erase_subset _ _), hu, E, hE.trans (filter_subset _ _), he, hcard,
      fun j hj => (hmin' j hj).trans (sub_le_self _ (hx i hi))⟩

/-- If the total nonnegative point weight is at most `11 * r` for `r > 0` and the block
weight is at least `(66 - 10⁻²⁴⁰) * r ^ 5`, the packing contains 66 blocks on eleven points,
each of weight at least `(1 - 10⁻⁶⁸) * r`. -/
lemma Packing.near_design (h : Packing s D) (x : α → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    {r : ℝ} (hr : 0 < r) (hs : (∑ i ∈ s, x i) ≤ 11 * r)
    (hw : (66 - 1 / 10 ^ 240) * r ^ 5 ≤ weight D x) :
    ∃ U ⊆ s, U.card = 11 ∧ ∃ E ⊆ D, Packing U E ∧ E.card = 66 ∧
      ∀ j ∈ U, (1 - 1 / 10 ^ 68) * r ≤ x j := by
  apply extract h x hx hr
  have he := pow_le_pow_left₀ (show 0 ≤ (∑ i ∈ s, x i) / 11 by
    exact div_nonneg (sum_nonneg hx) (by norm_num))
    (show (∑ i ∈ s, x i) / 11 ≤ r by linarith) 5
  linarith only [hw, he]

end

end FiveTriangle

end MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted
