/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClusters.TruncatedProducts
import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds
import Mathlib.Tactic

/-!
# Dyadic product profile for prime clusters

A slot at scale `j` has weight `2⁻ʲ` and uses primes up to `Y^(2^j)`. On squaring,
an ordinary slot contributes at the smaller of the two scales. At the slot of a prime
shift the two scales contribute independently.
-/

namespace MathlibExt.NumberTheory.PrimeClusters

open Finset

variable {r : ℕ}

/-- Weight of scale `j` for a single slot. -/
@[expose] public noncomputable def scaleWeight (j : Fin r) : ℝ := 1 / (2 : ℝ) ^ j.val

/-- Ordinary mass from the intersection of two nested sets of primes, with `F` giving
the Euler factor for each scale. -/
@[expose] public noncomputable def ordinaryMass (F : Fin r → ℝ) : ℝ :=
  ∑ i, ∑ j, scaleWeight i * scaleWeight j * F (min i j)

/-- Mass at the selected prime shift, with the Euler factors for the two scales separate. -/
@[expose] public noncomputable def selectedMass (F : Fin r → ℝ) : ℝ :=
  ∑ i, ∑ j, scaleWeight i * scaleWeight j * (F i * F j)

private lemma min_weight (i j : Fin r) :
    scaleWeight i * scaleWeight j * 2 ^ (min i j).val ≤
      (3 / 4 : ℝ) ^ i.val * (3 / 4 : ℝ) ^ j.val := by
  let m := (min i j).val
  have hi : m ≤ i.val := Fin.le_def.mp (min_le_left ..)
  have hj : m ≤ j.val := Fin.le_def.mp (min_le_right ..)
  have h : (2:ℝ) ^ m ≤ (3/2:ℝ) ^ i.val * (3/2:ℝ) ^ j.val := by
    calc
      _ ≤ ((3/2:ℝ)*(3/2)) ^ m := by gcongr; norm_num
      _ ≤ _ := by rw [mul_pow]; gcongr <;> norm_num
  calc
    _ ≤ scaleWeight i * scaleWeight j * ((3/2:ℝ) ^ i.val * (3/2:ℝ) ^ j.val) :=
      mul_le_mul_of_nonneg_left h (by unfold scaleWeight; positivity)
    _ = _ := by
      unfold scaleWeight
      rw [mul_mul_mul_comm, one_div_mul_eq_div, one_div_mul_eq_div, ← div_pow, ← div_pow]
      norm_num

private lemma geometric_weight (r : ℕ) :
    ∑ j : Fin r, (3/4:ℝ) ^ j.val ≤ 4 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (3/4:ℝ) ^ j),
    geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
  rw [show (3 / 4 : ℝ) - 1 = -1 / 4 by norm_num]
  linarith [show 0 ≤ (3/4:ℝ) ^ r by positivity]

private lemma min_cost (i : Fin r) :
    ∑ j : Fin r, scaleWeight i * scaleWeight j * ((2:ℝ) ^ (min i j).val) ^ 2 ≤ 4 := by
  let n := i.val
  let g (j : ℕ) := 1 / (2:ℝ)^n * (1 / (2:ℝ)^j) * ((2:ℝ)^min n j) ^ 2
  change ∑ j : Fin r, g j.val ≤ 4
  rw [Fin.sum_univ_eq_sum_range g]
  have he : ∑ j ∈ range r, g j = ∑ j ∈ range n, g j + ∑ j ∈ range (r-n), g (n+j) := by
    rw [← sum_range_add, Nat.add_sub_of_le i.isLt.le]
  rw [he]
  have h1 : ∑ j ∈ range n, g j ≤ 2 := by
    calc
      _ = ∑ j ∈ range n, (2:ℝ)^j / 2^n := by
        refine sum_congr rfl fun j hj ↦ ?_
        unfold g
        rw [min_eq_right (mem_range.mp hj).le]
        field_simp
      _ ≤ 2 := by
        rw [← sum_div, geom_sum_eq (by norm_num : (2:ℝ) ≠ 1), div_le_iff₀ (by positivity)]
        linarith [show 0 < (2:ℝ)^n by positivity]
  have h2 : ∑ j ∈ range (r-n), g (n+j) ≤ 2 := by
    refine le_trans (le_of_eq ?_) (sum_geometric_two_le (r-n))
    refine sum_congr rfl fun j _ ↦ ?_
    unfold g
    rw [min_eq_left (Nat.le_add_right ..), pow_add, div_pow, one_pow]
    field_simp
  linarith

/-- For `r > 0` scales with `0 ≤ z` and `z 2^j ≤ F j ≤ b 2^j`, the ordinary mass is between
`z` and `16 b`, the selected mass is at least `r² z²`, and weighting ordinary terms by
their smaller scale costs at most `4 r b`. -/
public theorem scale_masses (hr : 0 < r) (F : Fin r → ℝ) {z b : ℝ} (hz : 0 ≤ z)
    (hl : ∀ j, z * 2 ^ j.val ≤ F j) (hu : ∀ j, F j ≤ b * 2 ^ j.val) :
    z ≤ ordinaryMass F ∧ ordinaryMass F ≤ 16 * b ∧ (r : ℝ) ^ 2 * z ^ 2 ≤ selectedMass F ∧
      ∑ i, ∑ j, scaleWeight i * scaleWeight j * F (min i j) * 2 ^ (min i j).val ≤
        4 * r * b := by
  let i₀ : Fin r := ⟨0,hr⟩
  have hw (i : Fin r) : 0 ≤ scaleWeight i := by unfold scaleWeight; positivity
  have hf (i : Fin r) : 0 ≤ F i := le_trans (by positivity) (hl i)
  have hb : 0 ≤ b := by simpa [i₀] using (hf i₀).trans (hu i₀)
  have hn (i j : Fin r) := mul_nonneg (mul_nonneg (hw i) (hw j)) (hf (min i j))
  refine ⟨?_,?_,?_,?_⟩
  · have h := single_le_sum (s := univ) (fun i _ ↦ sum_nonneg (s := univ) fun j _ ↦ hn i j)
      (mem_univ i₀)
    refine le_trans ?_ ((single_le_sum (fun j _ ↦ hn i₀ j) (mem_univ i₀)).trans h)
    simpa [scaleWeight,i₀] using hl i₀
  · unfold ordinaryMass
    calc
      _ ≤ ∑ i : Fin r, ∑ j : Fin r, ((3/4:ℝ) ^ i.val * (3/4:ℝ) ^ j.val) * b := by
        refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
        refine le_trans (mul_le_mul_of_nonneg_left (hu _) (mul_nonneg (hw i) (hw j))) ?_
        exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (min_weight i j) hb)
      _ ≤ 16 * b := by
        simp_rw [← sum_mul, ← mul_sum]
        rw [← sum_mul]
        have h := geometric_weight r
        exact mul_le_mul_of_nonneg_right
          (by nlinarith [sum_nonneg (s := univ) fun i (_ : i ∈ (univ : Finset (Fin r))) ↦
            show 0 ≤ (3/4:ℝ)^i.val by positivity]) hb
  · unfold selectedMass
    calc
      _ = ∑ _i : Fin r, ∑ _j : Fin r, z ^ 2 := by simp; ring
      _ ≤ _ := by
        refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
          (mul_le_mul (hl i) (hl j) (by positivity) (hf i)) (mul_nonneg (hw i) (hw j)))
        unfold scaleWeight
        field_simp
  · calc
      _ ≤ ∑ _i : Fin r, 4 * b := by
        refine sum_le_sum fun i _ ↦ le_trans ?_ (mul_le_mul_of_nonneg_right (min_cost i) hb)
        rw [sum_mul]
        refine sum_le_sum fun j _ ↦ ?_
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu _)
          (mul_nonneg (hw i) (hw j))) (by positivity)).trans_eq ?_
        ring
      _ = _ := by simp; ring

private lemma sum_pairs {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    (f : ι → β → β → ℝ) :
    (∑ u : ι → β, ∑ v : ι → β, ∏ i, f i (u i) (v i)) =
      ∏ i, ∑ a, ∑ b, f i a b := by
  have h (u : ι → β) := Fintype.prod_sum (fun i b ↦ f i (u i) b)
  simp_rw [← h]
  exact (Fintype.prod_sum (fun i a ↦ ∑ b, f i a b)).symm

private lemma pair_cost_bound {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    (f g : ι → β → β → ℝ) (c : ι → ℝ) (hf : ∀ i a b, 0 ≤ f i a b)
    (hg : ∀ i a b, 0 ≤ g i a b)
    (h : ∀ i, (∑ a, ∑ b, f i a b * g i a b) ≤ (∑ a, ∑ b, f i a b) * c i) :
    (∑ u : ι → β, ∑ v : ι → β, (∏ i, f i (u i) (v i)) * ∑ i, g i (u i) (v i)) ≤
      (∏ i, ∑ a, ∑ b, f i a b) * ∑ i, c i := by
  have h1 (j : ι) :
      (∑ u : ι → β, ∑ v : ι → β, (∏ i, f i (u i) (v i)) * g j (u j) (v j)) ≤
        (∏ i, ∑ a, ∑ b, f i a b) * c j := by
    let F (i : ι) (a b : β) := f i a b * if j = i then g i a b else 1
    have he (u v : ι → β) : (∏ i, f i (u i) (v i)) * g j (u j) (v j) =
        ∏ i, F i (u i) (v i) := by
      simp only [F, prod_mul_distrib, prod_ite_eq_of_mem _ _ _ (mem_univ j)]
    simp_rw [he]
    rw [sum_pairs, ← prod_ite_eq_of_mem univ j c (mem_univ j), ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ ↦ sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ ?_) ?_
    · exact mul_nonneg (hf i a b) (by split <;> [exact hg i a b; exact zero_le_one])
    intro i _
    by_cases hi : j = i
    · simpa [F,hi] using h i
    simp [F,hi]
  simp_rw [mul_sum]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  exact sum_le_sum fun j _ ↦ h1 j

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product weight of a choice of scale at each slot. -/
@[expose] public noncomputable def profileWeight (u : ι → Fin r) : ℝ := ∏ i, scaleWeight (u i)

/-- Slots active at `p` for the given choice of scales and base `Y`. -/
@[expose] public def activeSlots (Y : ℕ) (u : ι → Fin r) (p : ℕ) : Finset ι :=
  univ.filter fun i ↦ p ≤ Y ^ (2 ^ (u i).val)

/-- Contribution of one pair of scales to the model mass, with their weights included. -/
@[expose] public noncomputable def slotMass (S : Finset ι) (F : Fin r → ℝ)
    (i : ι) (a b : Fin r) : ℝ :=
  scaleWeight a * scaleWeight b * (if i ∈ S then F a * F b else F (min a b))

/-- Logarithmic scale cost of a slot in units of `log Y`. -/
@[expose] public def slotCost (S : Finset ι) (i : ι) (a b : Fin r) : ℝ :=
  if i ∈ S then 2 ^ a.val + 2 ^ b.val else 2 ^ (min a b).val

omit [Fintype ι] in
private lemma slot_sum (S : Finset ι) (F : Fin r → ℝ) (i : ι) :
    ∑ a, ∑ b, slotMass S F i a b = if i ∈ S then selectedMass F else ordinaryMass F := by
  by_cases h : i ∈ S <;> simp [slotMass,selectedMass,ordinaryMass,h]

omit [Fintype ι] in
private lemma slot_nonneg {F : Fin r → ℝ} (hf : ∀ i, 0 ≤ F i)
    (S : Finset ι) (i : ι) (a b : Fin r) : 0 ≤ slotMass S F i a b := by
  unfold slotMass scaleWeight
  split
  · exact mul_nonneg (by positivity) (mul_nonneg (hf a) (hf b))
  exact mul_nonneg (by positivity) (hf _)

/-- The model mass factors into one ordinary mass per unselected slot and one independent
mass per selected slot. -/
public lemma sum_slotMass (S : Finset ι) (F : Fin r → ℝ) :
    (∑ u : ι → Fin r, ∑ v : ι → Fin r, ∏ i, slotMass S F i (u i) (v i)) =
      ∏ i, if i ∈ S then selectedMass F else ordinaryMass F := by
  rw [sum_pairs]
  simp_rw [slot_sum]

/-- Let `F` be nonnegative. Suppose that weighting each summand of `ordinaryMass F` at
scales `a, b` by `2 ^ (min a b).val` gives a sum at most `ordinaryMass F * c`. Then the
mass-weighted total cost of the product profile is at most the product of its slot masses
times the sum of the bounds `2 * 2 ^ r` per slot in `S` and `c` per slot outside `S`. -/
public theorem profile_cost (S : Finset ι) (F : Fin r → ℝ) (hf : ∀ i, 0 ≤ F i) {c : ℝ}
    (hc : ∑ a, ∑ b, scaleWeight a * scaleWeight b * F (min a b) * 2 ^ (min a b).val ≤
      ordinaryMass F * c) :
    (∑ u : ι → Fin r, ∑ v : ι → Fin r, (∏ i, slotMass S F i (u i) (v i)) *
        ∑ i, slotCost S i (u i) (v i)) ≤
      (∏ i, if i ∈ S then selectedMass F else ordinaryMass F) *
        ∑ i, if i ∈ S then (2:ℝ) * 2 ^ r else c := by
  simp_rw [← slot_sum]
  refine pair_cost_bound (slotMass S F) (slotCost S) _ (slot_nonneg hf _)
    (fun _ _ _ ↦ by unfold slotCost; split <;> positivity) ?_
  intro i
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, sum_mul]
    refine sum_le_sum fun a _ ↦ ?_
    rw [sum_mul]
    refine sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (slot_nonneg hf S i a b)
    rw [slotCost, ite_eq_left hi, two_mul]
    exact add_le_add (pow_le_pow_right₀ (by norm_num) a.isLt.le)
      (pow_le_pow_right₀ (by norm_num) b.isLt.le)
  simpa [slotMass,slotCost,hi,ordinaryMass] using hc

private lemma split_rate (p : ℕ) (S A B : Finset ι) (w : ℝ) :
    w * jointRate p S A B = ∑ i, if i ∈ S then
      (if i ∈ A then w / p else 0) + (if i ∈ B then w / p else 0)
    else if i ∈ A ∩ B then w / p else 0 := by
  have h (D : Finset ι) : w * (D.card / (p : ℝ)) = ∑ i, if i ∈ D then w / p else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    ring
  rw [jointRate, mul_add, mul_add, h, h, h, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S <;> simp [hi]

private noncomputable def scaleSum (P : Finset ℕ) (Y : ℕ) (w : ℕ → ℝ) (j : Fin r) : ℝ :=
  ∑ p ∈ P with p ≤ Y ^ (2 ^ j.val), w p / p

private lemma sum_rates (P : Finset ℕ) {Y : ℕ} (hY : 0 < Y) (w : ℕ → ℝ) (S : Finset ι)
    (u v : ι → Fin r) :
    (∑ p ∈ P, w p * jointRate p S (activeSlots Y u p) (activeSlots Y v p)) =
      ∑ i, if i ∈ S then scaleSum P Y w (u i) + scaleSum P Y w (v i)
        else scaleSum P Y w (min (u i) (v i)) := by
  have hm : Monotone (fun j : Fin r ↦ Y ^ (2 ^ j.val)) :=
    fun _ _ h ↦ Nat.pow_le_pow_right hY (Nat.pow_le_pow_right (by decide) (Fin.le_def.mp h))
  simp_rw [split_rate]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  have h := hm.map_min (a := u i) (b := v i)
  rw [Fin.val_min] at h
  by_cases hi : i ∈ S <;>
    simp [hi, activeSlots, scaleSum, sum_filter, sum_add_distrib, h, le_min_iff]

/-- Exponential of the sum of `1 / p` over the members `p` of `P` with `p ≤ Y^(2^j)`. -/
@[expose] public noncomputable def scaleFactor (P : Finset ℕ) (Y : ℕ) (j : Fin r) : ℝ :=
  Real.exp (∑ p ∈ P with p ≤ Y ^ (2 ^ j.val), 1 / (p : ℝ))

private lemma product_rates (P : Finset ℕ) {Y : ℕ} (hY : 0 < Y) (S : Finset ι)
    (u v : ι → Fin r) :
    profileWeight u * profileWeight v *
      Real.exp (∑ p ∈ P, jointRate p S (activeSlots Y u p) (activeSlots Y v p)) =
        ∏ i, slotMass S (scaleFactor P Y) i (u i) (v i) := by
  have h := sum_rates P hY (fun _ ↦ 1) S u v
  simp only [one_mul] at h
  rw [h, Real.exp_sum, profileWeight, profileWeight, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ by
    by_cases hi : i ∈ S <;> simp [hi, slotMass, scaleFactor, scaleSum, Real.exp_add]

private lemma log_rates {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) {Y : ℕ} (hY : 0 < Y)
    (S : Finset ι) (u v : ι → Fin r) :
    (∑ p ∈ P, Real.log p * jointRate p S (activeSlots Y u p) (activeSlots Y v p)) ≤
      8 * Real.log Y * ∑ i, slotCost S i (u i) (v i) := by
  have h (j : Fin r) : scaleSum P Y (fun p ↦ Real.log p) j ≤ 8 * Real.log Y * 2 ^ j.val := by
    have hs : P.filter (fun p ↦ p ≤ Y ^ (2 ^ j.val)) ⊆ Nat.primesLE (Y ^ (2 ^ j.val)) :=
      fun p hp ↦ Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2,hP p (mem_filter.mp hp).1⟩
    unfold scaleSum
    refine (sum_le_sum_of_subset_of_nonneg hs
      (fun p _ _ ↦ div_nonneg (Real.log_natCast_nonneg p) (by positivity))).trans
        ((Nat.sum_primesLE_log_div_le _).trans_eq ?_)
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [sum_rates P hY (fun p ↦ Real.log p), mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · rw [slotCost, ite_eq_left hi, ite_eq_left hi, mul_add]
    exact add_le_add (h _) (h _)
  rw [slotCost, ite_eq_right hi, ite_eq_right hi]
  exact h _

/-- Dyadically weighted sum of mixed moments, with `r` possible scales at each slot. -/
@[expose] public noncomputable def profileMoment (P : Finset ℕ) (R Y r : ℕ) (S : Finset ι) : ℝ :=
  ∑ u : ι → Fin r, ∑ v : ι → Fin r, profileWeight u * profileWeight v *
    truncatedMoment P R S (activeSlots Y u) (activeSlots Y v)

omit [DecidableEq ι] in
/-- The coefficient of every profile is nonnegative. -/
public lemma profileWeight_nonneg (u : ι → Fin r) : 0 ≤ profileWeight u :=
  prod_nonneg fun _ _ ↦ by unfold scaleWeight; positivity

/-- For `k` slots and `r` scales, let `S` select at most one slot. Assume `Y > 0`, `R > 1`,
and that every member of the finite set `P` is a prime in `[8k, R]`. The sum of
`localLoss k p` over `P` must be at most `1/100`. Write `F = scaleFactor P Y`. Assume that
weighting each summand of `ordinaryMass F` at scales `a, b` by the extra factor
`2 ^ (min a b).val` gives a sum at most `ordinaryMass F * c`. Also assume that `64 log Y`
times the sum of the slot cost bounds is at most `log R`, with bound `2 * 2 ^ r` for a
selected slot and `c` otherwise. Then the dyadic moment lies between half and twice the
product of the slot masses, using `selectedMass F` on `S` and `ordinaryMass F` elsewhere. -/
public theorem profileMoment_bounds {P : Finset ℕ} {R Y : ℕ} {S : Finset ι} {c : ℝ}
    (hY : 0 < Y) (hR : 1 < R)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ 8 * Fintype.card ι ≤ p ∧ p ≤ R)
    (hs : S.card ≤ 1) (hd : ∑ p ∈ P, localLoss (Fintype.card ι) p ≤ 1 / 100)
    (hc : ∑ a : Fin r, ∑ b : Fin r, scaleWeight a * scaleWeight b *
      scaleFactor P Y (min a b) * 2 ^ (min a b).val ≤ ordinaryMass (r := r) (scaleFactor P Y) * c)
    (hL : 64 * Real.log Y * (∑ i, if i ∈ S then (2 : ℝ) * 2 ^ r else c) ≤ Real.log R) :
    let F : Fin r → ℝ := scaleFactor P Y
    let M := ∏ i, if i ∈ S then selectedMass F else ordinaryMass F
    profileMoment P R Y r S ≤ 2 * M ∧ M / 2 ≤ profileMoment P R Y r S := by
  let F : Fin r → ℝ := scaleFactor P Y
  let m (u v : ι → Fin r) := ∏ i, slotMass S F i (u i) (v i)
  let g (u v : ι → Fin r) := ∑ i, slotCost S i (u i) (v i)
  let T (u v : ι → Fin r) := profileWeight u * profileWeight v *
    truncatedMoment P R S (activeSlots Y u) (activeSlots Y v)
  let M := ∏ i, if i ∈ S then selectedMass F else ordinaryMass F
  let K := ∑ i, if i ∈ S then (2:ℝ) * 2 ^ r else c
  have hF (i : Fin r) : 0 ≤ F i := (Real.exp_pos _).le
  have hm : ∑ u, ∑ v, m u v = M := sum_slotMass S F
  have hmn (u v : ι → Fin r) : 0 ≤ m u v :=
    prod_nonneg fun _ _ ↦ slot_nonneg hF _ _ _ _
  have hM : 0 ≤ M := by rw [← hm]; exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ hmn _ _
  have hl := Real.log_pos (show (1:ℝ) < R by exact_mod_cast hR)
  have hy := Real.log_natCast_nonneg Y
  have h (u v : ι → Fin r) := truncatedMoment_bounds (activeSlots Y u) (activeSlots Y v)
    hR (fun p hp ↦ ⟨(hP p hp).1.two_le,(hP p hp).2⟩) hs hd
  have hw (u v : ι → Fin r) := mul_nonneg (profileWeight_nonneg u) (profileWeight_nonneg v)
  constructor
  · change (∑ u, ∑ v, T u v) ≤ 2 * M
    rw [← hm, mul_sum]
    refine sum_le_sum fun u _ ↦ ?_
    rw [mul_sum]
    refine sum_le_sum fun v _ ↦ ?_
    unfold T m F
    rw [← product_rates P hY, mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (h u v).1 (hw u v)
  let D := 16 * Real.log Y / Real.log R
  have hD : 0 ≤ D := by unfold D; positivity
  have low (u v : ι → Fin r) : 3 / 4 * m u v - D * (m u v * g u v) ≤ T u v := by
    have hg := log_rates (fun p hp ↦ (hP p hp).1) hY S u v
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h u v).2 (hw u v))
    rw [mul_left_comm (profileWeight u * profileWeight v), product_rates P hY]
    change _ ≤ _ * m u v
    rw [sub_mul]
    apply sub_le_sub_left
    refine le_trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 2))
        hl.le) (hmn u v)) ?_
    unfold D g
    exact le_of_eq (by ring)
  have hcost : ∑ u, ∑ v, m u v * g u v ≤ M * K := profile_cost S F hF hc
  have hdk : D * K ≤ 1 / 4 := by
    rw [show D * K = 64 * Real.log Y * K / Real.log R / 4 by unfold D; ring]
    exact div_le_div_of_nonneg_right ((div_le_one hl).mpr hL) (by norm_num)
  have hsum := sum_le_sum (s := univ) fun u _ ↦ sum_le_sum (s := univ) fun v _ ↦ low u v
  simp only [sum_sub_distrib, ← mul_sum, hm] at hsum
  refine le_trans ?_ hsum
  change M / 2 ≤ 3 / 4 * M - D * _
  linarith only [mul_le_mul_of_nonneg_left hcost hD, mul_le_mul_of_nonneg_left hdk hM]

end MathlibExt.NumberTheory.PrimeClusters
