/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.List.Rotate
import MathlibExt.Combinatorics.Lists.RaneyCycleLemma
import Mathlib.Tactic
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Weighted occupancy profiles

The ballot kernel of length `n` with endpoints `x,y` is at most a constant times
`(6/5)^(x+y) / (n+1)^(3/2)`. At `x = y = 0` its order is exactly `(n+1)^(-3/2)`.
The block estimates concern subsets with prescribed occupancies, listed from the highest
block index down to zero.
-/

noncomputable section

namespace MathlibExt.NumberTheory.DivisorInDyadicInterval

/-! ### Ballot kernels and excursions -/

section

open Finset Real
open scoped Nat

def chains : ℕ → ℕ → Finset (List ℕ)
  | 0, k => if k = 0 then {[]} else ∅
  | n + 1, k => ((range (k + 1)).sigma fun b => chains n (k - b)).image
      fun s => s.1 :: s.2

@[simp] lemma mem_chains {n k : ℕ} {w : List ℕ} :
    w ∈ chains n k ↔ w.length = n ∧ w.sum = k := by
  induction n generalizing k w with
  | zero => cases w <;> cases k <;> simp [chains]
  | succ n ih =>
    cases w with
    | nil => simp [chains]
    | cons b v =>
      simp only [chains, mem_image, Sigma.exists, mem_sigma, mem_range, ih, List.cons.injEq,
        List.length_cons, List.sum_cons, Nat.succ.injEq]
      constructor
      · rintro ⟨i, u, ⟨hi, hl, hs⟩, rfl, rfl⟩; exact ⟨hl, by omega⟩
      · rintro ⟨hl, hs⟩; exact ⟨b, v, ⟨by omega, hl, by omega⟩, rfl, rfl⟩

def mass (w : List ℕ) : ℝ := (w.map fun i => (i.factorial : ℝ)⁻¹).prod

lemma mass_pos (w : List ℕ) : 0 < mass w := by
  induction w with
  | nil => simp [mass]
  | cons a w ih =>
    change 0 < (a.factorial : ℝ)⁻¹ * mass w
    positivity

@[simp] lemma mass_append (v w : List ℕ) : mass (v ++ w) = mass v * mass w := by
  simp [mass]

lemma sum_chains (n k : ℕ) : (∑ w ∈ chains n k, mass w) = (n : ℝ) ^ k / k.factorial := by
  induction n generalizing k with
  | zero => cases k <;> simp [chains, mass]
  | succ n ih =>
    rw [chains, sum_image, sum_sigma, Nat.cast_succ, add_comm (n : ℝ), add_pow, sum_div]
    · refine sum_congr rfl fun b hb => ?_
      have hb' := Nat.le_of_lt_succ (mem_range.mp hb)
      have hc : (k.choose b : ℝ) * b.factorial * (k - b).factorial = k.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hb'
      simp only [mass, List.map_cons, List.prod_cons, ← mul_sum, one_pow, one_mul]
      unfold mass at ih
      rw [ih]
      have h1 : (b.factorial : ℝ) ≠ 0 := by positivity
      have h2 : ((k - b).factorial : ℝ) ≠ 0 := by positivity
      have h3 : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      rw [← hc]; ring
    · rintro ⟨a, v⟩ _ ⟨b, w⟩ _ h
      simp only [List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl

def admissible (x : ℕ) (w : List ℕ) : Prop :=
  ∀ j ≤ w.length, j ≤ x + (w.take j).sum

open scoped Classical in
def bridges (n x y : ℕ) : Finset (List ℕ) :=
  (chains n (n + y - x)).filter fun w => admissible x w ∧ x + w.sum = n + y

@[simp] lemma mem_bridges {n x y : ℕ} {w : List ℕ} :
    w ∈ bridges n x y ↔ w.length = n ∧ x + w.sum = n + y ∧ admissible x w := by
  simp only [bridges, mem_filter, mem_chains]; constructor
  · exact fun ⟨⟨hl, _⟩, ha, he⟩ => ⟨hl, he, ha⟩
  · exact fun ⟨hl, he, ha⟩ => ⟨⟨hl, by omega⟩, ha, he⟩

def kernel (n x y : ℕ) : ℝ := (∑ w ∈ bridges n x y, mass w) / exp 1 ^ n

/-- The factor `(n + 1)^(-3/2)`, the order of the excursion mass in `n` steps. -/
@[expose] public def decay (n : ℕ) : ℝ := 1 / ((n + 1 : ℝ) * √(n + 1))

lemma sum_rotations (n k r : ℕ) (f : List ℕ → ℝ) :
    (∑ w ∈ chains n k, mass w * f (w.rotate r)) = ∑ w ∈ chains n k, mass w * f w := by
  have hi := (List.rotate_injective (α := ℕ) r).injOn (s := ↑(chains n k))
  have he : (chains n k).image (fun w => w.rotate r) = chains n k := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun w hw => ?_) (card_image_of_injOn hi).ge
    simpa only [mem_chains, List.length_rotate, (w.rotate_perm r).sum_eq] using hw
  calc
    _ = ∑ w ∈ (chains n k).image (fun w => w.rotate r), mass w * f w := by
      rw [sum_image hi]
      refine sum_congr rfl fun w _ => ?_
      rw [show mass (w.rotate r) = mass w from ((w.rotate_perm r).map _).prod_eq]
    _ = _ := by rw [he]

lemma score (w : List ℕ) :
    (w.map fun b : ℕ => (b : ℤ) - 1).sum = (w.sum : ℤ) - w.length := by
  simp [sub_eq_add_neg, List.sum_map_add, List.map_const', Nat.cast_list_sum]

lemma good_root (n : ℕ) (w : List ℕ) (hw : w ∈ chains (n + 1) n) :
    ∃! r : ℕ, r ∈ range (n + 1) ∧ ∀ j ≤ n, j ≤ ((w.rotate r).take j).sum := by
  obtain ⟨hl, hs⟩ := mem_chains.mp hw
  let a := w.map fun b : ℕ => (b : ℤ) - 1
  have ha : a.length = n + 1 := by simp [a, hl]
  have hh : a.sum = -1 := by unfold a; rw [score, hs, hl]; omega
  have eq (r : ℕ) : (∀ j < a.length, 0 ≤ ((a.rotate r).take j).sum) ↔
      ∀ j ≤ n, j ≤ ((w.rotate r).take j).sum := by
    rw [ha]; apply forall_congr'; intro j; rw [Nat.lt_succ_iff]
    apply forall_congr'; intro hj
    have hj' : j ≤ (w.rotate r).length := by simp [hl]; omega
    unfold a
    rw [← List.map_rotate, ← List.map_take, score, List.length_take, min_eq_left hj']
    omega
  obtain ⟨r, h, hu⟩ := MetaMathlibExt.raney_cycle_lemma_sum_neg_one_general a hh
  refine ⟨r, ⟨mem_range.mpr (ha ▸ r.isLt), (eq r).mp h⟩, ?_⟩
  rintro t ⟨ht, ht'⟩
  exact congrArg Fin.val (hu ⟨t, by rw [ha]; exact mem_range.mp ht⟩ ((eq t).mpr ht'))

lemma excursion_exact (n : ℕ) : kernel n 0 0 =
    (n + 1 : ℝ) ^ n / n.factorial / (n + 1) / exp 1 ^ n := by
  classical
  let good (w : List ℕ) := ∀ j ≤ n, j ≤ (w.take j).sum
  let f (w : List ℕ) : ℝ := if good w then 1 else 0
  have hg : (∑ w ∈ chains (n + 1) n, mass w * f w) = ∑ w ∈ bridges n 0 0, mass w := by
    simp only [f, mul_ite, mul_one, mul_zero, ← sum_filter]
    symm
    refine sum_bij (fun v _ => v ++ [0]) ?_ ?_ ?_ ?_
    · intro v hv
      obtain ⟨hl, hs, ha⟩ := mem_bridges.mp hv
      refine mem_filter.mpr ⟨mem_chains.mpr ⟨by simp [hl], by simpa using hs⟩, ?_⟩
      intro j hj
      rw [List.take_append_of_le_length (hj.trans hl.ge)]
      simpa using ha j (hj.trans hl.ge)
    · intro v _ w _ h; exact List.append_cancel_right h
    · intro w hw
      obtain ⟨hw, hg⟩ := mem_filter.mp hw
      obtain ⟨hl, hs⟩ := mem_chains.mp hw
      have he := List.sum_take_add_sum_drop w n
      have hn := hg n le_rfl
      have hd : w.drop n = [0] := by
        have hlen : (w.drop n).length = 1 := by simp [hl]
        obtain ⟨a, h⟩ := List.length_eq_one_iff.mp hlen
        rw [h, List.sum_singleton] at he
        rw [h, show a = 0 by omega]
      refine ⟨w.take n, mem_bridges.mpr ⟨by simp [hl], by omega, ?_⟩, ?_⟩
      · intro j hj
        have hj' : j ≤ n := hj.trans (List.length_take_le _ _)
        simpa [List.take_take, min_eq_left hj'] using hg j hj'
      · rw [← hd, List.take_append_drop]
    · intro v _; simp [mass]
  have hr (w : List ℕ) (hw : w ∈ chains (n + 1) n) :
      (∑ r ∈ range (n + 1), mass w * f (w.rotate r)) = mass w := by
    obtain ⟨r, ⟨hr, h⟩, hu⟩ := good_root n w hw
    rw [sum_eq_single_of_mem r hr]
    · have hy : good (w.rotate r) := h
      simp [f, hy]
    · intro t ht hne
      have hn : ¬good (w.rotate t) := fun hh => hne (hu t ⟨ht, hh⟩)
      simp [f, hn]
  have h := sum_congr (s₁ := chains (n + 1) n) rfl hr
  rw [sum_comm, sum_chains, Nat.cast_succ] at h
  simp only [sum_rotations, hg, sum_const, card_range, nsmul_eq_mul, Nat.cast_succ] at h
  unfold kernel
  congr 1
  rw [eq_div_iff (by positivity), mul_comm]; exact h

lemma decay_pos (n : ℕ) : 0 < decay n := by unfold decay; positivity

lemma decay_antitone : Antitone decay := by
  intro n m h
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

lemma kernel_nonneg (n x y : ℕ) : 0 ≤ kernel n x y :=
  div_nonneg (sum_nonneg fun w _ => (mass_pos w).le) (by positivity)

lemma excursion_stirling (n : ℕ) : kernel n 0 0 =
    exp 1 / (√2 * Stirling.stirlingSeq (n + 1)) * decay n := by
  rw [excursion_exact, Stirling.stirlingSeq, decay, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_pow, pow_succ, pow_succ (exp 1)]
  field_simp

lemma kernel_lower (n : ℕ) : decay n ≤ kernel n 0 0 := by
  rw [excursion_stirling, ← one_mul (decay n)]
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le n)
  change Stirling.stirlingSeq (n + 1) ≤ Stirling.stirlingSeq 1 at h
  rw [Stirling.stirlingSeq_one, le_div_iff₀ (by positivity), mul_comm] at h
  have hp := Stirling.stirlingSeq'_pos n
  have h1 := (one_le_div (by positivity : 0 < √2 * Stirling.stirlingSeq (n + 1))).mpr h
  simpa only [mul_one, one_mul] using mul_le_mul_of_nonneg_right h1 (decay_pos n).le

lemma kernel_upper (n : ℕ) : kernel n 0 0 ≤ exp 1 / (√2 * √π) * decay n := by
  rw [excursion_stirling]
  apply mul_le_mul_of_nonneg_right _ (decay_pos n).le
  apply div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
  exact mul_le_mul_of_nonneg_left (Stirling.sqrt_pi_le_stirlingSeq (Nat.succ_ne_zero n))
    (by positivity)

lemma bridge_append {n m x y z : ℕ} {v w : List ℕ} (hv : v ∈ bridges n x y)
    (hw : w ∈ bridges m y z) : v ++ w ∈ bridges (n + m) x z := by
  obtain ⟨hv, ev, av⟩ := mem_bridges.mp hv
  obtain ⟨hw, ew, aw⟩ := mem_bridges.mp hw
  refine mem_bridges.mpr ⟨by simp [hv, hw], by rw [List.sum_append]; omega, ?_⟩
  intro j hj
  rw [List.length_append] at hj
  by_cases h : j ≤ v.length
  · rw [List.take_append_of_le_length h]; exact av j h
  · rw [List.take_append, List.take_of_length_le (le_of_not_ge h), List.sum_append]
    have := aw (j - v.length) (by omega)
    omega

lemma kernel_mul_le (n m x y z : ℕ) :
    kernel n x y * kernel m y z ≤ kernel (n + m) x z := by
  unfold kernel
  rw [div_mul_div_comm, pow_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sum_mul_sum, ← sum_product' ]
  refine sum_le_sum_of_injOn (fun p => p.1 ++ p.2) ?_ (image_subset_iff.mpr ?_) ?_
    (fun w _ _ => (mass_pos w).le)
  · rintro ⟨v, w⟩ h ⟨v', w'⟩ h' he
    have hv := (mem_bridges.mp (mem_product.mp h).1).1
    have hv' := (mem_bridges.mp (mem_product.mp h').1).1
    exact Prod.ext (List.append_inj he (hv.trans hv'.symm)).1
      (List.append_inj he (hv.trans hv'.symm)).2
  · intro p hp
    exact bridge_append (mem_product.mp hp).1 (mem_product.mp hp).2
  · intro p _; simp

lemma exists_good_rotation (w : List ℕ) (x y : ℕ)
    (he : x + w.sum = w.length + y) :
    ∃ r ∈ range (w.length + 1), admissible x (w.rotate r) := by
  obtain ⟨r, hr, hmin⟩ := exists_min_image (range (w.length + 1))
    (fun j => ((w.take j).sum : ℤ) - j) (nonempty_range_iff.mpr (by omega))
  refine ⟨r, hr, ?_⟩
  have hr' := Nat.le_of_lt_succ (mem_range.mp hr)
  intro j hj
  rw [List.length_rotate] at hj
  rw [List.rotate_eq_drop_append_take hr']
  by_cases hs : j ≤ w.length - r
  · rw [List.take_append_of_le_length (by simpa using hs : j ≤ (w.drop r).length)]
    have ht := hmin (r + j) (mem_range.mpr (by omega))
    rw [List.take_add, List.sum_append] at ht
    omega
  · rw [List.take_append, List.take_of_length_le (by rw [List.length_drop]; omega),
      List.sum_append, List.length_drop, List.take_take, min_eq_left (by omega)]
    have ht := hmin (j - (w.length - r)) (mem_range.mpr (by omega))
    have := List.sum_take_add_sum_drop w r
    omega

lemma rotation_lower (m k x y : ℕ) (he : x + k = m + y) :
    (m : ℝ) ^ k / k.factorial / exp 1 ^ m ≤ (m + 1 : ℝ) * kernel m x y := by
  classical
  let f (w : List ℕ) : ℝ := if admissible x w then 1 else 0
  have hg : (∑ w ∈ chains m k, mass w * f w) = ∑ w ∈ bridges m x y, mass w := by
    simp only [f, mul_ite, mul_one, mul_zero, ← sum_filter]
    congr 1; ext w
    simp only [mem_filter, mem_chains, mem_bridges]
    constructor
    · rintro ⟨⟨hl, hs⟩, ha⟩; exact ⟨hl, by omega, ha⟩
    · rintro ⟨hl, hs, ha⟩; exact ⟨⟨hl, by omega⟩, ha⟩
  have h : (∑ w ∈ chains m k, mass w) ≤
      ∑ w ∈ chains m k, ∑ r ∈ range (m + 1), mass w * f (w.rotate r) := by
    refine sum_le_sum fun w hw => ?_
    obtain ⟨hl, hs⟩ := mem_chains.mp hw
    obtain ⟨r, hr, ha⟩ := exists_good_rotation w x y (by omega)
    rw [hl] at hr
    calc mass w = mass w * f (w.rotate r) := by simp [f, ha]
      _ ≤ _ := single_le_sum (f := fun r => mass w * f (w.rotate r)) (fun i _ =>
        mul_nonneg (mass_pos w).le (by unfold f; split <;> norm_num)) hr
  rw [sum_chains, sum_comm] at h
  simp only [sum_rotations, hg, sum_const, card_range, nsmul_eq_mul, Nat.cast_succ] at h
  rw [kernel, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (by positivity)

lemma shift_add (m i : ℕ) (hm : 1 ≤ m) (hi : 10 * i ≤ m) :
    (9 / 10 : ℝ) ^ i * ((m : ℝ) ^ m / m.factorial) ≤ (m : ℝ) ^ (m + i) / (m + i).factorial := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mul_right_comm, Nat.add_succ, Nat.factorial_succ, pow_succ (m : ℝ)]
    refine (mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num : (0:ℝ) ≤ 9/10)).trans ?_
    have h : (9 / 10 : ℝ) * ((m + i + 1 : ℕ) : ℝ) ≤ m := by
      have : 10 * ((i : ℝ) + 1) ≤ m := by exact_mod_cast hi
      push_cast; linarith
    rw [Nat.cast_mul, mul_comm (↑(m + i + 1) : ℝ), ← div_mul_div_comm]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr h) (by positivity)

lemma shift_sub (m i : ℕ) (hm : 1 ≤ m) (hi : 10 * i ≤ m) :
    (9 / 10 : ℝ) ^ i * ((m : ℝ) ^ m / m.factorial) ≤ (m : ℝ) ^ (m - i) / (m - i).factorial := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mul_right_comm]
    refine (mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num : (0:ℝ) ≤ 9/10)).trans ?_
    let j := m - (i + 1)
    have hj : m - i = j + 1 := by unfold j; omega
    have h : (m : ℝ) * (9 / 10) ≤ ((j + 1 : ℕ) : ℝ) := by
      have : 9 * (m : ℝ) ≤ 10 * ((j + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 9 * m ≤ 10 * (j + 1) by omega)
      linarith
    rw [hj, pow_succ, Nat.factorial_succ, Nat.cast_mul, mul_comm (↑(j + 1) : ℝ),
      ← div_mul_div_comm, mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_mul_eq_mul_div]; exact (div_le_one (by positivity)).mpr h

lemma padding_cost (x : ℕ) :
    1 ≤ 90000 * (6 / 5 : ℝ) ^ x * ((9 / 10 : ℝ) ^ x * decay (10 * x)) := by
  have aux : 1 + (x : ℝ) / 30 ≤ (31 / 30 : ℝ) ^ x := by
    induction x with
    | zero => norm_num
    | succ x ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) x]
  have h1 : (10 * x + 1 : ℝ) ≤ 300 * (31 / 30 : ℝ) ^ x := by linarith
  have h2 : √(10 * x + 1 : ℝ) ≤ (10 * x + 1 : ℝ) := by
    rw [Real.sqrt_le_iff]; constructor
    · positivity
    · nlinarith [Nat.cast_nonneg (α := ℝ) x]
  unfold decay
  push_cast
  rw [← mul_assoc, mul_assoc (90000 : ℝ), ← mul_pow, ← div_eq_mul_one_div,
    le_div_iff₀ (by positivity), one_mul]
  calc (10 * x + 1 : ℝ) * √(10 * x + 1) ≤ (300 * (31 / 30 : ℝ) ^ x) ^ 2 := by
         rw [sq]; exact mul_le_mul h1 (h2.trans h1) (by positivity) (by positivity)
    _ = 90000 * ((31 / 30 : ℝ) ^ 2) ^ x := by rw [mul_pow, pow_right_comm]; norm_num
    _ ≤ _ := by gcongr; norm_num

lemma centre (n : ℕ) :
    (n + 1 : ℝ) ^ (n + 1) / (n + 1).factorial / exp 1 ^ (n + 1) =
      (n + 1 : ℝ) / exp 1 * kernel n 0 0 := by
  rw [excursion_exact, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ, pow_succ]
  field_simp

lemma padding (i x y : ℕ) (hi : x = 0 ∧ y = i ∨ x = i ∧ y = 0) :
    1 ≤ 180000 * exp 1 * (6 / 5 : ℝ) ^ i * kernel (10 * i + 1) x y := by
  let n := 10 * i
  let m := n + 1
  let k := m + y - x
  have hx : x + k = m + y := by unfold k m n; omega
  have hm : 1 ≤ m := Nat.succ_pos _
  have ht : 10 * i ≤ m := by unfold m n; omega
  have hs : (9 / 10 : ℝ) ^ i * ((m : ℝ) ^ m / m.factorial) ≤ (m : ℝ) ^ k / k.factorial := by
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact shift_add m _ hm ht
    · exact shift_sub m _ hm ht
  have hh := (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ exp 1 ^ m)).trans
    (rotation_lower m k x y hx)
  rw [mul_div_assoc, show (m : ℝ) = n + 1 by simp [m], centre] at hh
  have hu : (9 / 10 : ℝ) ^ i * decay n ≤ 2 * exp 1 * kernel m x y := by
    have hp := kernel_nonneg m x y
    apply le_of_mul_le_mul_right _ (by positivity : 0 < ((n : ℝ) + 1) / exp 1)
    calc _ ≤ (9 / 10 : ℝ) ^ i * ((n + 1 : ℝ) / exp 1 * kernel n 0 0) := by
           rw [mul_assoc, mul_comm (decay n)]
           exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (kernel_lower n)
             (by positivity)) (by positivity)
      _ ≤ _ := hh.trans (by
        field_simp
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp])
  refine (padding_cost i).trans ?_
  convert mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 90000 * (6 / 5 : ℝ) ^ i) using 1
  ring

lemma kernel_bound : ∃ C : ℝ, 0 < C ∧ ∀ n x y : ℕ,
    kernel n x y ≤ C * (6 / 5 : ℝ) ^ (x + y) * decay n := by
  let A := 180000 * exp 1
  let B := exp 1 / (√2 * √π)
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  refine ⟨A * A * B, by positivity, ?_⟩
  intro n x y
  let l := 10 * x + 1
  let r := 10 * y + 1
  have hl : 1 ≤ A * (6 / 5 : ℝ) ^ x * kernel l 0 x := padding x 0 x (.inl ⟨rfl, rfl⟩)
  have hr : 1 ≤ A * (6 / 5 : ℝ) ^ y * kernel r y 0 := padding y y 0 (.inr ⟨rfl, rfl⟩)
  have H : kernel l 0 x * kernel n x y * kernel r y 0 ≤ B * decay n := by
    refine (mul_le_mul_of_nonneg_right (kernel_mul_le l n 0 x y) (kernel_nonneg r y 0)).trans ?_
    exact (kernel_mul_le (l + n) r 0 y 0).trans ((kernel_upper _).trans
      (mul_le_mul_of_nonneg_left (decay_antitone (by omega)) hb.le))
  calc kernel n x y ≤ A * (6 / 5 : ℝ) ^ x * kernel l 0 x *
        (A * (6 / 5 : ℝ) ^ y * kernel r y 0) * kernel n x y :=
      le_mul_of_one_le_left (kernel_nonneg n x y) (one_le_mul_of_one_le_of_one_le hl hr)
    _ = A * A * (6 / 5 : ℝ) ^ (x + y) * (kernel l 0 x * kernel n x y * kernel r y 0) := by
      rw [pow_add]; ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ A * A * (6 / 5 : ℝ) ^ (x + y))
        using 1
      ring

end

/-! ### Discounted loads and occupation near the boundary -/

section

open Finset Real
open scoped Nat

def law (w : List ℕ) : ℝ := mass w / exp 1 ^ w.length

lemma law_pos (w : List ℕ) : 0 < law w := div_pos (mass_pos _) (by positivity)

lemma law_append (v w : List ℕ) : law (v ++ w) = law v * law w := by
  simp only [law, mass_append, List.length_append, pow_add, div_mul_div_comm]

lemma sum_law (n x y : ℕ) : (∑ w ∈ bridges n x y, law w) = kernel n x y := by
  rw [kernel, sum_div]
  exact sum_congr rfl fun w hw => by rw [law, (mem_bridges.mp hw).1]

def removeAt : List ℕ → ℕ → List ℕ
  | [], _ => []
  | b :: v, 0 => (b - 1) :: v
  | b :: v, i+1 => b :: removeAt v i

lemma removeAt_inj (i : ℕ) {v w : List ℕ} (hv : 0 < v.getD i 0)
    (hw : 0 < w.getD i 0) (he : removeAt v i = removeAt w i) : v = w := by
  induction i generalizing v w with
  | zero =>
    cases v <;> cases w <;>
      simp only [removeAt, List.getD_nil, List.getD_cons_zero, lt_self_iff_false,
        List.cons.injEq] at hv hw he ⊢
    exact ⟨by omega, he.2⟩
  | succ i ih =>
    cases v <;> cases w <;>
      simp only [removeAt, List.getD_nil, List.getD_cons_succ, lt_self_iff_false,
        List.cons.injEq] at hv hw he ⊢
    exact ⟨he.1, ih hv hw he.2⟩

lemma removeAt_spec (v : List ℕ) (i : ℕ) (hv : 0 < v.getD i 0) :
    (removeAt v i).length = v.length ∧ (removeAt v i).sum + 1 = v.sum ∧
    mass (removeAt v i) = mass v * v.getD i 0 ∧
    ∀ j, (v.take j).sum ≤ ((removeAt v i).take j).sum + 1 := by
  induction v generalizing i with
  | nil => simp at hv
  | cons b v ih =>
    cases i with
    | zero =>
      cases b with
      | zero => simp at hv
      | succ b =>
        simp only [removeAt, List.getD_cons_zero, Nat.add_sub_cancel, List.length_cons,
          List.sum_cons]
        refine ⟨trivial, by omega, ?_, ?_⟩
        · simp only [mass, List.map_cons, List.prod_cons, Nat.factorial_succ, Nat.cast_mul]
          field_simp
        · rintro (_ | j) <;> simp only [List.take_zero, List.take_succ_cons, List.sum_cons] <;>
            omega
    | succ i =>
      obtain ⟨hl, hs, hm, ht⟩ := ih i hv
      simp only [removeAt, List.getD_cons_succ, List.length_cons, hl, List.sum_cons]
      refine ⟨trivial, by omega, ?_, ?_⟩
      · change (b.factorial : ℝ)⁻¹ * mass (removeAt v i) = _
        rw [hm, ← mul_assoc]; rfl
      · rintro (_ | j)
        · simp
        · simp only [List.take_succ_cons, List.sum_cons]; specialize ht j; omega

lemma mean_load (n x y i : ℕ) :
    (∑ w ∈ bridges n x y, law w * w.getD i 0) ≤ kernel n (x + 1) y := by
  rw [← sum_law, ← sum_filter_of_ne (p := fun w => 0 < w.getD i 0) (by
    intro w _ hw; by_contra h; simp [-List.getD_eq_getElem?_getD, Nat.eq_zero_of_not_pos h] at hw)]
  refine sum_le_sum_of_injOn (fun w => removeAt w i) ?_ (image_subset_iff.mpr ?_) ?_
    (fun w _ _ => (law_pos _).le)
  · exact fun _ hv _ hw => removeAt_inj i (mem_filter.mp hv).2 (mem_filter.mp hw).2
  · intro w hw
    obtain ⟨hw, hi⟩ := mem_filter.mp hw
    obtain ⟨hl, hs, ha⟩ := mem_bridges.mp hw
    obtain ⟨hl', hs', _, ht⟩ := removeAt_spec w i hi
    refine mem_bridges.mpr ⟨hl'.trans hl, by omega, ?_⟩
    intro j hj; rw [hl'] at hj
    specialize ht j; specialize ha j hj; omega
  · intro w hw
    obtain ⟨hl, _, hm, _⟩ := removeAt_spec w i (mem_filter.mp hw).2
    simp only [law, hl, hm]; exact le_of_eq (by ring)

/-- The sum of the entries of a list, the one at position `i` weighted by `2^(-i)`. -/
@[expose] public def sizeCost (w : List ℕ) : ℝ :=
  ∑ i ∈ range w.length, (w.getD i 0 : ℝ) * (1 / 2 : ℝ) ^ i

lemma sizeCost_nonneg (w : List ℕ) : 0 ≤ sizeCost w := by unfold sizeCost; positivity

/-- Putting `b` in front of a list halves its discounted sum and adds `b`. -/
public lemma sizeCost_cons (b : ℕ) (v : List ℕ) :
    sizeCost (b :: v) = b + sizeCost v / 2 := by
  rw [sizeCost, List.length_cons, sum_range_succ', sizeCost, sum_div]
  simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
  rw [add_comm]; congr 1
  exact sum_congr rfl fun i _ => by rw [pow_succ]; ring

lemma sizeCost_bound (n x y : ℕ) :
    ∑ w ∈ bridges n x y, law w * sizeCost w ≤ 2 * kernel n (x + 1) y := by
  calc
    _ = ∑ i ∈ range n, (∑ w ∈ bridges n x y, law w * w.getD i 0) * (1 / 2 : ℝ) ^ i := by
      simp only [sum_mul]; rw [sum_comm]
      refine sum_congr rfl fun w hw => ?_
      rw [sizeCost, (mem_bridges.mp hw).1, mul_sum]; simp only [mul_assoc]
    _ ≤ ∑ i ∈ range n, kernel n (x+1) y * (1 / 2 : ℝ) ^ i :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (mean_load n x y i) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, mul_comm (2 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (kernel_nonneg _ _ _)
      rw [← Nat.Ico_zero_eq_range]
      convert geom_sum_Ico_le_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) using 1
      norm_num

lemma bridge_cut {n x y j h : ℕ} {w : List ℕ} (hw : w ∈ bridges n x y) (hj : j ≤ n)
    (hh : x + (w.take j).sum = j + h) :
    w.take j ∈ bridges j x h ∧ w.drop j ∈ bridges (n - j) h y := by
  obtain ⟨hl, hs, ha⟩ := mem_bridges.mp hw
  have he := List.sum_take_add_sum_drop w j
  refine ⟨mem_bridges.mpr ⟨by simp [hl, hj], hh, ?_⟩,
    mem_bridges.mpr ⟨by simp [hl], by omega, ?_⟩⟩
  · intro i hi
    have hij := hi.trans (List.length_take_le _ _)
    rw [List.take_take, min_eq_left hij]
    exact ha i (by omega)
  · intro i hi
    rw [List.length_drop] at hi
    specialize ha (j + i) (by omega)
    rw [List.take_add, List.sum_append] at ha
    omega

lemma sum_cut_le {s : Finset (List ℕ)} {n x h y j : ℕ}
    (hs : ∀ w ∈ s, w.take j ∈ bridges j x h ∧ w.drop j ∈ bridges (n - j) h y)
    (F : List ℕ → List ℕ → ℝ) (hF : ∀ v w, 0 ≤ F v w) :
    (∑ w ∈ s, law w * F (w.take j) (w.drop j)) ≤
      ∑ v ∈ bridges j x h, ∑ w ∈ bridges (n - j) h y, law v * law w * F v w := by
  rw [← sum_product']
  refine sum_le_sum_of_injOn (fun w => (w.take j, w.drop j)) ?_ (image_subset_iff.mpr ?_) ?_
    (fun p _ _ => mul_nonneg (mul_nonneg (law_pos _).le (law_pos _).le) (hF _ _))
  · intro v _ w _ he
    have := congrArg (fun p : List ℕ × List ℕ => p.1 ++ p.2) he
    simpa using this
  · exact fun w hw => mem_product.mpr (hs w hw)
  · intro w _; simp only [← law_append, List.take_append_drop, le_refl]

def loss (w : List ℕ) : ℝ :=
  ∑ j ∈ range w.length, (2 : ℝ) ^ (w.drop j).sum / 2 ^ (w.drop j).length

lemma loss_nonneg (w : List ℕ) : 0 ≤ loss w := by unfold loss; positivity

lemma loss_cons (b : ℕ) (v : List ℕ) :
    loss (b :: v) = 2 ^ (b + v.sum) / 2 ^ (v.length + 1) + loss v := by
  simp only [loss, List.length_cons, sum_range_succ', List.drop_zero, List.sum_cons,
    List.drop_succ_cons, add_comm]

lemma loss_cut_le (n j h : ℕ) (hj : j ≤ n) :
    (∑ w ∈ (bridges n 0 0).filter (fun w => (w.take j).sum = j + h),
      law w * (2 ^ (w.drop j).sum / 2 ^ (w.drop j).length)) ≤
      kernel j 0 h * kernel (n - j) h 0 * ((1 / 2 : ℝ) ^ h) := by
  have hc : ∀ w ∈ (bridges n 0 0).filter (fun w => (w.take j).sum = j + h),
      w.take j ∈ bridges j 0 h ∧ w.drop j ∈ bridges (n - j) h 0 := by
    intro w hw
    obtain ⟨hw, he⟩ := mem_filter.mp hw
    exact bridge_cut hw hj (by simpa using he)
  calc
    _ = ∑ w ∈ (bridges n 0 0).filter (fun w => (w.take j).sum = j + h),
        law w * (1 / 2 : ℝ) ^ h := by
      refine sum_congr rfl fun w hw => ?_
      obtain ⟨hl, hs, _⟩ := mem_bridges.mp (hc w hw).2
      rw [show (w.drop j).length = (w.drop j).sum + h by omega, pow_add, div_pow, one_pow]
      field_simp
    _ ≤ _ := by
      have H := sum_cut_le hc (fun _ _ => (1 / 2 : ℝ) ^ h) (fun _ _ => by positivity)
      simpa only [← sum_mul, ← mul_sum, sum_law] using H

/-- `decay n` as a real power: it equals `1 / (n + 1)^(3/2)`. -/
public lemma decay_eq (n : ℕ) : decay n = 1 / (n + 1 : ℝ) ^ (3 / 2 : ℝ) := by
  unfold decay
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
    Real.rpow_one, Real.sqrt_eq_rpow]

lemma decay_summable : Summable decay := by
  refine ((Real.summable_one_div_nat_add_rpow 1 (3 / 2)).mpr (by norm_num)).congr ?_
  intro n; rw [decay_eq, abs_of_pos (by positivity)]

lemma decay_half {n i : ℕ} (hi : n ≤ i + i) : decay i ≤ 4 * decay n := by
  have h : (n + 1 : ℝ) ≤ 2 * (i + 1 : ℝ) := by
    have : (n : ℝ) ≤ i + (i : ℝ) := by exact_mod_cast hi
    linarith
  have hr : √(n + 1 : ℝ) ≤ 2 * √(i + 1 : ℝ) := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
    exact ⟨by positivity, by linarith [Nat.cast_nonneg (α := ℝ) i]⟩
  unfold decay
  rw [← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  convert mul_le_mul h hr (by positivity) (by positivity) using 1; ring

lemma decay_convolution : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    ∑ j ∈ range (n + 1), decay j * decay (n - j) ≤ C * decay n := by
  have hpos := decay_summable.tsum_pos (fun i => (decay_pos i).le) 0 (decay_pos 0)
  refine ⟨8 * ∑' i, decay i, by positivity, ?_⟩
  intro n
  calc _ ≤ ∑ j ∈ range (n + 1), (decay j + decay (n - j)) * (4 * decay n) := by
        refine sum_le_sum fun j _ => ?_
        by_cases h : n ≤ n - j + (n - j)
        · exact mul_le_mul (le_add_of_nonneg_right (decay_pos _).le) (decay_half h)
            (decay_pos _).le (add_nonneg (decay_pos _).le (decay_pos _).le)
        · rw [mul_comm (decay j)]
          exact mul_le_mul (le_add_of_nonneg_left (decay_pos _).le) (decay_half (by omega))
            (decay_pos _).le (add_nonneg (decay_pos _).le (decay_pos _).le)
    _ ≤ _ := by
      have hr : (∑ j ∈ range (n + 1), decay (n - j)) = ∑ j ∈ range (n + 1), decay j := by
        simpa using sum_range_reflect decay (n+1)
      rw [← sum_mul, sum_add_distrib, hr]
      have ht := decay_summable.sum_le_tsum (range (n+1)) (fun i _ => (decay_pos i).le)
      nlinarith only [mul_le_mul_of_nonneg_right ht (decay_pos n).le]

lemma loss_step (C : ℝ) (hC : 0 < C) (hk : ∀ n x y : ℕ,
    kernel n x y ≤ C * (6 / 5 : ℝ) ^ (x + y) * decay n) (n j : ℕ) (hj : j ≤ n) :
    (∑ w ∈ bridges n 0 0, law w * (2 ^ (w.drop j).sum / 2 ^ (w.drop j).length)) ≤
      C ^ 2 * (1 - 18 / 25)⁻¹ * (decay j * decay (n - j)) := by
  let H (w : List ℕ) := (w.take j).sum - j
  have hmaps : ∀ w ∈ bridges n 0 0, H w ∈ range (n + 1) := by
    intro w hw
    obtain ⟨_, he, _⟩ := mem_bridges.mp hw
    have := List.sum_take_add_sum_drop w j
    rw [mem_range]; unfold H; omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc _ ≤ ∑ h ∈ range (n + 1), C ^ 2 * (18 / 25 : ℝ) ^ h * (decay j * decay (n - j)) := by
        refine sum_le_sum fun h _ => ?_
        have hf : ((bridges n 0 0).filter fun w => H w = h) =
            (bridges n 0 0).filter (fun w => (w.take j).sum = j + h) := by
          apply filter_congr; intro w hw
          obtain ⟨hl, _, ha⟩ := mem_bridges.mp hw
          specialize ha j (by omega)
          unfold H; omega
        rw [hf]
        refine (loss_cut_le n j h hj).trans ?_
        have hh := mul_le_mul (hk j 0 h) (hk (n-j) h 0) (kernel_nonneg _ _ _)
          (mul_nonneg (by positivity) (decay_pos _).le)
        refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (1 / 2 : ℝ) ^ h)).trans_eq ?_
        rw [zero_add, add_zero, show (18/25 : ℝ) = 6/5 * (6/5) * (1/2) by norm_num,
          mul_pow, mul_pow]; ring
    _ ≤ _ := by
      rw [← sum_mul, ← mul_sum, ← Nat.Ico_zero_eq_range]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans_eq (by simp)) (sq_nonneg C))
        (mul_nonneg (decay_pos _).le (decay_pos _).le)

lemma mean_loss : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    ∑ w ∈ bridges n 0 0, law w * loss w ≤ C * decay n := by
  obtain ⟨C, hC, hk⟩ := kernel_bound
  obtain ⟨D, hD, hd⟩ := decay_convolution
  let A := C ^ 2 * (1 - 18 / 25 : ℝ)⁻¹
  have hA : 0 < A := mul_pos (pow_pos hC _) (inv_pos.mpr (by norm_num))
  refine ⟨A * D, by positivity, ?_⟩
  intro n
  calc _ = ∑ j ∈ range n, ∑ w ∈ bridges n 0 0,
          law w * (2 ^ (w.drop j).sum / 2 ^ (w.drop j).length) := by
        rw [sum_comm]
        exact sum_congr rfl fun w hw => by rw [loss, (mem_bridges.mp hw).1, mul_sum]
    _ ≤ ∑ j ∈ range n, A * (decay j * decay (n - j)) :=
      sum_le_sum fun j hj => loss_step C hC hk n j (mem_range.mp hj).le
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc A D]
      apply mul_le_mul_of_nonneg_left _ hA.le
      refine le_trans ?_ (hd n)
      rw [sum_range_succ]
      exact le_add_of_nonneg_right (mul_nonneg (decay_pos _).le (decay_pos _).le)

end

/-! ### Weighted profile bounds -/

section

open Finset Real
open scoped Nat

def blockWeight (w : List ℕ) : ℝ := log 2 ^ w.sum * mass w

/-- The exponential factor `(2e log 2)^n` in the bounds for sums over `n` blocks. -/
@[expose] public def scale (n : ℕ) : ℝ := (2 * log 2 * exp 1) ^ n

lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

lemma blockWeight_pos (w : List ℕ) : 0 < blockWeight w :=
  mul_pos (pow_pos (by positivity) _) (mass_pos _)

lemma blockWeight_eq {n : ℕ} {w : List ℕ} (hw : w ∈ bridges n 0 0) :
    blockWeight w * 2 ^ w.sum = scale n * law w := by
  obtain ⟨hl, hs, _⟩ := mem_bridges.mp hw
  rw [blockWeight, scale, law, hl, show w.sum = n by omega, mul_pow, mul_pow]
  field_simp

lemma good_chains : ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ∃ s : Finset (List ℕ),
    (∀ w ∈ s, w.length = n ∧ w.sum = n ∧ sizeCost w ≤ B ∧ loss w ≤ B) ∧
    scale n * decay n / 2 ≤ ∑ w ∈ s, blockWeight w * 2 ^ w.sum := by
  classical
  obtain ⟨C, hC, hk⟩ := kernel_bound
  obtain ⟨D, hD, hd⟩ := mean_loss
  let B := 2 * (2 * (C * (6 / 5)) + D)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B, hB, ?_⟩
  intro n
  let cost (w : List ℕ) := sizeCost w + loss w
  let s := (bridges n 0 0).filter fun w => cost w ≤ B
  have hs : ∀ w ∈ s, w ∈ bridges n 0 0 := fun _ h => (mem_filter.mp h).1
  refine ⟨s, ?_, ?_⟩
  · intro w hw
    obtain ⟨hl, he, _⟩ := mem_bridges.mp (hs w hw)
    have h : sizeCost w + loss w ≤ B := (mem_filter.mp hw).2
    exact ⟨hl, by omega, by linarith [loss_nonneg w], by linarith [sizeCost_nonneg w]⟩
  have hc : ∑ w ∈ bridges n 0 0, law w * cost w ≤ B / 2 * decay n := by
    simp only [cost, mul_add, sum_add_distrib]
    have hk' := hk n 1 0
    rw [add_zero, pow_one] at hk'
    unfold B; linarith only [sizeCost_bound n 0 0, hd n, hk']
  have h : B * (∑ w ∈ bridges n 0 0, law w) ≤ B * (∑ w ∈ s, law w) +
      ∑ w ∈ bridges n 0 0, law w * cost w := by
    unfold s
    rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    split
    · exact le_add_of_nonneg_right (mul_nonneg (law_pos _).le
        (add_nonneg (sizeCost_nonneg _) (loss_nonneg _)))
    · next hn =>
        rw [mul_zero, zero_add, mul_comm B]
        exact mul_le_mul_of_nonneg_left (le_of_not_ge hn) (law_pos _).le
  rw [sum_law] at h
  have ht : decay n / 2 ≤ ∑ w ∈ s, law w := by
    apply le_of_mul_le_mul_left _ hB
    linarith only [hc, h, mul_le_mul_of_nonneg_left (kernel_lower n) hB.le]
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left ht (scale_pos n).le).trans_eq ?_
  rw [mul_sum]; exact sum_congr rfl fun w hw => (blockWeight_eq (hs w hw)).symm

lemma minimum_cut {w : List ℕ} {n : ℕ} (hw : w.length = n) :
    ∃ j ≤ n, ∃ x ≤ n, ∃ y ≤ w.sum,
      w.take j ∈ bridges j x 0 ∧ w.drop j ∈ bridges (n - j) 0 y := by
  obtain ⟨j, hj, hmin⟩ := exists_min_image (range (n + 1))
    (fun i => ((w.take i).sum : ℤ) - i) (nonempty_range_iff.mpr (by omega))
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have h0 := hmin 0 (mem_range.mpr (by omega))
  simp only [List.take_zero, List.sum_nil, Nat.cast_zero, sub_zero] at h0
  have hn := hmin n (mem_range.mpr (by omega))
  rw [List.take_of_length_le hw.le] at hn
  let x := j - (w.take j).sum
  let y := x + w.sum - n
  have hx : x ≤ n := by unfold x; omega
  have he : x + w.sum = n + y := by unfold y x; omega
  refine ⟨j, hj', x, hx, y, by omega, bridge_cut (mem_bridges.mpr ⟨hw, he, ?_⟩) hj' ?_⟩
  · intro i hi
    have := hmin i (mem_range.mpr (by omega))
    unfold x; omega
  · unfold x; omega

lemma cut_weight {w : List ℕ} {n j x y : ℕ} (hw : w.length = n) (hj : j ≤ n)
    (hv : w.take j ∈ bridges j x 0) (hu : w.drop j ∈ bridges (n - j) 0 y) :
    blockWeight w * (2 : ℝ) ^ (w.take j).sum * 2 ^ (n - j) =
      scale n * (1 / (2 * log 2)) ^ x * log 2 ^ y * law w := by
  have hv' := (mem_bridges.mp hv).2.1
  have hu' := (mem_bridges.mp hu).2.1
  have hw' := List.sum_take_add_sum_drop w j
  have h1 : w.sum + x = n + y := by omega
  have h2 : (w.take j).sum + (n-j) + x = n := by omega
  rw [blockWeight, scale, law, hw, mul_pow, mul_pow, div_pow, one_pow, mul_pow]
  have hL : 0 < log 2 := by positivity
  field_simp
  have hl : log 2 ^ w.sum * log 2 ^ x = log 2 ^ n * log 2 ^ y := by
    rw [← pow_add, ← pow_add, h1]
  have ht : (2 : ℝ) ^ (w.take j).sum * 2 ^ (n-j) * 2 ^ x = 2 ^ n := by
    rw [← pow_add, ← pow_add, h2]
  grind [= mul_assoc, = mul_comm, = mul_left_comm]

lemma cut_sum (C : ℝ) (hC : 0 < C) (hk : ∀ n x y : ℕ,
    kernel n x y ≤ C * (6 / 5 : ℝ) ^ (x + y) * decay n)
    (n j x y : ℕ) (s : Finset (List ℕ))
    (hs : ∀ w ∈ s, w.take j ∈ bridges j x 0 ∧ w.drop j ∈ bridges (n - j) 0 y) :
    ∑ w ∈ s, law w * (1 + sizeCost (w.drop j)) ≤
      C * (6 / 5 : ℝ) ^ x * decay j * (4 * C * (6 / 5 : ℝ) ^ y * decay (n - j)) := by
  have H := sum_cut_le hs (fun _ w => 1 + sizeCost w)
    (fun _ w => add_nonneg zero_le_one (sizeCost_nonneg _))
  simp only [mul_assoc, ← mul_sum, ← sum_mul, sum_law] at H
  refine H.trans (mul_le_mul (by simpa using hk j x 0) ?_
    (sum_nonneg fun w _ => mul_nonneg (law_pos _).le (add_nonneg zero_le_one (sizeCost_nonneg _)))
    (mul_nonneg (by positivity) (decay_pos _).le))
  simp only [mul_add, mul_one, sum_add_distrib, sum_law]
  have h := hk (n-j) 1 y
  rw [pow_add, pow_one] at h
  have h' := hk (n-j) 0 y
  rw [zero_add] at h'
  have hp := mul_nonneg (mul_nonneg hC.le (pow_nonneg (by norm_num : (0:ℝ) ≤ 6/5) y))
    (decay_pos (n-j)).le
  linarith only [h, h', hp, sizeCost_bound (n-j) 0 y]

lemma fee_le (C : ℝ) (hC : 0 < C) (hk : ∀ n x y : ℕ,
    kernel n x y ≤ C * (6 / 5 : ℝ) ^ (x + y) * decay n)
    (n j x y : ℕ) (hj : j ≤ n) (s : Finset (List ℕ)) (F : List ℕ → ℝ)
    (hs : ∀ w ∈ s, w.length = n)
    (hc : ∀ w ∈ s, w.take j ∈ bridges j x 0 ∧ w.drop j ∈ bridges (n - j) 0 y)
    (hf : ∀ w ∈ s, F w ≤ blockWeight w * 2 ^ (w.take j).sum * 2 ^ (n-j) *
      (1 + sizeCost (w.drop j))) :
    ∑ w ∈ s, F w ≤ (4 * C ^ 2 * scale n * (decay j * decay (n-j))) *
      (6/5 / (2 * log 2)) ^ x * (6/5 * log 2) ^ y := by
  let A := scale n * (1 / (2 * log 2)) ^ x * log 2 ^ y
  have hA : 0 ≤ A := by unfold A; have := scale_pos n; positivity
  calc _ ≤ A * ∑ w ∈ s, law w * (1 + sizeCost (w.drop j)) := by
        rw [mul_sum]; refine sum_le_sum fun w hw => (hf w hw).trans_eq ?_
        rw [cut_weight (hs w hw) hj (hc w hw).1 (hc w hw).2, mul_assoc]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (cut_sum C hC hk n j x y s hc) hA).trans_eq ?_
      unfold A
      rw [show (6/5 / (2 * log 2) : ℝ) = (1 / (2 * log 2)) * (6 / 5) by ring,
        mul_pow (1 / (2 * log 2)), mul_pow (6 / 5 : ℝ) (log 2)]
      ring

lemma cover_le {α β : Type} (s : Finset α) (t : Finset β) (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] (F : α → ℝ) (hF : ∀ a ∈ s, 0 ≤ F a)
    (hc : ∀ a ∈ s, ∃ b ∈ t, P a b) :
    ∑ a ∈ s, F a ≤ ∑ b ∈ t, ∑ a ∈ s.filter (fun a => P a b), F a := by
  simp only [sum_filter]; rw [sum_comm]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨b, hb, h⟩ := hc a ha
  calc F a = (if P a b then F a else 0) := by simp [h]
    _ ≤ _ := single_le_sum (f := fun b => if P a b then F a else 0)
      (fun b _ => by split <;> first | exact le_rfl | exact hF a ha) hb

lemma profile_upper : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (s : Finset (List ℕ)) (F : List ℕ → ℝ),
    (∀ w ∈ s, w.length = n) → (∀ w ∈ s, 0 ≤ F w) →
    (∀ w ∈ s, ∀ j ≤ n, F w ≤ blockWeight w * 2 ^ (w.take j).sum * 2 ^ (n-j) *
      (1 + sizeCost (w.drop j))) → ∑ w ∈ s, F w ≤ K * scale n * decay n := by
  classical
  obtain ⟨C, hC, hk⟩ := kernel_bound
  obtain ⟨D, hD, hd⟩ := decay_convolution
  let r := 6 / 5 / (2 * log 2)
  let q := 6 / 5 * log 2
  have hr : 0 < r := by unfold r; positivity
  have hq : 0 < q := by unfold q; positivity
  have hr' : r < 1 := by
    unfold r; rw [div_lt_iff₀ (by positivity)]; linarith [Real.log_two_gt_d9]
  have hq' : q < 1 := by unfold q; linarith [Real.log_two_lt_d9]
  let E := 4 * C ^ 2 * (1-r)⁻¹ * (1-q)⁻¹
  have hE : 0 < E := mul_pos (mul_pos (by positivity) (inv_pos.mpr (sub_pos.mpr hr')))
    (inv_pos.mpr (sub_pos.mpr hq'))
  refine ⟨E * D, by positivity, ?_⟩
  intro n s F hs hp hf
  let B := s.sup List.sum
  let t := range (n + 1) ×ˢ (range (n + 1) ×ˢ range (B + 1))
  let P (w : List ℕ) (a : ℕ × ℕ × ℕ) :=
    w.take a.1 ∈ bridges a.1 a.2.1 0 ∧ w.drop a.1 ∈ bridges (n - a.1) 0 a.2.2
  have hc : ∀ w ∈ s, ∃ a ∈ t, P w a := by
    intro w hw
    obtain ⟨j, hj, x, hx, y, hy, h⟩ := minimum_cut (hs w hw)
    have hb : w.sum ≤ B := le_sup (f := List.sum) hw
    exact ⟨(j,x,y), by simp [t]; omega, h⟩
  refine (cover_le s t P F hp hc).trans ?_
  calc _ ≤ ∑ a ∈ t, 4 * C ^ 2 * scale n * (decay a.1 * decay (n-a.1)) *
          r ^ a.2.1 * q ^ a.2.2 := by
        refine sum_le_sum fun ⟨j,x,y⟩ ha => ?_
        have hj := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp ha).1)
        exact fee_le C hC hk n j x y hj _ F (fun w hw => hs w (mem_filter.mp hw).1)
          (fun _ hw => (mem_filter.mp hw).2) (fun w hw => hf w (mem_filter.mp hw).1 j hj)
    _ ≤ ∑ j ∈ range (n+1), E * scale n * (decay j * decay (n-j)) := by
      rw [sum_product]; refine sum_le_sum fun j _ => ?_
      rw [sum_product]
      simp only [← mul_sum, ← sum_mul]
      have hn := scale_pos n
      have hj := decay_pos j
      have hj' := decay_pos (n-j)
      have H := mul_le_mul (geom_sum_Ico_le_of_lt_one (m := 0) (n := n+1) hr.le hr')
        (geom_sum_Ico_le_of_lt_one (m := 0) (n := B+1) hq.le hq')
        (by positivity) (div_nonneg (by positivity) (sub_nonneg.mpr hr'.le))
      simp only [Nat.Ico_zero_eq_range, pow_zero, one_div] at H
      unfold E
      convert mul_le_mul_of_nonneg_left H
        (by positivity : 0 ≤ 4 * C ^ 2 * scale n * (decay j * decay (n-j))) using 1 <;> ring
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (hd n) (mul_nonneg hE.le (scale_pos n).le)).trans_eq ?_
      ring

end

/-! ### Subsets of disjoint finite blocks -/

section

open Finset Real
open scoped Nat

lemma subset_insert_sum (P : Finset ℕ) (b : ℕ) (f : Finset ℕ → ℝ) :
    (b + 1 : ℝ) * ∑ u ∈ P.powersetCard (b + 1), f u =
      ∑ v ∈ P.powersetCard b, ∑ p ∈ P \ v, f (insert p v) := by
  have h : ∀ u ∈ P.powersetCard (b+1), (b + 1 : ℝ) * f u = ∑ _p ∈ u, f u := by
    intro u hu; rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hu).2]; push_cast; rfl
  rw [mul_sum, sum_congr rfl h, sum_sigma', sum_sigma']
  refine sum_bij' (fun q _ => ⟨q.1.erase q.2, q.2⟩) (fun q _ => ⟨insert q.2 q.1, q.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨u,p⟩ h
    obtain ⟨hu,hp⟩ := mem_sigma.mp h
    obtain ⟨hu,hc⟩ := mem_powersetCard.mp hu
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hu,
      by rw [card_erase_of_mem hp, hc]; omega⟩, mem_sdiff.mpr ⟨hu hp, notMem_erase _ _⟩⟩
  · rintro ⟨v,p⟩ h
    obtain ⟨hv,hp⟩ := mem_sigma.mp h
    obtain ⟨hv,hc⟩ := mem_powersetCard.mp hv
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hp hv,
      by rw [card_insert_of_notMem hn, hc]⟩, mem_insert_self _ _⟩
  · rintro ⟨u,p⟩ h; simp [insert_erase (mem_sigma.mp h).2]
  · rintro ⟨v,p⟩ h; simp [erase_insert ((mem_sdiff.mp (mem_sigma.mp h).2).2)]
  · rintro ⟨u,p⟩ h; simp [insert_erase (mem_sigma.mp h).2]

/-- The finite sets with prescribed block counts: for a list of length `n`, the unions of one subset
of each of the blocks `P (n-1), …, P 0`, whose sizes are the entries of the list in this order. -/
@[expose] public def parcel (P : ℕ → Finset ℕ) : List ℕ → Finset (Finset ℕ)
  | [] => {∅}
  | b :: v => ((P v.length).powersetCard b ×ˢ parcel P v).image fun t => t.1 ∪ t.2

/-- The union of the first `n` blocks `P 0, …, P (n-1)`. -/
@[expose] public def blocks (P : ℕ → Finset ℕ) (n : ℕ) := (range n).biUnion P

/-- The union of the first `n + 1` blocks is `P n` together with the union of the first `n`, by
Mathlib's `Finset.range_add_one` and `Finset.biUnion_insert`. -/
public lemma blocks_succ (P : ℕ → Finset ℕ) (n : ℕ) : blocks P (n + 1) = P n ∪ blocks P n := by
  rw [blocks, range_add_one, biUnion_insert, blocks]

/-- A set has block counts `b :: v` exactly when it is the union of `b` elements of the block
`P v.length` and a set with block counts `v`. -/
public lemma mem_parcel_cons {P : ℕ → Finset ℕ} {s : Finset ℕ} {v : List ℕ} {b : ℕ} :
    s ∈ parcel P (b :: v) ↔ ∃ u ∈ (P v.length).powersetCard b, ∃ t ∈ parcel P v, u ∪ t = s := by
  simp [parcel, mem_image, Prod.exists, and_assoc, and_left_comm, and_comm]

/-- A set with block counts `v` is contained in the first `v.length` blocks. -/
public lemma parcel_subset {P : ℕ → Finset ℕ} {s : Finset ℕ} {v : List ℕ} (hs : s ∈ parcel P v) :
    s ⊆ blocks P v.length := by
  induction v generalizing s with
  | nil => simp [parcel] at hs; simp [hs]
  | cons b v ih =>
    obtain ⟨u,hu,t,ht,rfl⟩ := mem_parcel_cons.mp hs
    rw [List.length_cons, blocks_succ]
    exact union_subset_union (mem_powersetCard.mp hu).1 (ih ht)

lemma exists_parcel (P : ℕ → Finset ℕ) (n : ℕ) (s : Finset ℕ) (hs : s ⊆ blocks P n) :
    ∃ w : List ℕ, w.length = n ∧ s ∈ parcel P w := by
  induction n generalizing s with
  | zero =>
    have : s = ∅ := by simpa [blocks] using hs
    exact ⟨[], rfl, by simp [this, parcel]⟩
  | succ n ih =>
    rw [blocks_succ] at hs
    have ht : s \ P n ⊆ blocks P n := by
      intro p hp
      obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
      exact (mem_union.mp (hs hp)).resolve_left hn
    obtain ⟨v, hv, ht⟩ := ih _ ht
    refine ⟨(s ∩ P n).card :: v, by simp [hv], mem_parcel_cons.mpr ?_⟩
    exact ⟨s ∩ P n, mem_powersetCard.mpr ⟨by rw [hv]; exact inter_subset_right, rfl⟩,
      _, ht, (union_comm _ _).trans (sdiff_union_inter _ _)⟩

variable {P : ℕ → Finset ℕ}

/-- Every block is disjoint from all the blocks before it. -/
@[expose] public def Separated (P : ℕ → Finset ℕ) : Prop := ∀ i, Disjoint (P i) (blocks P i)

/-- For separated blocks, a subset of the block `P v.length` is disjoint from every set with block
counts `v`. -/
public lemma parcel_disjoint (hP : Separated P) {s t : Finset ℕ} {v : List ℕ}
    (hs : s ⊆ P v.length) (ht : t ∈ parcel P v) : Disjoint s t :=
  (hP v.length).mono hs (parcel_subset ht)

lemma union_unique (hP : Separated P) {n : ℕ} {a b c d : Finset ℕ}
    (ha : a ⊆ P n) (hb : b ⊆ blocks P n) (hc : c ⊆ P n) (hd : d ⊆ blocks P n)
    (he : a ∪ b = c ∪ d) : a = c ∧ b = d := by
  have ha' := disjoint_left.mp ((hP n).mono ha hd)
  have hb' := disjoint_left.mp ((hP n).mono hc hb)
  have h (p : ℕ) : p ∈ a ∨ p ∈ b ↔ p ∈ c ∨ p ∈ d := by rw [← mem_union, he, mem_union]
  constructor <;> ext p <;> specialize h p <;> grind

lemma parcel_unique (hP : Separated P) {v w : List ℕ} {s : Finset ℕ} (hl : v.length = w.length)
    (hv : s ∈ parcel P v) (hw : s ∈ parcel P w) : v = w := by
  induction v generalizing w s with
  | nil => exact (List.eq_nil_of_length_eq_zero hl.symm).symm
  | cons a v ih =>
    cases w with
    | nil => simp at hl
    | cons b w =>
      obtain ⟨u,hu,t,ht,rfl⟩ := mem_parcel_cons.mp hv
      obtain ⟨u',hu',t',ht',he⟩ := mem_parcel_cons.mp hw
      have hl := Nat.succ.inj hl
      obtain ⟨hu,ha⟩ := mem_powersetCard.mp hu
      obtain ⟨hu',hb⟩ := mem_powersetCard.mp hu'
      have ht₀ := parcel_subset ht
      rw [hl] at hu ht₀
      obtain ⟨rfl,rfl⟩ := union_unique hP hu' (parcel_subset ht') hu ht₀ he
      rw [ih hl ht ht', ← ha, ← hb]

lemma parcel_card (hP : Separated P) {s : Finset ℕ} {w : List ℕ} (hs : s ∈ parcel P w) :
    s.card = w.sum := by
  induction w generalizing s with
  | nil => simp [parcel] at hs; simp [hs]
  | cons b v ih =>
    obtain ⟨u,hu,t,ht,rfl⟩ := mem_parcel_cons.mp hs
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
    rw [card_union_of_disjoint (parcel_disjoint hP hs ht), hc, ih ht, List.sum_cons]

lemma parcel_sum (hP : Separated P) (b : ℕ) (v : List ℕ) (f : Finset ℕ → ℝ) :
    ∑ s ∈ parcel P (b :: v), f s =
      ∑ t ∈ parcel P v, ∑ u ∈ (P v.length).powersetCard b, f (u ∪ t) := by
  rw [parcel, sum_image, sum_product, sum_comm]
  rintro ⟨u,t⟩ h ⟨u',t'⟩ h' he
  obtain ⟨hu,ht⟩ := mem_product.mp h
  obtain ⟨hu',ht'⟩ := mem_product.mp h'
  obtain ⟨rfl,rfl⟩ := union_unique hP (mem_powersetCard.mp hu).1 (parcel_subset ht)
    (mem_powersetCard.mp hu').1 (parcel_subset ht') he
  rfl

lemma parcel_insert_sum (hP : Separated P) (b : ℕ) (v : List ℕ) (f : Finset ℕ → ℝ) :
    (b + 1 : ℝ) * ∑ s ∈ parcel P ((b + 1) :: v), f s =
      ∑ s ∈ parcel P (b :: v), ∑ p ∈ P v.length \ s, f (insert p s) := by
  rw [parcel_sum hP, parcel_sum hP, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [subset_insert_sum]; refine sum_congr rfl fun u _ => ?_
  have he : P v.length \ (u ∪ t) = P v.length \ u := by
    have hh := disjoint_left.mp (parcel_disjoint hP (Subset.refl _) ht)
    ext p; simp only [mem_sdiff, mem_union]; grind
  simp only [he, insert_union]

lemma parcel_zero (P : ℕ → Finset ℕ) (v : List ℕ) : parcel P (0 :: v) = parcel P v := by
  ext s; simp [mem_parcel_cons]

lemma blockWeight_zero (v : List ℕ) : blockWeight (0 :: v) = blockWeight v := by
  simp [blockWeight, mass]

lemma blockWeight_succ (b : ℕ) (v : List ℕ) :
    (b + 1 : ℝ) * blockWeight ((b + 1) :: v) = log 2 * blockWeight (b :: v) := by
  simp only [blockWeight, mass, List.map_cons, List.prod_cons, List.sum_cons,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_add, pow_one]
  field_simp

lemma parcel_weight_le (hP : Separated P) (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p)
    (h : ∀ i, ∑ p ∈ P i, g p ≤ log 2) (w : List ℕ) :
    ∑ s ∈ parcel P w, ∏ p ∈ s, g p ≤ blockWeight w := by
  induction w with
  | nil => simp [parcel, blockWeight, mass]
  | cons b v ih =>
    induction b with
    | zero => rw [parcel_zero, blockWeight_zero]; exact ih
    | succ b hb =>
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (b + 1 : ℝ))
      rw [parcel_insert_sum hP, blockWeight_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ log 2))
      rw [mul_sum]
      refine sum_le_sum fun s _ => ?_
      calc _ = (∑ p ∈ P v.length \ s, g p) * ∏ p ∈ s, g p := by
               rw [sum_mul]; exact sum_congr rfl fun p hp => prod_insert (mem_sdiff.mp hp).2
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p _ _ => hg p)).trans (h _))
          (prod_nonneg fun p _ => hg p)

lemma parcel_integral_ge (hP : Separated P) (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p)
    (h : ∀ i, ∑ p ∈ P i, g p ≤ log 2) (J : Finset ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (step : ∀ (v : List ℕ) (b : ℕ) (s : Finset ℕ), s ∈ parcel P (b :: v) →
      log 2 * (J s - ε * 2 ^ s.card / 2 ^ v.length) ≤
        ∑ p ∈ P v.length \ s, g p * J (insert p s)) (w : List ℕ) :
    blockWeight w * (J ∅ - 2 * ε * loss w) ≤
      ∑ s ∈ parcel P w, (∏ p ∈ s, g p) * J s := by
  induction w with
  | nil => simp [parcel, blockWeight, mass, loss]
  | cons b v ih =>
    induction b with
    | zero =>
      rw [parcel_zero, blockWeight_zero, loss_cons]
      refine le_trans ?_ ih
      apply mul_le_mul_of_nonneg_left _ (blockWeight_pos _).le
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
        (by positivity)) _
    | succ b hb =>
      let e := ε * 2 ^ (b :: v).sum / 2 ^ v.length
      have he : 0 ≤ e := by unfold e; positivity
      have hl : 2 * ε * loss ((b+1) :: v) = 2 * ε * loss (b :: v) + e := by
        unfold e; rw [loss_cons, loss_cons, List.sum_cons, Nat.add_right_comm b 1,
          pow_succ, pow_succ (2 : ℝ) v.length]
        field_simp; ring
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (b + 1 : ℝ))
      rw [parcel_insert_sum hP, ← mul_assoc, blockWeight_succ, mul_assoc, hl, ← sub_sub, mul_sub]
      have hmass := mul_le_mul_of_nonneg_right (parcel_weight_le hP g hg h (b :: v)) he
      refine (mul_le_mul_of_nonneg_left (sub_le_sub hb hmass) (by positivity : 0 ≤ log 2)).trans ?_
      rw [sum_mul, ← sum_sub_distrib, mul_sum]
      refine sum_le_sum fun s hs => ?_
      have H := step v b s hs
      rw [parcel_card hP hs] at H
      rw [← mul_sub, mul_left_comm]
      refine (mul_le_mul_of_nonneg_left H (prod_nonneg fun p _ => hg p)).trans_eq ?_
      rw [mul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [prod_insert (mem_sdiff.mp hp).2]; ring

lemma parcel_family_sum (hP : Separated P) (n : ℕ) (s : Finset (List ℕ))
    (hs : ∀ w ∈ s, w.length = n) (f : Finset ℕ → ℝ) :
    ∑ u ∈ s.biUnion (parcel P), f u = ∑ w ∈ s, ∑ u ∈ parcel P w, f u := by
  apply sum_biUnion
  intro w hw v hv hne
  exact disjoint_left.mpr fun _ huw huv =>
    hne (parcel_unique hP ((hs w hw).trans (hs v hv).symm) huw huv)

/-- **Upper bound for weighted sums over subsets of blocks.** Let `g ≥ 0` and `F ≥ 0`, let `A > 0`,
and let the blocks be separated, each of `g`-mass at most `log 2`. Suppose that for every set `s`
with block counts `w` of length `n`, and every cut `j ≤ n`, the value `F s` is at most `A` times
`2^(w₀ + ⋯ + w_{j-1}) 2^(n-j)` times one plus the discounted sum of the counts from position `j`
on. Then the sum of `F s ∏_{p ∈ s} g p` over the subsets `s` of the first `n` blocks is at most
`A K (2e log 2)^n (n+1)^(-3/2)`, with `K` absolute. -/
public lemma block_upper : ∃ K : ℝ, 0 < K ∧ ∀ (P : ℕ → Finset ℕ) (g : ℕ → ℝ) (F : Finset ℕ → ℝ)
    (A : ℝ) (n : ℕ), Separated P → (∀ p, 0 ≤ g p) → (∀ i, ∑ p ∈ P i, g p ≤ log 2) →
    (∀ s, 0 ≤ F s) → 0 < A →
    (∀ w : List ℕ, w.length = n → ∀ s ∈ parcel P w, ∀ j ≤ n,
      F s ≤ A * 2 ^ (w.take j).sum * 2 ^ (n-j) * (1 + sizeCost (w.drop j))) →
    ∑ s ∈ (blocks P n).powerset, (∏ p ∈ s, g p) * F s ≤ A * (K * scale n * decay n) := by
  obtain ⟨K, hK, hu⟩ := profile_upper
  refine ⟨K,hK,?_⟩
  intro P g F A n hP hg h hF hA hf
  let s := (range ((blocks P n).card + 1)).biUnion (chains n)
  have hs : ∀ w ∈ s, w.length = n := by
    intro w hw
    obtain ⟨k, _, hk⟩ := mem_biUnion.mp hw
    exact (mem_chains.mp hk).1
  have ht : (blocks P n).powerset = s.biUnion (parcel P) := by
    ext t; rw [mem_powerset, mem_biUnion]
    constructor
    · intro ht
      obtain ⟨w, hw, hp⟩ := exists_parcel P n t ht
      have he := (parcel_card hP hp).symm.trans_le (card_le_card ht)
      exact ⟨w, mem_biUnion.mpr ⟨w.sum, mem_range.mpr (Nat.lt_succ_of_le he),
        mem_chains.mpr ⟨hw,rfl⟩⟩, hp⟩
    · rintro ⟨w, hw, hp⟩; simpa [hs w hw] using parcel_subset hp
  rw [ht, parcel_family_sum hP n s hs, ← div_le_iff₀' hA, sum_div]
  refine hu n s (fun w => (∑ t ∈ parcel P w, (∏ p ∈ t, g p) * F t) / A) hs ?_ ?_
  · exact fun _ _ => div_nonneg (sum_nonneg fun t _ => mul_nonneg
      (prod_nonneg fun p _ => hg p) (hF t)) hA.le
  intro w hw j hj
  rw [div_le_iff₀' hA]
  let R := A * 2 ^ (w.take j).sum * 2 ^ (n-j) * (1 + sizeCost (w.drop j))
  have hR : 0 ≤ R := by unfold R; have := sizeCost_nonneg (w.drop j); positivity
  calc _ ≤ ∑ t ∈ parcel P w, (∏ p ∈ t, g p) * R := sum_le_sum fun t ht =>
          mul_le_mul_of_nonneg_left (hf w (hs w hw) t ht j hj) (prod_nonneg fun p _ => hg p)
    _ ≤ _ := by
      rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_right (parcel_weight_le hP g hg h w) hR).trans_eq ?_
      unfold R; ring

/-- **Lower bound for weighted sums over subsets of blocks.** There are absolute `B, ε > 0` as
follows. Let `g ≥ 0`, let the blocks be separated, each of `g`-mass at most `log 2`, and let
`F ∅ = log 2`. Suppose that, whenever `s` has block counts `b :: v`, the `g`-weighted sum of
`F / 2^card` over the sets `s ∪ {p}`, with `p ∉ s` in the block `P v.length`, is at least
`log 2 (F s / 2^|s| - ε 2^|s| / 2^(v.length))`. Then the sum of `F s ∏_{p ∈ s} g p` over some
family of sets, whose block counts have length `n` and discounted sum at most `B`, is at least
`(log 2 / 4) (2e log 2)^n (n+1)^(-3/2)`. -/
public lemma block_lower : ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ∀ (P : ℕ → Finset ℕ) (g : ℕ → ℝ)
    (F : Finset ℕ → ℝ) (n : ℕ), Separated P → (∀ p, 0 ≤ g p) →
    (∀ i, ∑ p ∈ P i, g p ≤ log 2) → F ∅ = log 2 →
    (∀ (v : List ℕ) (b : ℕ) (s : Finset ℕ), s ∈ parcel P (b :: v) →
      log 2 * (F s / 2 ^ s.card - ε * 2 ^ s.card / 2 ^ v.length) ≤
        ∑ p ∈ P v.length \ s, g p * (F (insert p s) / 2 ^ (insert p s).card)) →
    ∃ T : Finset (Finset ℕ), (∀ s ∈ T, ∃ w : List ℕ, w.length = n ∧ sizeCost w ≤ B ∧
      s ∈ parcel P w) ∧ scale n * decay n * (log 2 / 4) ≤ ∑ s ∈ T, (∏ p ∈ s, g p) * F s := by
  obtain ⟨B, hB, hb⟩ := good_chains
  let ε := log 2 / (4 * B)
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨B, ε, hB, hε, ?_⟩
  intro P g F n hP hg h hF step
  obtain ⟨S, hS, hsum⟩ := hb n
  refine ⟨S.biUnion (parcel P), ?_, ?_⟩
  · intro s hs
    obtain ⟨w,hw,hs⟩ := mem_biUnion.mp hs
    exact ⟨w, (hS w hw).1, (hS w hw).2.2.1, hs⟩
  rw [parcel_family_sum hP n S (fun w hw => (hS w hw).1)]
  calc _ = (scale n * decay n / 2) * (log 2 / 2) := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ log 2 / 2)).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun w hw => ?_
      let J (s : Finset ℕ) := F s / 2 ^ s.card
      have H := parcel_integral_ge hP g hg h J ε hε.le step w
      have hJ : log 2 / 2 ≤ J ∅ - 2 * ε * loss w := by
        have he : 2 * ε * B = log 2 / 2 := by unfold ε; field_simp; norm_num
        have hu := mul_le_mul_of_nonneg_left (hS w hw).2.2.2 (by positivity : 0 ≤ 2 * ε)
        simp only [J, hF, card_empty, pow_zero, div_one]; linarith
      rw [mul_right_comm]
      refine (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hJ (blockWeight_pos w).le).trans H) (by positivity)).trans_eq ?_
      rw [sum_mul]; refine sum_congr rfl fun s hs => ?_
      rw [show J s = F s / 2 ^ w.sum by rw [← parcel_card hP hs]]; field_simp

end

end MathlibExt.NumberTheory.DivisorInDyadicInterval
