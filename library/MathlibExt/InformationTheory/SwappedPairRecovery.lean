/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory

open Finset

private noncomputable def rowImage {I J : Type*} [Fintype I]
    (K : I → J → ℝ) (p : I → ℝ) (y : J) : ℝ :=
  ∑ i, p i * K i y

private noncomputable def swapOverlap {I : Type*} [Fintype I] (p q : I → ℝ) : ℝ :=
  ∑ z : I × I, min (p z.1 * q z.2) (q z.1 * p z.2)

private theorem pairSum {I : Type*} [Fintype I] (u v : I → ℝ) :
    (∑ z : I × I, u z.1 * v z.2) = (∑ i, u i) * ∑ j, v j := by
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, ← sum_mul]

private theorem eqTerm {I : Type*} [Fintype I] {f g : I → ℝ}
    (h : ∀ i, f i ≤ g i) (hs : ∑ i, f i = ∑ i, g i) (i : I) : f i = g i := by
  have hz := single_le_sum (f := fun j => g j - f j)
    (fun j _ => sub_nonneg.mpr (h j)) (mem_univ i)
  rw [sum_sub_distrib, hs, sub_self] at hz
  exact le_antisymm (h i) (sub_nonpos.mp hz)

private theorem overlapStep {I J : Type*} [Fintype I] [Fintype J]
    (p q : I → ℝ) (K : I → J → ℝ)
    (hK : ∀ i y, 0 ≤ K i y) (Kn : ∀ i, ∑ y, K i y = 1) :
    swapOverlap p q ≤ swapOverlap (rowImage K p) (rowImage K q) ∧
      (swapOverlap p q = swapOverlap (rowImage K p) (rowImage K q) →
        ∀ i j y, 0 < K i y → 0 < K j y → p i * q j = q i * p j) := by
  classical
  let W (i : I × I) (y : J × J) := K i.1 y.1 * K i.2 y.2
  let m (i : I × I) := min (p i.1 * q i.2) (q i.1 * p i.2)
  let M (y : J × J) := ∑ i, m i * W i y
  let N (y : J × J) := min (rowImage K p y.1 * rowImage K q y.2)
    (rowImage K q y.1 * rowImage K p y.2)
  have w₀ (i : I × I) (y : J × J) : 0 ≤ W i y := mul_nonneg (hK ..) (hK ..)
  have wn (i : I × I) : ∑ y, W i y = 1 := by
    change (∑ y : J × J, K i.1 y.1 * K i.2 y.2) = 1
    rw [pairSum, Kn, Kn, one_mul]
  have mass (u v : I → ℝ) (y : J × J) :
      (∑ i : I × I, (u i.1 * v i.2) * W i y) =
        rowImage K u y.1 * rowImage K v y.2 := by
    calc
      _ = ∑ i : I × I, (u i.1 * K i.1 y.1) * (v i.2 * K i.2 y.2) := by
        apply sum_congr rfl
        intro i _
        dsimp [W]
        ring
      _ = _ := pairSum (fun i => u i * K i y.1) (fun i => v i * K i y.2)
  have below (y : J × J) : M y ≤ N y := by
    apply le_min
    · rw [← mass p q y]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (w₀ i y)
    · rw [← mass q p y]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (min_le_right _ _) (w₀ i y)
  have total : ∑ y, M y = swapOverlap p q := by
    change (∑ y, ∑ i, m i * W i y) = _
    rw [sum_comm]
    simp only [← mul_sum, wn, mul_one]
    rfl
  constructor
  · rw [← total]
    exact sum_le_sum fun y _ => below y
  · intro equal
    have allEq : ∀ y, M y = N y :=
      eqTerm below (total.trans equal)
    have side (i j : I) (y : J) (hi : 0 < K i y) (hj : 0 < K j y) :
        p i * q j ≤ q i * p j := by
      have diag : M (y, y) = rowImage K p y * rowImage K q y := by
        simpa [N, mul_comm] using allEq (y, y)
      have hs : (∑ r : I × I, m r * W r (y, y)) =
          ∑ r : I × I, (p r.1 * q r.2) * W r (y, y) :=
        diag.trans (mass p q (y, y)).symm
      have h := eqTerm (f := fun r : I × I => m r * W r (y, y))
        (g := fun r => (p r.1 * q r.2) * W r (y, y))
        (fun r => mul_le_mul_of_nonneg_right (min_le_left _ _) (w₀ r _)) hs (i, j)
      have he : min (p i * q j) (q i * p j) = p i * q j :=
        mul_right_cancel₀ (mul_pos hi hj).ne' h
      exact he ▸ min_le_right (p i * q j) (q i * p j)
    intro i j y hi hj
    exact le_antisymm (side i j y hi hj) (by
      simpa only [mul_comm] using side j i y hj hi)

private theorem recoverFromSharedOutputs {I J : Type*} [Fintype I] [Fintype J]
    (p q : I → ℝ) (K : I → J → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (pn : ∑ i, p i = 1) (qn : ∑ i, q i = 1)
    (hK : ∀ i y, 0 ≤ K i y) (Kn : ∀ i, ∑ y, K i y = 1)
    (shared : ∀ i j y, 0 < K i y → 0 < K j y → p i * q j = q i * p j) :
    ∃ R : J → I → ℝ, (∀ y i, 0 ≤ R y i) ∧ (∀ y, ∑ i, R y i = 1) ∧
      rowImage R (rowImage K p) = p ∧ rowImage R (rowImage K q) = q := by
  classical
  let A := rowImage K p
  let B := rowImage K q
  let R (y : J) (i : I) :=
    if A y + B y = 0 then (p i + q i) / 2
    else (p i + q i) * K i y / (A y + B y)
  have A₀ (y : J) : 0 ≤ A y := sum_nonneg fun i _ => mul_nonneg (hp i) (hK i y)
  have B₀ (y : J) : 0 ≤ B y := sum_nonneg fun i _ => mul_nonneg (hq i) (hK i y)
  have R₀ (y : J) (i : I) : 0 ≤ R y i := by
    dsimp only [R]
    split
    · exact div_nonneg (add_nonneg (hp i) (hq i)) (by norm_num)
    · exact div_nonneg (mul_nonneg (add_nonneg (hp i) (hq i)) (hK i y))
        (add_nonneg (A₀ y) (B₀ y))
  have Rn (y : J) : ∑ i, R y i = 1 := by
    by_cases hz : A y + B y = 0
    · simp only [R, ite_eq_left hz, ← sum_div, sum_add_distrib, pn, qn]
      norm_num
    · simp only [R, ite_eq_right hz, ← sum_div, add_mul, sum_add_distrib]
      exact div_self hz
  have cross (i : I) (y : J) (hi : 0 < K i y) : A y * q i = B y * p i := by
    change (∑ j, p j * K j y) * q i = (∑ j, q j * K j y) * p i
    rw [sum_mul, sum_mul]
    apply sum_congr rfl
    intro j _
    by_cases h : K j y = 0
    · simp [h]
    · have e := shared j i y (lt_of_le_of_ne (hK j y) (Ne.symm h)) hi
      calc
        _ = (p j * q i) * K j y := by ring
        _ = _ := by rw [e]; ring
  have balance (i : I) (y : J) :
      A y * R y i = p i * K i y ∧ B y * R y i = q i * K i y := by
    by_cases hz : A y + B y = 0
    · have za : A y = 0 := by linarith [A₀ y, B₀ y]
      have zb : B y = 0 := by linarith
      have ep : p i * K i y ≤ A y :=
        single_le_sum (f := fun j => p j * K j y)
          (fun j _ => mul_nonneg (hp j) (hK j y)) (mem_univ i)
      have eq' : q i * K i y ≤ B y :=
        single_le_sum (f := fun j => q j * K j y)
          (fun j _ => mul_nonneg (hq j) (hK j y)) (mem_univ i)
      rw [za] at ep
      rw [zb] at eq'
      rw [za, zb, zero_mul]
      exact ⟨le_antisymm (mul_nonneg (hp i) (hK i y)) ep,
        le_antisymm (mul_nonneg (hq i) (hK i y)) eq'⟩
    · by_cases h : K i y = 0
      · simp [R, hz, h]
      · have e := cross i y (lt_of_le_of_ne (hK i y) (Ne.symm h))
        simp only [R, ite_eq_right hz]
        constructor <;> field_simp [hz] <;> nlinarith only [e]
  refine ⟨R, R₀, Rn, ?_, ?_⟩
  · funext i
    change (∑ y, A y * R y i) = p i
    rw [sum_congr rfl (fun y _ => (balance i y).1), ← mul_sum, Kn, mul_one]
  · funext i
    change (∑ y, B y * R y i) = q i
    rw [sum_congr rfl (fun y _ => (balance i y).2), ← mul_sum, Kn, mul_one]

/-- **The swapped-pair overlap detects loss of a binary experiment.**
Let $p,q$ be probability vectors on a finite set and $K$ a channel (a nonnegative matrix whose
rows sum to one) to another finite set, with output laws $A=pK$ and $B=qK$. Let $e$ be half the
sum, over ordered pairs $(i,j)$, of the smaller of $p_iq_j$ and $q_ip_j$, and let $f$ be the
same quantity for $A$ and $B$. Then $e\le f$. Equality holds exactly when a single reverse
channel $R$ satisfies $AR=p$ and $BR=q$. Zero entries and outputs unused by both laws are
allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author
edition of August 16, 2024, Exercise III.30, pp. 337–338, gives the swapped product
hypotheses and asks for their Stein and Chernoff exponents. The inequality $e\le f$ and the
"if" direction of the equality criterion follow from (7.3), p. 116, and the data-processing
inequality, Theorem 7.4, (7.15), p. 120, applied to the product channel. The "only if"
direction, that equality yields a reverse channel, is proved here; neither asymptotic exponent
is asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem swapped_pair_recovery {X Y : Type*} [Fintype X] [Fintype Y]
    (p q : X → ℝ) (K : X → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (pn : ∑ i, p i = 1) (qn : ∑ i, q i = 1)
    (hK : ∀ i y, 0 ≤ K i y) (Kn : ∀ i, ∑ y, K i y = 1) :
    let A := fun y => ∑ i, p i * K i y
    let B := fun y => ∑ i, q i * K i y
    let e := (∑ z : X × X, min (p z.1 * q z.2) (q z.1 * p z.2)) / 2
    let f := (∑ z : Y × Y, min (A z.1 * B z.2) (B z.1 * A z.2)) / 2
    e ≤ f ∧ (e = f ↔ ∃ R : Y → X → ℝ,
      (∀ y i, 0 ≤ R y i) ∧ (∀ y, ∑ i, R y i = 1) ∧
      (fun i => ∑ y, A y * R y i) = p ∧ (fun i => ∑ y, B y * R y i) = q) := by
  intro A B e f
  obtain ⟨mono, shared⟩ := overlapStep p q K hK Kn
  have changeScale : e = f ↔ swapOverlap p q = swapOverlap A B := by
    change swapOverlap p q / 2 = swapOverlap A B / 2 ↔ _
    constructor <;> intro h <;> linarith
  refine ⟨div_le_div_of_nonneg_right mono (by norm_num), ?_⟩
  constructor
  · intro h
    exact recoverFromSharedOutputs p q K hp hq pn qn hK Kn (shared (changeScale.mp h))
  · rintro ⟨R, hR, Rn, hP, hQ⟩
    change rowImage R A = p at hP
    change rowImage R B = q at hQ
    have back := (overlapStep A B R hR Rn).1
    rw [hP, hQ] at back
    exact changeScale.mpr (le_antisymm mono back)

end InformationTheory
