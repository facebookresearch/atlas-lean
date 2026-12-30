/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Local moments of shifted residue tests

At a modulus of size `r`, subtract the indicator of each active residue from `1/r`.
In a uniform sample missing at most one residue, the first moment comes mainly
from any omitted active residue. The mixed second moment comes mainly from
common active residues still in the sample.
-/

open Finset
open scoped BigOperators

namespace MathlibExt.NumberTheory.GapCover

noncomputable section

variable {ι α Ω : Type*} [DecidableEq α]

/-- Sum of `1/r` minus the indicator of the residue `a j` over indices `j ∈ U`. -/
@[expose] public def shiftTest (r : ℝ) (a : ι → α) (U : Finset ι) (x : α) : ℝ :=
  ∑ j ∈ U, (1 / r - if x = a j then 1 else 0)

/-- If `r ≥ 1`, each term of the shifted test has absolute value at most one,
so the absolute value of the test is at most the number of active indices. -/
public lemma abs_shiftTest_le {r : ℝ} (hr : 1 ≤ r) (a : ι → α) (U : Finset ι) (x : α) :
    |shiftTest r a U x| ≤ U.card := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  have h : 1 / r ≤ 1 := (div_le_self (by norm_num) hr)
  have h' : 0 ≤ 1 / r := by have : 0 < r := by linarith
                            positivity
  simpa using sum_le_card_nsmul U (fun j => |1 / r - if x = a j then (1 : ℝ) else 0|) 1
    (fun j _ => by split <;> rw [abs_le] <;> constructor <;> linarith)

variable [DecidableEq ι] [Fintype Ω]

/-- The contribution of active indices in `U` and `V` to the linear term of the
local weight. Each index in `B` contributes `1/r` for each set containing it.
Outside `B` only indices common to both sets contribute, each with weight `1/r`. -/
@[expose] public def shiftLoad (r : ℝ) (B U V : Finset ι) : ℝ :=
  (∑ i ∈ U, if i ∈ B then 1 / r else 0) +
  (∑ i ∈ V, if i ∈ B then 1 / r else 0) +
  ∑ i ∈ U, if i ∈ V ∧ i ∉ B then 1 / r else 0

private def hit (v : Ω → α) (a : ι → α) (j : ι) (x : Ω) : ℝ :=
  if v x = a j then 1 else 0

private lemma hit_mean {v : Ω → α} (hv : Function.Injective v)
    {a : ι → α} {B : Finset ι} (hB : ∀ j, j ∈ B ↔ a j ∉ Set.range v) (j : ι) :
    𝔼 x, hit v a j x = if j ∈ B then 0 else 1 / (Fintype.card Ω : ℝ) := by
  classical
  rw [Fintype.expect_eq_sum_div_card]
  unfold hit
  rw [sum_ite_zero _ _ (fun x _ y _ hx hy => hv (hx.trans hy.symm))]
  simp only [mem_univ, true_and]
  by_cases h : j ∈ B
  · simp [h, show ¬∃ x, v x = a j from (hB j).mp h]
  · have ht : ∃ x, v x = a j := by simpa [hB] using h
    simp [h, ht]

private lemma reciprocal_gap {r n : ℝ} (hr : 2 ≤ r) (hn : r - 1 ≤ n) (hn' : n ≤ r) :
    1 / n ≤ 2 / r ∧ |1 / n - 1 / r| ≤ 2 / r ^ 2 := by
  have hp : 0 < n := by linarith
  have hq : 0 < r := by linarith
  have h : 1 / n ≤ 2 / r := (div_le_div_iff₀ hp hq).mpr (by linarith)
  refine ⟨h, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hp hn'))]
  field_simp
  nlinarith

private lemma sum_error {β : Type*} (s : Finset β) (f g : β → ℝ) {c : ℝ}
    (h : ∀ i ∈ s, |f i - g i| ≤ c) :
    |∑ i ∈ s, f i - ∑ i ∈ s, g i| ≤ s.card * c := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (by simpa only [nsmul_eq_mul] using sum_le_card_nsmul s _ c h)

variable [Nonempty Ω] {r : ℝ} {v : Ω → α} {a : ι → α} {B : Finset ι}

private lemma first_moment (hr : 2 ≤ r) (hn : r - 1 ≤ Fintype.card Ω)
    (hn' : (Fintype.card Ω : ℝ) ≤ r) (hv : Function.Injective v)
    (hB : ∀ j, j ∈ B ↔ a j ∉ Set.range v) (U : Finset ι) :
    |(𝔼 x, shiftTest r a U (v x)) - ∑ j ∈ U, if j ∈ B then 1 / r else 0| ≤
      U.card * (2 / r ^ 2) := by
  unfold shiftTest
  rw [expect_sum_comm]
  apply sum_error
  intro j _
  rw [expect_sub_distrib, Fintype.expect_const]
  change |(1 / r - 𝔼 x, hit v a j x) - _| ≤ _
  rw [hit_mean hv hB j]
  by_cases h : j ∈ B
  · simp only [h, ite_true, sub_zero, sub_self, abs_zero]
    positivity
  · simp only [h, ite_false, sub_zero]
    rw [abs_sub_comm]
    exact (reciprocal_gap hr hn hn').2

omit [DecidableEq ι] in
private lemma hit_bounds (hr : 2 ≤ r) (hn : r - 1 ≤ Fintype.card Ω)
    (hn' : (Fintype.card Ω : ℝ) ≤ r) (hv : Function.Injective v)
    (hB : ∀ j, j ∈ B ↔ a j ∉ Set.range v) (j : ι) :
    0 ≤ 𝔼 x, hit v a j x ∧ 𝔼 x, hit v a j x ≤ 2 / r := by
  classical
  have hp : 0 < r := by linarith
  rw [hit_mean hv hB]
  split
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨by positivity, (reciprocal_gap hr hn hn').1⟩

private lemma pair_moment (hr : 2 ≤ r) (hn : r - 1 ≤ Fintype.card Ω)
    (hn' : (Fintype.card Ω : ℝ) ≤ r) (hv : Function.Injective v) (ha : Function.Injective a)
    (hB : ∀ j, j ∈ B ↔ a j ∉ Set.range v) (i j : ι) :
    |(𝔼 x, (1 / r - hit v a i x) * (1 / r - hit v a j x)) -
      (if j = i ∧ i ∉ B then 1 / r else 0)| ≤ 7 / r ^ 2 := by
  have hp : 0 < r := by linarith
  have hh : |(𝔼 x, hit v a i x * hit v a j x) -
      (if j = i ∧ i ∉ B then 1 / r else 0)| ≤ 2 / r ^ 2 := by
    by_cases h : j = i
    · subst j
      have hsq (x : Ω) : hit v a i x * hit v a i x = hit v a i x := by
        unfold hit
        split <;> simp
      simp_rw [hsq, hit_mean hv hB i]
      by_cases hi : i ∈ B
      · simp only [hi, not_true_eq_false, and_false, ite_true, ite_false, sub_self, abs_zero]
        positivity
      · simpa [hi] using (reciprocal_gap hr hn hn').2
    · have he (x : Ω) : hit v a i x * hit v a j x = 0 := by
        unfold hit
        split_ifs with hx hy
        · exact (h (ha (hy.symm.trans hx))).elim
        all_goals simp
      simp only [he, h, false_and, ite_false, Fintype.expect_const, sub_self, abs_zero]
      positivity
  have hi := hit_bounds hr hn hn' hv hB i
  have hj := hit_bounds hr hn hn' hv hB j
  have cost {y : ℝ} (hy : 0 ≤ y ∧ y ≤ 2 / r) : 0 ≤ 1 / r * y ∧ 1 / r * y ≤ 2 / r ^ 2 :=
    ⟨mul_nonneg (by positivity) hy.1, (mul_le_mul_of_nonneg_left hy.2 (by positivity :
      0 ≤ 1 / r)).trans_eq (by ring)⟩
  simp_rw [sub_mul, mul_sub, expect_sub_distrib, Fintype.expect_const, ← mul_expect, ← expect_mul]
  rw [mul_comm (𝔼 x, hit v a i x), div_mul_div_comm, one_mul, ← sq, abs_le]
  rw [abs_le] at hh
  obtain ⟨hi₀, hi₁⟩ := cost hi
  obtain ⟨hj₀, hj₁⟩ := cost hj
  simp only [div_eq_mul_inv] at hi₀ hi₁ hj₀ hj₁ hh ⊢
  constructor <;> linarith [show 0 ≤ (r ^ 2)⁻¹ by positivity]

private lemma second_moment (hr : 2 ≤ r) (hn : r - 1 ≤ Fintype.card Ω)
    (hn' : (Fintype.card Ω : ℝ) ≤ r) (hv : Function.Injective v) (ha : Function.Injective a)
    (hB : ∀ j, j ∈ B ↔ a j ∉ Set.range v) (U V : Finset ι) :
    |(𝔼 x, shiftTest r a U (v x) * shiftTest r a V (v x)) -
      ∑ i ∈ U, if i ∈ V ∧ i ∉ B then 1 / r else 0| ≤
      U.card * (V.card * (7 / r ^ 2)) := by
  simp only [shiftTest, sum_mul_sum, expect_sum_comm]
  apply sum_error
  intro i _
  have h := sum_error V _ _ (fun j _ => pair_moment hr hn hn' hv ha hB i j)
  have eq : (∑ j ∈ V, if j = i ∧ i ∉ B then 1 / r else 0) =
      if i ∈ V ∧ i ∉ B then 1 / r else 0 := by
    by_cases hi : i ∈ B <;> simp [hi]
  rw [eq] at h
  exact h

omit [DecidableEq ι] in
private lemma test_average (hr : 2 ≤ r) (hn : r - 1 ≤ Fintype.card Ω)
    (hn' : (Fintype.card Ω : ℝ) ≤ r) (hv : Function.Injective v)
    (hB : ∀ j, j ∈ B ↔ a j ∉ Set.range v) (U : Finset ι) :
    𝔼 x, |shiftTest r a U (v x)| ≤ U.card * (3 / r) := by
  classical
  have hp : 0 < r := by linarith
  refine (expect_le_expect (fun x _ => abs_sum_le_sum_abs _ U)).trans ?_
  rw [expect_sum_comm]
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro j _
  have h (x : Ω) : |1 / r - hit v a j x| ≤ 1 / r + hit v a j x := by
    rw [abs_le]
    have h₁ : 0 ≤ hit v a j x := by unfold hit; split <;> norm_num
    constructor <;> linarith [show 0 < 1 / r by positivity]
  refine (expect_le_expect (s := univ) (fun x _ => h x)).trans ?_
  rw [expect_add_distrib, Fintype.expect_const]
  exact (add_le_add le_rfl (hit_bounds hr hn hn' hv hB j).2).trans_eq (by ring)

omit [DecidableEq ι] in
private lemma load_component {k : ℝ} (hr : 0 < r) (U : Finset ι) (hU : (U.card : ℝ) ≤ k)
    (p : ι → Prop) [DecidablePred p] :
    (∑ i ∈ U, if p i then 1 / r else 0) ∈ Set.Icc (0 : ℝ) (k / r) := by
  constructor
  · apply sum_nonneg
    intro i _
    split <;> positivity
  · refine (sum_le_card_nsmul U _ (1 / r) (by intro i _; split <;> simp [hr.le])).trans ?_
    rw [nsmul_eq_mul, ← mul_div_assoc, mul_one]
    gcongr

private lemma combine_moments {t x y z u v w : ℝ} (ht : 0 ≤ t) (ht' : 100 * t ≤ 1)
    (hu : u ∈ Set.Icc (0 : ℝ) t) (hv : v ∈ Set.Icc (0 : ℝ) t)
    (hw : w ∈ Set.Icc (0 : ℝ) t)
    (hx : |x - u| ≤ 2 * t ^ 2) (hy : |y - v| ≤ 2 * t ^ 2) (hz : |z - w| ≤ 7 * t ^ 2) :
    0 ≤ u + v + w ∧
    Real.exp (u + v + w - 100 * t ^ 2) ≤ 1 + x + y + z ∧
    |x| + |y| + |z| ≤ u + v + w + 100 * t ^ 2 := by
  obtain ⟨hu₀, hu₁⟩ := hu
  obtain ⟨hv₀, hv₁⟩ := hv
  obtain ⟨hw₀, hw₁⟩ := hw
  refine ⟨by linarith, ?_, ?_⟩
  · have h : |u + v + w - 100 * t ^ 2| ≤ 3 * t := by
      rw [abs_le]
      constructor <;> nlinarith
    have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h.trans (by linarith)))).2
    have hs := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
    linarith [(abs_le.mp hx).1, (abs_le.mp hy).1, (abs_le.mp hz).1, sq_nonneg t]
  · have hu' : |x| ≤ 2 * t ^ 2 + u := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
    have hv' : |y| ≤ 2 * t ^ 2 + v := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hy).1, (abs_le.mp hy).2]
    have hw' : |z| ≤ 7 * t ^ 2 + w := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hz).1, (abs_le.mp hz).2]
    linarith [sq_nonneg t]

/-- For injective roots and a nonempty finite injective sample of size between `r - 1` and `r`,
let `B` index exactly the missed roots. Suppose the root indices and values have decidable
equality, `k ≥ 1` bounds both active set sizes, and `100 k ≤ r`. The load is nonnegative.
The mean product of the two tests after adding one to each is at least the exponential of
the load minus `100 (k/r)²` in the exponent. The absolute first and mixed moments sum to at
most the load plus this error. Taking absolute values before averaging instead
gives an upper bound of `10 k²/r`. -/
public theorem shiftGram {k : ℝ} (hk : 1 ≤ k) (hr : 100 * k ≤ r)
    (hn : r - 1 ≤ Fintype.card Ω) (hn' : (Fintype.card Ω : ℝ) ≤ r)
    (hv : Function.Injective v) (ha : Function.Injective a)
    (hB : ∀ j, j ∈ B ↔ a j ∉ Set.range v) (U V : Finset ι)
    (hU : (U.card : ℝ) ≤ k) (hV : (V.card : ℝ) ≤ k) :
    let X := fun x => shiftTest r a U (v x)
    let Y := fun x => shiftTest r a V (v x)
    0 ≤ shiftLoad r B U V ∧
    Real.exp (shiftLoad r B U V - 100 * (k / r) ^ 2) ≤
      1 + (𝔼 x, X x) + (𝔼 x, Y x) + (𝔼 x, X x * Y x) ∧
    |𝔼 x, X x| + |𝔼 x, Y x| + |𝔼 x, X x * Y x| ≤ shiftLoad r B U V + 100 * (k / r) ^ 2 ∧
    (𝔼 x, |X x|) + (𝔼 x, |Y x|) + (𝔼 x, |X x * Y x|) ≤ 10 * k ^ 2 / r := by
  intro X Y
  have hp : 0 < r := by linarith
  have hk' : 0 < k := by linarith
  have hr' : 2 ≤ r := by linarith
  have he (S : Finset ι) (hS : (S.card : ℝ) ≤ k) : (S.card : ℝ) ≤ k ^ 2 := by nlinarith
  have hg := combine_moments (t := k / r) (by positivity)
    (by rw [← mul_div_assoc, div_le_iff₀ hp]; linarith)
    (load_component hp U hU (· ∈ B)) (load_component hp V hV (· ∈ B))
    (load_component hp U hU (fun i => i ∈ V ∧ i ∉ B))
    ((first_moment hr' hn hn' hv hB U).trans
      ((mul_le_mul_of_nonneg_right (he U hU) (by positivity : 0 ≤ 2 / r ^ 2)).trans_eq (by ring)))
    ((first_moment hr' hn hn' hv hB V).trans
      ((mul_le_mul_of_nonneg_right (he V hV) (by positivity : 0 ≤ 2 / r ^ 2)).trans_eq (by ring)))
    ((second_moment hr' hn hn' hv ha hB U V).trans (calc
      _ ≤ k * (k * (7 / r ^ 2)) := by gcongr
      _ = 7 * (k / r) ^ 2 := by ring))
  refine ⟨hg.1, hg.2.1, hg.2.2, ?_⟩
  have hX : 𝔼 x, |X x| ≤ k * (3 / r) :=
    (test_average hr' hn hn' hv hB U).trans (by gcongr)
  have hY : 𝔼 x, |Y x| ≤ k * (3 / r) :=
    (test_average hr' hn hn' hv hB V).trans (by gcongr)
  have hXY : 𝔼 x, |X x * Y x| ≤ k * (k * (3 / r)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hY hk'.le)
    rw [mul_expect]
    apply expect_le_expect
    intro x _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_shiftTest_le (by linarith : 1 ≤ r) a U _).trans hU)
      (abs_nonneg _)
  refine (add_le_add (add_le_add hX hY) hXY).trans ?_
  field_simp
  nlinarith

end

end MathlibExt.NumberTheory.GapCover
