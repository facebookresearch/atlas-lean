/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset Filter
open scoped Topology

private noncomputable def entropy {Y : Type*} [Fintype Y] (p : Y → ℝ) := ∑ y, negMulLog (p y)

private lemma mixtureDefect {Y : Type*} [Fintype Y] (p q : Y → ℝ) (hp : ∀ y, 0 ≤ p y)
    (hq : ∀ y, 0 ≤ q y) (pn : ∑ y, p y = 1) (qn : ∑ y, q y = 1) :
    let h := entropy (fun y => (p y+q y)/2)-(entropy p+entropy q)/2
    0 ≤ h ∧ h≤log 2 := by
  intro h
  have split y : negMulLog ((p y+q y)/2) = negMulLog (p y+q y)/2 + (p y+q y)*log 2/2 := by
    rw [div_eq_inv_mul,negMulLog_mul]; simp [negMulLog_def,log_inv]; ring
  have lower y : (negMulLog (p y)+negMulLog (q y))/2 ≤ negMulLog ((p y+q y)/2) := by
    have hh := concaveOn_negMulLog.2 (hp y) (hq y) (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ)+1/2=1)
    simp only [smul_eq_mul] at hh; convert hh using 1 <;> ring_nf
  have sub x y (hx : 0 ≤ x) (hy : 0 ≤ y) : negMulLog (x+y) ≤ negMulLog x+negMulLog y := by
    rcases hx.eq_or_lt with e|e; · simp [← e]
    rcases hy.eq_or_lt with f|f; · simp [← f]
    have h1 := mul_le_mul_of_nonneg_left (log_le_log e (by linarith : x≤x+y)) hx
    have h2 := mul_le_mul_of_nonneg_left (log_le_log f (by linarith : y≤x+y)) hy
    simp only [negMulLog_def]; nlinarith
  have u y : negMulLog ((p y+q y)/2) ≤ (negMulLog (p y)+negMulLog (q y))/2 + (p y+q y)*log 2/2 := by
    rw [split]; linarith [sub _ _ (hp y) (hq y)]
  have lo := sum_le_sum (s := univ) fun y _ => lower y
  have hi := sum_le_sum (s := univ) fun y _ => u y
  simp only [sum_add_distrib,← sum_div,← sum_mul,pn,qn] at hi lo
  dsimp [h,entropy]; constructor <;> linarith

/-- **Hiding one fair channel selector costs at most one bit per block.**
A fair independent switch chooses one of two finite channels for the entire observation.
For any input law, the mutual information of the mixed channel differs from the average
of the two separate informations by at most $\log 2$ nats, regardless of alphabet size.
Consequently, for a sequence of finite block experiments with common inputs in each pair,
if the per-letter informations converge separately, the mixed per-letter information tends
to their arithmetic mean. Mutual information here is output entropy less mean row entropy;
no positivity of individual cells or independence of the letters is required.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part IV, Exercise IV.18, (IV.5), p. 465, for the channel with a hidden fair
selector; the bound of one bit per block and the limit of the normalized informations are proved
here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem hidden_selector_information {X Y : ℕ → Type*} [∀ n, Fintype (X n)]
    [∀ n, Fintype (Y n)] (p : (n : ℕ) → X n → ℝ) (K L : (n : ℕ) → X n → Y n → ℝ)
    (hp : ∀ n x, 0 ≤ p n x) (pn : ∀ n, ∑ x, p n x = 1)
    (k0 : ∀ n x y, 0 ≤ K n x y) (kn : ∀ n x, ∑ y, K n x y = 1)
    (l0 : ∀ n x y, 0 ≤ L n x y) (ln : ∀ n x, ∑ y, L n x y = 1) :
    let M := fun n x y => (K n x y + L n x y) / 2
    let I := fun n (W : X n → Y n → ℝ) =>
      (∑ y, negMulLog (∑ x, p n x * W x y)) - ∑ x, p n x * ∑ y, negMulLog (W x y)
    (∀ n, |I n (M n) - (I n (K n) + I n (L n)) / 2| ≤ log 2) ∧ ∀ a b : ℝ,
      Tendsto (fun n => I n (K n) / (n : ℝ)) atTop (𝓝 a) →
      Tendsto (fun n => I n (L n) / (n : ℝ)) atTop (𝓝 b) →
      Tendsto (fun n => I n (M n) / (n : ℝ)) atTop (𝓝 ((a + b) / 2)) := by
  intro M I
  have bd n : |I n (M n)-(I n (K n)+I n (L n))/2| ≤ log 2 := by
    let out := fun (W : X n → Y n → ℝ) y => ∑ x, p n x*W x y
    have norm W (h : ∀ x, ∑ y,W x y=1) : ∑ y,out W y=1 := by
      dsimp [out]
      rw [sum_comm]
      simp_rw [← mul_sum,h,mul_one,pn]
    have op W (h : ∀ x y, 0 ≤ W x y) y : 0 ≤ out W y :=
      sum_nonneg fun x _ => mul_nonneg (hp _ _) (h _ _)
    have marg := mixtureDefect (out (K n)) (out (L n)) (op _ (k0 n)) (op _ (l0 n))
      (norm _ (kn n)) (norm _ (ln n))
    have oe : out (M n)=fun y => (out (K n) y+out (L n) y)/2 := by
      funext y; dsimp only [out,M]; simp_rw [mul_div_assoc',mul_add,← sum_div,sum_add_distrib]
    let row := fun x => entropy (M n x)-(entropy (K n x)+entropy (L n x))/2
    have rd x : 0 ≤ row x ∧ row x≤log 2 := mixtureDefect _ _ (k0 n x) (l0 n x) (kn n x) (ln n x)
    have lo := sum_nonneg (s := univ) fun x _ => mul_nonneg (hp n x) (rd x).1
    have hi := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (rd x).2 (hp n x)
    rw [← sum_mul,pn,one_mul] at hi
    have ex : (∑ x, p n x*row x) = (∑ x, p n x*entropy (M n x))-
        ((∑ x, p n x*entropy (K n x))+(∑ x, p n x*entropy (L n x)))/2 := by
      dsimp only [row]
      simp_rw [mul_sub,mul_div_assoc',mul_add,sum_sub_distrib,← sum_div,sum_add_distrib]
    rw [ex] at lo hi
    change |(entropy (out (M n))-(∑ x, p n x*entropy (M n x)))-
      ((entropy (out (K n))-(∑ x, p n x*entropy (K n x)))+
      (entropy (out (L n))-(∑ x, p n x*entropy (L n x))))/2| ≤ log 2
    rw [oe]
    exact abs_le.mpr ⟨by linarith [marg.1],by linarith [marg.2]⟩
  refine ⟨bd,?_⟩; intro a b ha hb
  have lim := (ha.add hb).div_const 2
  have z : Tendsto (fun n : ℕ => log 2/(n:ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have lm := lim.sub z; have lp := lim.add z; rw [sub_zero] at lm; rw [add_zero] at lp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lm lp
  all_goals
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h := abs_le.mp (bd n)
    have h0 : 0<(n:ℝ) := Nat.cast_pos.mpr hn
    field_simp; linarith [h.1,h.2]

end InformationTheory
