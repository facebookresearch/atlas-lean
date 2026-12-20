/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import MathlibExt.Probability.IIDRepeatProbability
import MathlibExt.InformationTheory.GallagerExponent

namespace InformationTheory

open Real Finset
open MathlibExt.InformationTheory.GallagerExponent (sum_toReal_eq_one)

private theorem miss_bound (m : ℕ) {w g γ : ℝ} (hw : w ∈ Set.Icc 0 1) (hg : g ∈ Set.Icc 0 1)
    (hγ : 0 < γ) (hle : g ≤ γ * w) : (1-w)^m ≤ exp (-(m:ℝ)/γ) + (1-g) := by
  have h1 : 1-w ≤ exp (-w) := by linarith [add_one_le_exp (-w)]
  have hex : (m:ℝ) * (-w) ≤ g * (-(m:ℝ)/γ) := by
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hγ).mpr (hle.trans_eq (mul_comm γ w)))
      (Nat.cast_nonneg m)
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  have hc := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-(m:ℝ)/γ))
    (sub_nonneg.mpr hg.2) hg.1 (by ring : 1-g+g=1)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at hc
  calc (1-w)^m ≤ (exp (-w))^m := pow_le_pow_left₀ (sub_nonneg.mpr hw.2) h1 _
       _ = _ := (exp_nat_mul _ _).symm
       _ ≤ _ := exp_le_exp.mpr hex
       _ ≤ _ := hc
       _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hg.2 (exp_pos (-(m:ℝ)/γ)).le]

/-- **Random coding bound for excess distortion.** Fix a finite-alphabet source law, a test
channel, a distortion threshold $D$, and $M\ge1$. There is a deterministic $M$-message code
whose excess-distortion probability, simultaneously for every $\gamma>0$, is at most
$e^{-M/\gamma}+\Pr\{d(X,Y)>D\text{ or }i(X;Y)>\ln\gamma\}$ under the test-channel joint law.
The information-density threshold is expressed by comparing the conditional output mass with
$\gamma$ times the output marginal, so zero atoms require no logarithm convention.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §25.1.2, Theorem 25.3, p. 496, specialized to finite alphabets.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem exists_excess_distortion_code {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (W : X → PMF Y) (d : X → Y → ℝ) (D : ℝ) (M : ℕ) (hM : 0 < M) :
    ∃ (f : X → Fin M) (c : Fin M → Y), ∀ γ : ℝ, 0 < γ →
      (∑ x, if D < d x (c (f x)) then (p x).toReal else 0) ≤ exp (-(M:ℝ)/γ) +
        ∑ x, (p x).toReal * ∑ y, if D < d x y ∨ γ * ((p.bind W) y).toReal < (W x y).toReal
          then (W x y).toReal else 0 := by
  classical
  let q := p.bind W
  let P := q.iidTuple M
  have : Nonempty Y := q.support_nonempty.to_type
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  let F := fun (C : Fin M → Y) (x : X) => ∀ j, D < d x (C j)
  let cost := fun C : Fin M → Y => ∑ x, if F C x then (p x).toReal else 0
  obtain ⟨c,_,hc⟩ := exists_min_image (univ : Finset (Fin M → Y)) cost univ_nonempty
  have hmin (x : X) := exists_min_image (univ : Finset (Fin M)) (fun j => d x (c j)) univ_nonempty
  choose f _ hf using hmin
  have herr (x : X) : D < d x (c (f x)) ↔ F c x :=
    ⟨fun h j => h.trans_le (hf x j (mem_univ j)), fun h => h (f x)⟩
  let bad := fun x => ∑ y, if D < d x y then (q y).toReal else 0
  have hrow (x : X) : (∑ C, if F C x then (P C).toReal else 0) = (bad x)^M := by
    rw [Fintype.sum_pow]
    refine sum_congr rfl fun C _ => ?_
    simp only [P, PMF.iidTuple_apply, ENNReal.toReal_prod, Fintype.prod_ite_zero, F]
    by_cases h : ∀ j, D < d x (C j) <;> simp [h]
  have havg : cost c ≤ ∑ x, (p x).toReal * (bad x)^M := calc
    _ = ∑ C, (P C).toReal * cost c := by rw [← sum_mul, sum_toReal_eq_one, one_mul]
    _ ≤ ∑ C, (P C).toReal * cost C := sum_le_sum fun C hC =>
      mul_le_mul_of_nonneg_left (hc C hC) ENNReal.toReal_nonneg
    _ = _ := by
      simp only [cost, mul_sum, mul_ite, mul_zero]; rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← hrow, mul_sum]; apply sum_congr rfl; intro C _; split <;> simp_all [mul_comm]
  refine ⟨f,c,fun γ hγ => ?_⟩
  let good := fun x => ∑ y, if d x y ≤ D ∧ (W x y).toReal ≤ γ * (q y).toReal
      then (W x y).toReal else 0
  have rowbound (x : X) : (bad x)^M ≤ exp (-(M:ℝ)/γ) + (1-good x) := by
    let w := ∑ y, if d x y ≤ D then (q y).toReal else 0
    have hwb : w + bad x = 1 := by
      rw [← sum_toReal_eq_one q, ← sum_add_distrib]; apply sum_congr rfl; intro y _
      by_cases h : d x y ≤ D
      · simp [h, not_lt.mpr h]
      · simp [h, lt_of_not_ge h]
    have hb0 : 0 ≤ bad x := sum_nonneg fun y _ => by split <;> positivity
    have hw0 : 0 ≤ w := sum_nonneg fun y _ => by split <;> positivity
    have hg0 : 0 ≤ good x := sum_nonneg fun y _ => by split <;> positivity
    have hg1 : good x ≤ 1 := by
      rw [← sum_toReal_eq_one (W x)]; apply sum_le_sum; intro y _; split <;> simp
    have hg : good x ≤ γ * w := by
      rw [mul_sum]; apply sum_le_sum; intro y _; split_ifs with h h'
      · exact h.2
      · exact (h' h.1).elim
      · positivity
      · simp
    rw [show bad x = 1-w by linarith]
    exact miss_bound M ⟨hw0, by linarith⟩ ⟨hg0,hg1⟩ hγ hg
  have hcompl (x : X) : 1-good x = ∑ y, if D < d x y ∨ γ*(q y).toReal < (W x y).toReal
        then (W x y).toReal else 0 := by
    rw [sub_eq_iff_eq_add, ← sum_toReal_eq_one (W x), ← sum_add_distrib]
    apply sum_congr rfl; intro y _; split_ifs <;> simp_all; grind
  simp_rw [herr]
  apply havg.trans
  calc _ ≤ ∑ x, (p x).toReal * (exp (-(M:ℝ)/γ) + (1-good x)) :=
         sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (rowbound x) ENNReal.toReal_nonneg
       _ = _ := by
         simp only [hcompl, mul_add, sum_add_distrib, ← sum_mul, sum_toReal_eq_one, one_mul, q]

end InformationTheory
