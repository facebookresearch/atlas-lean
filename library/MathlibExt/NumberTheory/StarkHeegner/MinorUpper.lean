/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.ExponentialSlots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential approximation on the two-logarithm grid

The logarithmic error changes an entry by the derivative bound for the real exponential on a
half-line. Combining this with the truncated Taylor expansion controls the whole determinant.
-/

namespace MetaMathlibExt.StarkHeegner

open Real Matrix Finset

private lemma exp_gap {x y U : ℝ} (hx : x ≤ U) (hy : y ≤ U) :
    |exp x - exp y| ≤ exp U * |x - y| := by
  have h := (convex_Iic (𝕜 := ℝ) U).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz ↦ by simpa only [Real.norm_eq_abs, abs_of_pos (exp_pos _)] using exp_le_exp.mpr hz)
    hy hx
  exact h

/-- **Analytic upper bound for the two-unit minor.** Let $u,v\ge1$, $\log u\le2$, $\log v\le4$,
and let $q\ge1$. Write $x_j=r_jq+s_ja$ with $r_j\le R$, $s_j\le S$, and $W=Rq+Sa$. If
$4^N|a\log u-q\log v|\le1$, the power-basis determinant $D$ satisfies
$$|D|4^{N(N-1)/2}\le(N+1)^N N!\prod_i 2(4W)^{k_i}e^{l_i(8R+21S)}.$$

Source: [OpenMaths, *Two logarithms I: interpolation determinants*
(§§8–9, (6.17)–(6.22))][openmaths2026twologsi]. -/
public theorem minor_analytic_upper {I : Type*} [Fintype I] [DecidableEq I] (r s k l : I → ℕ)
    {R S a q : ℕ} (hr : ∀ j, r j ≤ R) (hs : ∀ j, s j ≤ S) (hq : 0 < q)
    {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hE : log u ≤ 2) (hH : log v ≤ 4)
    (hsmall : |a * log u - q * log v| * 4 ^ Fintype.card I ≤ 1) :
    let x := fun j ↦ r j * q + s j * a
    let W : ℕ := R * q + S * a
    let D := (Matrix.of fun i j ↦ (x j : ℝ) ^ k i * (u ^ r j * v ^ s j) ^ l i).det
    |D| * 4 ^ (∑ j ∈ range (Fintype.card I), j) ≤
      ((Fintype.card I : ℝ) + 1) ^ Fintype.card I * (Fintype.card I).factorial *
        ∏ i, (2 * ((4 * (W : ℝ)) ^ k i * exp (l i * (8 * (R : ℝ) + 21 * S)))) := by
  intro x W D
  let E := log u
  let H := log v
  let G := (a : ℝ) * E - q * H
  let N := Fintype.card I
  let t := fun i ↦ (l i : ℝ) * E / q
  let U := fun i ↦ (l i : ℝ) * (2 * (R : ℝ) + 5 * S)
  let V := fun i j ↦ (l i : ℝ) * ((r j : ℝ) * E + s j * H)
  let Z := fun i ↦ (4 * (W : ℝ)) ^ k i * exp (l i * (8 * (R : ℝ) + 21 * S))
  have he0 : 0 ≤ E := log_nonneg hu
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp : 0 < (q : ℝ) := by positivity
  have ht (i) : 0 ≤ t i := div_nonneg (mul_nonneg (Nat.cast_nonneg _) he0) hqp.le
  have hx (j) : x j ≤ W := Nat.add_le_add (Nat.mul_le_mul_right q (hr j))
    (Nat.mul_le_mul_right a (hs j))
  have hg : |G| ≤ 1 := (le_mul_of_one_le_right (abs_nonneg G) (one_le_pow₀ (by norm_num :
    (1 : ℝ) ≤ 4))).trans hsmall
  have hratio : (a : ℝ) * E / q ≤ 5 := by
    apply (div_le_iff₀ hqp).mpr
    have h := (le_abs_self G).trans hg
    dsimp only [G] at h
    linarith only [h, hq1, mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg q)]
  have hTW (i) : t i * W ≤ U i := by
    dsimp only [t, W, U]; push_cast
    have heq : l i * E / (q : ℝ) * ((R : ℝ) * q + S * a) =
        l i * ((R : ℝ) * E + S * ((a : ℝ) * E / q)) := by field_simp
    rw [heq]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg R),
      mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg S)]
  have htx (i j) : t i * x j ≤ U i := (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hx j : (x j : ℝ) ≤ W) (ht _)).trans (hTW i)
  have hV (i j) : V i j ≤ U i := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hr' : (r j : ℝ) ≤ R := by exact_mod_cast hr j
    have hs' : (s j : ℝ) ≤ S := by exact_mod_cast hs j
    linarith only [mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg (r j)),
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg (s j)), hr', hs', Nat.cast_nonneg (α := ℝ) S]
  have hpert (i j) : |V i j - t i * x j| * 4 ^ N ≤ (l i : ℝ) * S := by
    have heq : V i j - t i * x j = -((l i : ℝ) * s j / q * G) := by
      dsimp only [V, t, x, G]; push_cast; field_simp; ring
    rw [heq, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (l i : ℝ) * s j / q), mul_assoc]
    have hdiv := div_le_self (by positivity : 0 ≤ (l i : ℝ) * s j) hq1
    exact ((mul_le_of_le_one_right (by positivity) hsmall).trans hdiv).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hs j) (Nat.cast_nonneg _))
  have hpowers (i j) : (u ^ r j * v ^ s j) ^ l i = exp (V i j) := by
    dsimp only [V, E, H]
    rw [exp_nat_mul, exp_add, exp_nat_mul, exp_nat_mul, exp_log (zero_lt_one.trans_le hu),
      exp_log (zero_lt_one.trans_le hv)]
  apply exponential_slot_bound _ k t (fun j ↦ (x j : ℝ)) Z (Nat.cast_nonneg W) ht
    (fun j ↦ Nat.cast_nonneg _) (fun j ↦ by exact_mod_cast hx j)
  · intro i
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    dsimp only [U] at hTW
    nlinarith only [hTW i, mul_nonneg (Nat.cast_nonneg (α := ℝ) (l i)) (Nat.cast_nonneg S)]
  · intro i j
    change |(x j : ℝ) ^ k i * _ - (x j : ℝ) ^ k i * exp (t i * x j)| * 4 ^ N ≤ Z i
    rw [hpowers, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (x j : ℝ) ^ k i)]
    have he := mul_le_mul_of_nonneg_right (exp_gap (hV i j) (htx i j))
      (by positivity : 0 ≤ (4 : ℝ) ^ N)
    rw [mul_assoc] at he ⊢
    have hls : (l i : ℝ) * S ≤ exp ((l i : ℝ) * S) :=
      (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
    have hb := he.trans (mul_le_mul_of_nonneg_left ((hpert i j).trans hls) (exp_pos _).le)
    rw [← exp_add] at hb
    apply mul_le_mul _ (hb.trans (exp_le_exp.mpr ?_)) (by positivity) (by positivity)
    · apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ _
      linarith only [show (x j : ℝ) ≤ W by exact_mod_cast hx j, Nat.cast_nonneg (α := ℝ) W]
    · dsimp only [U]
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (l i)) (Nat.cast_nonneg R),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) (l i)) (Nat.cast_nonneg S)]

end MetaMathlibExt.StarkHeegner
