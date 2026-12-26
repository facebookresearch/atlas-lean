/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.GeneralizedHyperFibonacci
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.LinearAlgebra.Vandermonde
import MathlibExt.Analysis.Series.StolzCesaro
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Eventual positivity of hyper-Fibonacci Toeplitz determinants

Use weighted row and column differences to separate the dominant geometric root from the
polynomial growth at the repeated root `p`. The last column keeps the dominant root;
on the other columns the row differences produce falling factorials of consecutive degrees.
Stolz–Cesàro gives the leading coefficients, including the positive leading constant after
the dominant root is killed. After positive row and column rescalings, the limiting
determinant is a positive multiple of a Vandermonde determinant. This works for every
matrix size from one up to one more than the hyper-order.
-/

noncomputable section

namespace MetaMathlibExt
namespace HyperFibonacciToeplitz

open Filter Matrix Finset
open scoped Topology

/-- Apply the weighted differences `E - d 0, …, E - d (k - 1)`, where `E` is the shift. -/
private def diff (d : ℕ → ℝ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => f n
  | k + 1, n => diff d f k (n + 1) - d k * diff d f k n

private lemma diff_congr (d : ℕ → ℝ) (f g : ℕ → ℝ) (k n : ℕ)
    (h : ∀ t ≤ k, f (n + t) = g (n + t)) : diff d f k n = diff d g k n := by
  induction k generalizing n with
  | zero => simpa [diff] using h 0 le_rfl
  | succ k ih =>
    rw [diff, diff, ih (n + 1) (fun t ht => by
      simpa only [Nat.add_right_comm n 1 t, Nat.add_assoc] using h (t + 1) (by omega)),
      ih n (fun t ht => h t (by omega))]

private lemma diff_sum {ι : Type*} (s : Finset ι) (d : ℕ → ℝ) (f : ι → ℕ → ℝ)
    (a : ι → ℝ) (k n : ℕ) :
    diff d (fun t => ∑ j ∈ s, f j t * a j) k n = ∑ j ∈ s, diff d (f j) k n * a j := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [diff, ih, mul_sum, ← sum_sub_distrib, sub_mul, mul_assoc]

private lemma diff_delta (d : ℕ → ℝ) (j k n : ℕ) (h : n + k ≤ j) :
    diff d (fun t => if t = j then 1 else 0) k n = if n + k = j then 1 else 0 := by
  induction k generalizing n with
  | zero => simp [diff]
  | succ k ih =>
    have hn : n + k < j := by omega
    rw [diff, ih (n + 1) (by omega), ih n hn.le, ite_eq_right hn.ne]
    simp [Nat.add_right_comm n 1 k, Nat.add_assoc]

private def differenceMatrix (d : ℕ → ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  of fun i j => diff d (fun t => if t = j.val then 1 else 0) i 0

private lemma det_differenceMatrix (d : ℕ → ℝ) (m : ℕ) : (differenceMatrix d m).det = 1 := by
  have h (i j : Fin m) (hij : i ≤ j) : differenceMatrix d m i j = if i = j then 1 else 0 := by
    simpa [differenceMatrix, Fin.ext_iff] using diff_delta d j i 0 (by simpa using hij)
  rw [det_of_isLowerTriangular]
  · simp [h _ _ le_rfl]
  · intro i j hij
    change i < j at hij
    simp [h _ _ hij.le, hij.ne]

private lemma apply_differenceMatrix (d : ℕ → ℝ) (m : ℕ) (f : ℕ → ℝ) (i : Fin m) :
    ∑ j : Fin m, differenceMatrix d m i j * f j = diff d f i 0 := by
  change ∑ j : Fin m, diff d (fun t => if t = j.val then 1 else 0) i 0 * f j = _
  rw [← diff_sum]
  apply diff_congr
  intro t ht
  have ht' : t < m := lt_of_le_of_lt ht i.isLt
  simp only [zero_add, ite_mul, one_mul, zero_mul]
  rw [sum_eq_single (⟨t, ht'⟩ : Fin m)]
  · simp
  · intro j _ hj
    simp [show t ≠ j.val from fun e => hj (Fin.ext e.symm)]
  · simp

private lemma diff_shift (d : ℕ → ℝ) (f : ℕ → ℝ) (s k n : ℕ) :
    diff d (fun t => f (s + t)) k n = diff d f k (s + n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [diff, ih, Nat.add_assoc]

-- Taking differences from the top on rows and from the right on columns preserves
-- the determinant: the coefficient matrices are unitriangular in opposite orders.
private lemma det_differences (u v : ℕ → ℝ) (f : ℕ → ℝ) (r n : ℕ) :
    (of fun i j : Fin (r + 1) => diff v (diff u f i) j.rev n).det =
      (of fun i j : Fin (r + 1) => f (n + i + j.rev)).det := by
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := of fun i j => f (n + i + j.rev)
  let B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := of fun i j => diff u f i (n + j.rev)
  let C := (differenceMatrix v (r + 1)).submatrix Fin.revPerm Fin.revPerm
  have hB : differenceMatrix u _ * A = B := by
    ext i j
    change (∑ k : Fin (r + 1), differenceMatrix u _ i k * f (n + k + j.rev)) = _
    have e := apply_differenceMatrix u _ (fun t => f ((n + j.rev.val) + t)) i
    rw [diff_shift] at e
    simpa only [B, of_apply, Nat.add_zero, Nat.add_right_comm n j.rev.val] using e
  have hC : B * C.transpose = of fun i j : Fin (r + 1) => diff v (diff u f i) j.rev n := by
    ext i j
    change (∑ k : Fin (r + 1), B i k * C j k) = _
    rw [← Equiv.sum_comp Fin.revPerm (fun k => B i k * C j k)]
    change (∑ k : Fin (r + 1), diff u f i (n + k.rev.rev.val) *
      differenceMatrix v _ j.rev k.rev.rev) = _
    simp only [Fin.rev_rev]
    simpa only [of_apply, mul_comm, diff_shift, Nat.add_zero] using
      apply_differenceMatrix v _ (fun t => diff u f i (n + t)) j.rev
  change _ = A.det
  rw [← hC, det_mul, det_transpose, show C.det = 1 by
    rw [show C = _ from rfl, det_submatrix_equiv_self, det_differenceMatrix], ← hB,
    det_mul, det_differenceMatrix, one_mul, mul_one]

private noncomputable abbrev seqH (p a b : ℤ) (r n : ℕ) : ℝ :=
  generalizedHyperFibonacci p a b r n

private lemma seqH_step (p a b : ℤ) (r n : ℕ) :
    seqH p a b (r + 1) (n + 1) = p * seqH p a b (r + 1) n + seqH p a b r (n + 1) := by
  exact_mod_cast generalizedHyperFibonacci_succ_succ p a b r n

private lemma base_step (p a b : ℤ) (n : ℕ) : seqH p a b 0 (n + 2) =
    p * seqH p a b 0 (n + 1) + seqH p a b 0 n := by
  exact_mod_cast (rfl : generalizedPFibonacci p a b (n + 2) = _)

private lemma roots (p : ℝ) (hp : 1 ≤ p) : ∃ x y : ℝ, p < x ∧ y < 0 ∧ |y| < 1 ∧
    x + y = p ∧ x * y = -1 := by
  let s := Real.sqrt (p ^ 2 + 4)
  have hs : s ^ 2 = p ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hps : p < s := by nlinarith
  refine ⟨(p + s) / 2, (p - s) / 2, by linarith, by linarith, ?_, by ring, by nlinarith⟩
  rw [abs_of_neg (by linarith : (p - s) / 2 < 0)]
  by_contra! h
  nlinarith [mul_nonneg (show 0 ≤ s - (p + 2) by linarith) (show 0 ≤ s + (p + 2) by linarith)]

private lemma binet (p a b : ℤ) {x y : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hx : 0 < x) (hy : y < 0) (hs : x + y = p) (hm : x * y = -1) :
    ∃ A B : ℝ, 0 < A ∧ ∀ n, seqH p a b 0 n = A * x ^ n + B * y ^ n := by
  let A := ((b : ℝ) - a * y) / (x - y)
  have he : A * (x - y) = (b : ℝ) - a * y := div_mul_cancel₀ _ (by linarith)
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine ⟨A, a - A, div_pos (by nlinarith [mul_nonpos_of_nonneg_of_nonpos ha' hy.le])
    (by linarith), fun n => ?_⟩
  induction n using Nat.twoStepInduction with
  | zero => change (a : ℝ) = _; ring
  | one => change (b : ℝ) = _; nlinarith
  | more n ih₀ ih₁ =>
    rw [base_step, ih₀, ih₁, ← hs]
    simp only [pow_succ]
    linear_combination (A * x ^ n + (a - A) * y ^ n) * hm

private lemma order_one (p a b : ℤ) (n : ℕ) : seqH p a b 1 n =
    seqH p a b 0 (n + 2) - b * (p : ℝ) ^ (n + 1) := by
  induction n with
  | zero =>
    have hz : seqH p a b 1 0 = a := by exact_mod_cast (generalizedHyperFibonacci_zero_one p a b 1).1
    rw [hz, base_step]; change (a : ℝ) = p * b + a - b * (p : ℝ) ^ (0 + 1); ring
  | succ n ih => rw [seqH_step, ih, base_step p a b (n + 1)]; ring

private def residual (x : ℝ) (f : ℕ → ℝ) (n : ℕ) := f (n + 1) - x * f n

private lemma residual_base (p a b : ℤ) {x y A B : ℝ}
    (h : ∀ n, seqH p a b 0 n = A * x ^ n + B * y ^ n) (n : ℕ) :
    residual x (seqH p a b 0) n = B * (y - x) * y ^ n := by
  simp only [residual, h, pow_succ]; ring

private lemma residual_order_one (p a b : ℤ) {x y A B : ℝ}
    (h : ∀ n, seqH p a b 0 n = A * x ^ n + B * y ^ n) (n : ℕ) :
    residual x (seqH p a b 1) n = B * (y - x) * y ^ (n + 2) +
      b * (p : ℝ) * (x - p) * (p : ℝ) ^ n := by
  simp only [residual, order_one, h, pow_succ]; ring

private lemma geo_lim {y s c : ℝ} (hs : |y| < s) :
    Tendsto (fun n => c * y ^ n / s ^ n) atTop (𝓝 0) := by
  have hs₀ := (abs_nonneg y).trans_lt hs
  have he : |y / s| < 1 := by rwa [abs_div, abs_of_pos hs₀, div_lt_one hs₀]
  simpa only [div_pow, mul_div_assoc, mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one he).const_mul c

private abbrev weighted (p : ℝ) := diff (fun _ => p)

private lemma weighted_succ (p : ℝ) (f : ℕ → ℝ) (k n : ℕ) :
    weighted p f (k + 1) n = residual p (weighted p f k) n := rfl

private lemma mixed_succ (p x : ℝ) (f : ℕ → ℝ) (i n : ℕ) :
    diff (fun k => if k = 0 then x else p) f (i + 1) n = weighted p (residual x f) i n := by
  induction i generalizing n with
  | zero => simp [diff, residual]
  | succ i ih =>
    rw [diff, ih, ih]; rfl

private lemma weighted_add (p : ℝ) (f : ℕ → ℝ) (i k n : ℕ) :
    weighted p (weighted p f i) k n = weighted p f (i + k) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [diff, ih, Nat.add_succ]

private lemma lower_orders (p a b : ℤ) (r k n : ℕ) :
    weighted p (seqH p a b (r + k)) k n = seqH p a b r (n + k) := by
  induction k generalizing r n with
  | zero => rfl
  | succ k ih =>
    rw [show r + (k + 1) = r + 1 + k by omega, weighted_succ, residual,
      ih (r + 1) (n + 1), ih (r + 1) n, Nat.add_right_comm n 1 k, seqH_step]
    simp only [add_sub_cancel_left, Nat.add_assoc]

private lemma weighted_residual (p x : ℝ) (f : ℕ → ℝ) (k n : ℕ) :
    weighted p (residual x f) k n = residual x (weighted p f k) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [weighted_succ, residual, ih]; ring

private lemma lower_residual (p a b : ℤ) (x : ℝ) (r k n : ℕ) :
    weighted p (residual x (seqH p a b (r + k))) k n = residual x (seqH p a b r) (n + k) := by
  rw [weighted_residual]; simp only [residual, lower_orders, Nat.add_right_comm n 1 k]

private lemma weighted_geo (p y c : ℝ) (k n : ℕ) :
    weighted p (fun t => c * y ^ t) k n = (y - p) ^ k * c * y ^ n := by
  induction k generalizing n with
  | zero => simp [diff]
  | succ k ih => rw [weighted_succ, residual, ih, ih, pow_succ, pow_succ]; ring

private lemma det_pos_of_scaled {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ)
    (v w : Fin m → ℝ) (hv : ∀ i, 0 < v i) (hw : ∀ j, 0 < w j)
    (h : 0 < (of fun i j => v i * (w j * U i j)).det) : 0 < U.det := by
  have e := det_mul_column v (of fun i j => w j * U i j)
  change (of fun i j => v i * ((of fun i j => w j * U i j) i j)).det > 0 at h
  rw [e, det_mul_row] at h
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h (prod_pos fun i _ => hv i).le)
    (prod_pos fun j _ => hw j).le

-- Pascal's rule makes this a convenient comparison sequence for repeated summation.
private def rise (k n : ℕ) : ℝ := (n + k).choose k

private lemma rise_pos (k n : ℕ) : 0 < rise k n := by
  unfold rise; exact_mod_cast Nat.choose_pos (Nat.le_add_left k n)

private lemma rise_step (k n : ℕ) : rise (k + 1) (n + 1) - rise (k + 1) n = rise k (n + 1) := by
  unfold rise; rw [show n + 1 + (k + 1) = (n + (k + 1)) + 1 by omega, Nat.choose_succ_succ,
    Nat.cast_add, add_sub_cancel_right, show n + 1 + k = n + (k + 1) by omega]

private lemma seq_step_limit {p x : ℝ} (hp : 0 < p) (hx : p < x) {f g : ℕ → ℝ}
    (rec : ∀ n, f (n + 1) = p * f n + g (n + 1)) {L : ℝ}
    (hg : Tendsto (fun n => g n / x ^ n) atTop (𝓝 L)) :
    Tendsto (fun n => f n / x ^ n) atTop (𝓝 (L * (x / (x - p)))) := by
  have hx₀ := hp.trans hx
  have hxp : 1 < x / p := (one_lt_div hp).mpr hx
  have H := stolz_cesaro (a := fun n => f n / p ^ n) (b := fun n => (x / p) ^ n)
    (pow_right_strictMono₀ hxp) (tendsto_pow_atTop_atTop_of_one_lt hxp) (L := L * (x / (x - p)))
  have hs := (hg.comp (tendsto_add_atTop_nat 1)).mul_const (x / (x - p))
  apply (H _).congr
  · intro n; rw [div_pow]; field_simp
  · apply hs.congr; intro n; simp only [Function.comp_apply]; rw [rec, div_pow, div_pow]
    simp only [pow_succ]
    field_simp [sub_ne_zero.mpr hx.ne', hp.ne', hx₀.ne']; ring

private lemma dominant (p a b : ℤ) {x y A B : ℝ} (hp : 0 < (p : ℝ)) (hx : p < x)
    (hy : |y| < x) (hA : 0 < A) (h : ∀ n, seqH p a b 0 n = A * x ^ n + B * y ^ n) (r : ℕ) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n => seqH p a b r n / x ^ n) atTop (𝓝 L) := by
  induction r with
  | zero =>
    refine ⟨A, hA, ?_⟩
    have hh := (geo_lim (c := B) hy).const_add A
    rw [add_zero] at hh
    apply hh.congr; intro n
    rw [h, add_div, mul_div_cancel_right₀ _ (pow_ne_zero _ (hp.trans hx).ne')]
  | succ r ih =>
    obtain ⟨L, hL, ht⟩ := ih
    exact ⟨_, mul_pos hL (div_pos (hp.trans hx) (sub_pos.mpr hx)),
      seq_step_limit hp hx (seqH_step p a b r) ht⟩

private lemma residual_limit (p a b : ℤ) {x y A B : ℝ} (hp : 0 < (p : ℝ)) (hy : |y| < p)
    (h : ∀ n, seqH p a b 0 n = A * x ^ n + B * y ^ n) (k : ℕ) :
    Tendsto (fun n => residual x (seqH p a b (k + 1)) n / (p : ℝ) ^ n / rise k n)
      atTop (𝓝 ((b : ℝ) * p * (x - p))) := by
  induction k with
  | zero =>
    have hh := (geo_lim (c := B * (y - x) * y ^ 2) hy).add_const ((b : ℝ) * p * (x - p))
    rw [zero_add] at hh
    apply hh.congr; intro n
    simp only [residual_order_one p a b h, rise, Nat.choose_zero_right, Nat.cast_one, div_one,
      pow_add, add_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hp.ne')]; ring
  | succ k ih =>
    have hmono : StrictMono (fun n => (n + (k + 1)).choose (k + 1)) := by
      apply strictMono_nat_of_lt_succ; intro n
      have hh := sub_pos.mp ((rise_step k n).symm ▸ rise_pos k (n + 1))
      unfold rise at hh; exact_mod_cast hh
    apply stolz_cesaro (b := rise (k + 1))
      (strictMono_nat_of_lt_succ fun n => sub_pos.mp ((rise_step k n).symm ▸ rise_pos k (n + 1)))
      (tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop)
    apply (ih.comp (tendsto_add_atTop_nat 1)).congr; intro n; dsimp only [Function.comp_apply]
    rw [rise_step]; congr 1
    have he : residual x (seqH p a b (k + 1 + 1)) (n + 1) =
        p * residual x (seqH p a b (k + 1 + 1)) n + residual x (seqH p a b (k + 1)) (n + 1) := by
      simp only [residual]; linear_combination seqH_step p a b (k + 1) (n + 1) -
        x * seqH_step p a b (k + 1) n
    rw [he, pow_succ]; field_simp; ring

-- Moving the origin by a fixed amount does not affect the leading polynomial scale.
private lemma shift_ratio (q : ℕ) :
    Tendsto (fun n : ℕ => ((n + q : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have h := (tendsto_const_div_pow (q : ℝ) 1 (by decide)).const_add 1
  simp only [pow_one, add_zero] at h
  apply h.congr'; filter_upwards [eventually_gt_atTop 0] with n hn
  push_cast; field_simp

private lemma shifted_rise_limit (k q : ℕ) :
    Tendsto (fun n : ℕ => rise k (n + q) / (n : ℝ) ^ k) atTop (𝓝 ((k.factorial : ℝ)⁻¹)) := by
  have h := (isEquivalent_choose k).comp_tendsto (tendsto_add_atTop_nat (q + k))
  have hn : ∀ᶠ n : ℕ in atTop, (((n + (q + k) : ℕ) : ℝ) ^ k / k.factorial) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn; positivity
  have hl := (Asymptotics.isEquivalent_iff_tendsto_one hn).mp h
  have hh := (hl.mul ((shift_ratio (q + k)).pow k)).mul_const (k.factorial : ℝ)⁻¹
  simp only [one_pow, one_mul] at hh
  apply hh.congr'; filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp [rise]; rw [Nat.add_assoc, div_pow]; field_simp

private lemma shifted_residual_limit (p a b : ℤ) {x y A B : ℝ} (hp : 0 < (p : ℝ)) (hy : |y| < p)
    (h : ∀ n, seqH p a b 0 n = A * x ^ n + B * y ^ n) (k q : ℕ) :
    Tendsto (fun n : ℕ => residual x (seqH p a b (k + 1)) (n + q) /
      (p : ℝ) ^ (n + q) / (n : ℝ) ^ k) atTop (𝓝 ((b : ℝ) * p * (x - p) / k.factorial)) := by
  have hh := ((residual_limit p a b hp hy h k).comp (tendsto_add_atTop_nat q)).mul
    (shifted_rise_limit k q)
  rw [← div_eq_mul_inv] at hh
  apply hh.congr; intro n; dsimp only [Function.comp_apply]
  field_simp [ne_of_gt (rise_pos k (n + q))]

private abbrev lowEntry (p a b : ℤ) (x : ℝ) (r i k n : ℕ) :=
  weighted p (residual x (seqH p a b r)) (i + k) n

-- A column starts at polynomial degree D. The i - th row difference contributes the
-- falling factorial D(D - 1)...(D - i + 1); below degree zero just the small root survives.
private lemma low_limit (p a b : ℤ) {x y A B : ℝ} (hp : 0 < (p : ℝ)) (hy : |y| < p)
    (h : ∀ n, seqH p a b 0 n = A * x ^ n + B * y ^ n) (D k i : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ i * lowEntry p a b x (D + k + 1) i k n /
      ((p : ℝ) ^ (n + (i + k)) * (n : ℝ) ^ D)) atTop
      (𝓝 ((b : ℝ) * p * (x - p) * D.descFactorial i / D.factorial)) := by
  by_cases hi : i ≤ D
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hi
    have hfac := Nat.factorial_mul_descFactorial hi
    have hf : (e.factorial : ℝ) * (D.descFactorial i : ℝ) = D.factorial := by
      rw [show e = D - i by omega]; exact_mod_cast hfac
    have hl := shifted_residual_limit p a b hp hy h e (i + k)
    have heq : ((b : ℝ) * p * (x - p) * D.descFactorial i / D.factorial) =
        b * p * (x - p) / e.factorial := by
      have hpos : (0 : ℝ) < D.descFactorial i := by exact_mod_cast Nat.descFactorial_pos.mpr hi
      rw [← hf]; field_simp [hpos.ne']
    rw [heq]; apply hl.congr'; filter_upwards [eventually_gt_atTop 0] with n hn
    rw [show D + k + 1 = (e + 1) + (i + k) by omega, lowEntry, lower_residual, he, pow_add]
    field_simp; rw [pow_add]; ring
  · have hi' : D < i := by omega
    let r := D + k + 1
    let q := i + k - r
    have he n : lowEntry p a b x r i k n =
        (y - p) ^ q * (B * (y - x) * y ^ r) * y ^ n := by
      change weighted p (residual x (seqH p a b r)) (i + k) n = _
      rw [show i + k = r + q by dsimp [r, q]; omega, ← weighted_add]
      have hh : weighted p (residual x (seqH p a b r)) r =
          fun t => B * (y - x) * y ^ r * y ^ t := by
        funext t; have ht := lower_residual p a b x 0 r t
        rw [Nat.zero_add] at ht; rw [ht, residual_base p a b h, pow_add]; ring
      rw [hh, weighted_geo]
    have hratio : |y / (p : ℝ)| < 1 := by rwa [abs_div, abs_of_pos hp, div_lt_one hp]
    have hl := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (i - D) hratio).const_mul
      ((y - p) ^ q * (B * (y - x) * y ^ r) / (p : ℝ) ^ (i + k))
    simp only [mul_zero] at hl
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi', Nat.cast_zero, mul_zero, zero_div]
    apply hl.congr'; filter_upwards [eventually_gt_atTop 0] with n hn
    change _ = (n : ℝ) ^ i * lowEntry p a b x r i k n / _
    have hnPow : (n : ℝ) ^ i = (n : ℝ) ^ D * (n : ℝ) ^ (i - D) := by
      rw [← pow_add, Nat.add_sub_of_le hi'.le]
    rw [he, hnPow, pow_add (p : ℝ), div_pow]; field_simp; ring

private lemma last_limit (p a b : ℤ) {x : ℝ} (hp : 0 < (p : ℝ)) (hx : 0 < x)
    (d i r : ℕ) (hid : i ≤ d) (hir : i ≤ r) {L : ℝ}
    (h : Tendsto (fun n => seqH p a b (r - i) n / x ^ n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ i / (p : ℝ) ^ i) * (weighted p (seqH p a b r) i n /
      (x ^ n * (n : ℝ) ^ d))) atTop (𝓝 (if i = d then L * (x / p) ^ i else 0)) := by
  have hrow n : weighted p (seqH p a b r) i n = seqH p a b (r - i) (n + i) := by
    simpa only [Nat.sub_add_cancel hir] using lower_orders p a b (r - i) i n
  have hl := ((h.comp (tendsto_add_atTop_nat i)).mul_const ((x / p) ^ i))
  by_cases he : i = d
  · rw [ite_eq_left he]; apply hl.congr'; filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_apply]; rw [hrow, pow_add, div_pow, ← he]; field_simp
  · rw [ite_eq_right he]; have hn := tendsto_const_div_pow 1 (d - i) (by omega)
    have hh := hl.mul hn; rw [mul_zero] at hh
    apply hh.congr'; filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_apply]; rw [hrow, pow_add, div_pow]
    nth_rw 2 [show d = i + (d - i) by omega]
    rw [pow_add]; field_simp

private lemma factorial_minor (s d : ℕ) (c : ℝ) (hc : 0 < c) :
    0 < (of fun i j : Fin d => c * (s + j.val).descFactorial i / (s + j.val).factorial :
      Matrix (Fin d) (Fin d) ℝ).det := by
  let v (j : Fin d) : ℝ := (s + j.val : ℕ)
  let F : Matrix (Fin d) (Fin d) ℝ := of fun i j => ((s + j.val).descFactorial i : ℝ)
  have hF : Fᵀ = of fun j i : Fin d => (descPochhammer ℝ i).eval (v j) := by
    ext j i; exact (descPochhammer_eval_eq_descFactorial ℝ (s + j.val) i).symm
  have hpos : 0 < F.det := by
    rw [← det_transpose, hF, ← det_eval_matrixOfPolynomials_eq_det_vandermonde v _
      (fun i => descPochhammer_natDegree ℝ i) (fun i => monic_descPochhammer ℝ i), det_vandermonde]
    apply prod_pos; intro i _; apply prod_pos; intro j hj
    apply sub_pos.mpr; change ((s + i.val : ℕ) : ℝ) < ((s + j.val : ℕ) : ℝ)
    exact_mod_cast Nat.add_lt_add_left (mem_Ioi.mp hj : i < j) s
  have he : (of fun i j : Fin d => c * (s + j.val).descFactorial i / (s + j.val).factorial :
      Matrix (Fin d) (Fin d) ℝ) = of fun i j => (c / (s + j.val).factorial) * F i j := by
    ext i j; change _ = _ * ((s + j.val).descFactorial i : ℝ); simp [of_apply]; ring
  rw [he, det_mul_row]; exact mul_pos (prod_pos fun j _ => div_pos hc (by positivity)) hpos

private def limiting (s d : ℕ) (c t : ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := of fun i j =>
  if j.val = d then (if i.val = d then t else 0)
  else c * (s + j.val).descFactorial i / (s + j.val).factorial

private lemma limiting_pos (s d : ℕ) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    0 < (limiting s d c t).det := by
  rw [det_succ_column _ (Fin.last d), sum_eq_single (Fin.last d)]
  · have he : (limiting s d c t).submatrix Fin.castSucc Fin.castSucc =
        of fun i j : Fin d => c * (s + j.val).descFactorial i / (s + j.val).factorial := by
      ext i j; simp [limiting, j.isLt.ne]
    rw [Fin.succAbove_last, he]
    simp only [limiting, of_apply, Fin.val_last, ite_true,
      pow_add, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    exact mul_pos ht (factorial_minor s d c hc)
  · intro i _ hi; have hh : i.val ≠ d := fun e => hi (Fin.ext e)
    simp [limiting, hh]
  · simp

private lemma eventually_cut (p a b : ℤ) (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 < b)
    (d r : ℕ) (hd : d ≤ r) : ∀ᶠ n : ℕ in atTop, 0 < (of fun i j : Fin (d + 1) =>
      seqH p a b r (n + i + j.rev)).det := by
  have hp₁ : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hp₀ : 0 < (p : ℝ) := zero_lt_one.trans_le hp₁
  obtain ⟨x, y, hx, hy, hy₁, hs, hm⟩ := roots (p : ℝ) hp₁
  have hx₀ := hp₀.trans hx
  have hyp := hy₁.trans_le hp₁
  obtain ⟨A, B, hA, h⟩ := binet p a b ha hb hx₀ hy hs hm
  choose L hL hlim using dominant p a b hp₀ hx (hyp.trans hx) hA h
  let c : ℝ := b * p * (x - p)
  let t := L (r - d) * (x / p) ^ d
  let U (n : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := of fun i j =>
    diff (fun l => if l = 0 then x else (p : ℝ)) (weighted p (seqH p a b r) i) j.rev n
  let v (i : Fin (d + 1)) (n : ℕ) := (n : ℝ) ^ i.val / (p : ℝ) ^ i.val
  let w (j : Fin (d + 1)) (n : ℕ) := if j.val = d then 1 / (x ^ n * (n : ℝ) ^ d)
    else 1 / ((p : ℝ) ^ (n + (d - 1 - j.val)) * (n : ℝ) ^ (r - d + j.val))
  let V (n : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    of fun i j => v i n * (w j n * U n i j)
  have hvlim : Tendsto V atTop (𝓝 (limiting (r - d) d c t)) := by
    apply tendsto_pi_nhds.mpr; intro i; apply tendsto_pi_nhds.mpr; intro j
    have hir : i.val ≤ r := by omega
    by_cases hj : j.val = d
    · have hjr : j.rev.val = 0 := by rw [Fin.val_rev]; omega
      have hh := last_limit p a b hp₀ hx₀ d i r (by omega) hir (hlim (r - i))
      by_cases hi : i.val = d <;>
        simpa only [V, v, w, U, of_apply, hj, hjr, ite_true, limiting, t, hi,
          ite_false, diff, one_div, div_eq_inv_mul, mul_one] using hh
    · let k := d - 1 - j.val
      let D := r - d + j.val
      have hk : j.rev.val = k + 1 := by dsimp [k]; omega
      have hr : D + k + 1 = r := by dsimp [D, k]; omega
      have hentry n : U n i j = lowEntry p a b x r i k n := by
        change diff _ (weighted p (seqH p a b r) i) j.rev.val n = _
        rw [hk, mixed_succ, ← funext (weighted_residual (p : ℝ) x (seqH p a b r) i)]
        exact weighted_add p (residual x (seqH p a b r)) i k n
      change Tendsto (fun n => v i n * (w j n * U n i j)) atTop (𝓝 _)
      simp only [limiting, of_apply, ite_eq_right hj]
      apply (low_limit p a b hp₀ hyp h D k i).congr
      intro n; rw [hr, hentry]; simp only [v, w, hj, ite_false, k, D, pow_add]; ring
  have hc : 0 < c := mul_pos (mul_pos (by exact_mod_cast hb) hp₀) (sub_pos.mpr hx)
  have ht : 0 < t := mul_pos (hL _) (pow_pos (div_pos hx₀ hp₀) _)
  have hdet := (continuous_id.matrix_det.continuousAt.tendsto.comp hvlim).eventually_const_lt
    (limiting_pos (r - d) d hc ht)
  filter_upwards [hdet, eventually_gt_atTop 0] with n hn hn₀
  rw [← det_differences (fun _ => p) (fun l => if l = 0 then x else p)]
  exact det_pos_of_scaled (U n) (fun i => v i n) (fun j => w j n)
    (fun i => by dsimp [v]; positivity) (fun j => by dsimp [w]; split <;> positivity) hn

-- Reversing the column shifts avoids truncated subtraction; translate back only for n ≥ d.
private lemma lower_int (p a b : ℤ) (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 < b) (r d : ℕ) (hd : d ≤ r) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < (Matrix.of fun i j : Fin (d + 1) =>
      generalizedHyperFibonacci p a b r (n + i - j)).det := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (eventually_cut p a b hp ha hb d r hd)
  refine ⟨K + d, fun n hn => ?_⟩
  have hd := hK (n - d) (by omega)
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ := Matrix.of fun i j =>
    generalizedHyperFibonacci p a b r (n + i - j)
  have hM : M.map (Int.castRingHom ℝ) = Matrix.of fun i j : Fin (d + 1) =>
      seqH p a b r (n - d + i + j.rev) := by
    ext i j
    have e : n + i.val - j.val = n - d + i.val + j.rev.val := by rw [Fin.val_rev]; omega
    change (generalizedHyperFibonacci p a b r (n + i.val - j.val) : ℝ) = _
    rw [e]; rfl
  rw [← hM] at hd
  have e := (Int.castRingHom ℝ).map_det M
  change (M.det : ℝ) = (M.map (Int.castRingHom ℝ)).det at e
  rw [← e] at hd
  change 0 < M.det
  exact_mod_cast hd

end HyperFibonacciToeplitz

open HyperFibonacciToeplitz in
/-- **Eventual positivity of hyper-Fibonacci Toeplitz determinants.** Let $p, a, b$ be integers
with $p \ge 1$, $a \ge 0$ and $b > 0$, and let $W^{(r)}_{p,n}$ denote the generalized
hyper-Fibonacci numbers. For every natural number $m \ge 1$ there is a natural number $N$ such
that for every $n \ge N$ the $m \times m$ Toeplitz matrix with entry $W^{(m-1)}_{p,n+i-j}$ in row
$i$ and column $j$ ($0 \le i, j < m$) has positive determinant.

Source: Abdelhak Taane, Ihab-Eddine Djellas and Mohammed Mekkaoui, *Total Positivity of
Toeplitz Matrices Involving Generalized Hyper-Fibonacci Numbers*, Journal of Integer
Sequences 29 (2026), Article 26.2.5, Theorem 8 (`jis-2026-26.2.5-thm-8`). -/
public theorem generalizedHyperFibonacci_toeplitz_det_eventually_pos (p a b : ℤ)
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 < b) (m : ℕ) (hm : 1 ≤ m) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < (Matrix.of fun i j : Fin m =>
      generalizedHyperFibonacci p a b (m - 1) (n + i - j)).det := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  exact HyperFibonacciToeplitz.lower_int p a b hp ha hb _ d (by omega)

/-- **Eventual positivity of lower-order hyper-Fibonacci Toeplitz determinants.** Let $p, a, b$ be
integers with $p \ge 1$, $a \ge 0$ and $b > 0$, and let $W^{(r)}_{p,n}$ denote the generalized
hyper-Fibonacci numbers. For natural numbers $r$, $m$ and $n$ write $T^{(r)}_{m,n}$ for the
$m \times m$ Toeplitz matrix with entry $W^{(r)}_{p,n+i-j}$ in row $i$ and column $j$
($0 \le i, j < m$). If $r \ge 1$ and $1 \le m \le r + 1$, then there is a natural number $N$ such
that $\det T^{(r)}_{m,n} > 0$ for every $n \ge N$.

Source: The eventual strict positivity of each stated lower-order Toeplitz determinant is proved
here. See also A. Taane, I.-E. Djellas and M. Mekkaoui, *Total Positivity of Toeplitz Matrices
Involving Generalized Hyper-Fibonacci Numbers*, Journal of Integer Sequences 29 (2026),
Article 26.2.5. -/
public theorem generalizedHyperFibonacci_toeplitz_det_eventually_pos_of_le (p a b : ℤ)
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 < b) (r m : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hmr : m ≤ r + 1) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < (Matrix.of fun i j : Fin m =>
      generalizedHyperFibonacci p a b r (n + i - j)).det := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  exact HyperFibonacciToeplitz.lower_int p a b hp ha hb (1 + s) d (by omega)

end MetaMathlibExt
