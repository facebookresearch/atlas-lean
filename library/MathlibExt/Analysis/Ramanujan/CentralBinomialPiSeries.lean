/-
MIT License

Copyright (c) 2026 Thomas DiFiore

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`RamanujanTau/RamanujanPi.lean` in `tomdif/RamanujanLean`, revision
2ac9ad2c3e2b4157dc28cf7666402e242b806422. Both telescoping proofs, their recurrences and the
Wallis-product calculations come from that file. The port and public interfaces have been modified.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Two central-binomial series for the reciprocal of π

A telescoping certificate deforms each series to a limit evaluated by Wallis’ product.
The positive-term identity is equation (28) of S. Ramanujan,
*Modular equations and approximations to π* (1914). The alternating series is listed in Table I
of Jesús Guillera, *On WZ-pairs which prove Ramanujan series*.
-/

namespace MathlibExt.Analysis.Ramanujan.HalfParameter
open Real Finset Filter
open scoped Topology Nat

/-- The product `(a)ₙ = ∏ᵢ₌₀ⁿ⁻¹ (a + i)` used in the telescoping proof. -/
private noncomputable def ph (a : ℝ) (n : ℕ) : ℝ := ∏ i ∈ range n, (a + i)

private lemma ph_eq_eval (a : ℝ) (n : ℕ) : ph a n = (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp [ph]
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ← ih]
    simp [ph, Finset.prod_range_succ]

private lemma ph_zero (a : ℝ) : ph a 0 = 1 := by simp [ph]

private lemma ph_succ (a : ℝ) (n : ℕ) : ph a (n + 1) = ph a n * (a + n) := by
  simp [ph, prod_range_succ]

private lemma ph_shift (a : ℝ) (n : ℕ) : ph a (n + 1) = a * ph (a + 1) n := by
  induction n with
  | zero => simp [ph]
  | succ n ih =>
    rw [ph_succ, ih, ph_succ]; push_cast; ring

private lemma ph_one_add_succ (k n : ℕ) :
    ph (1 + ((k + 1 : ℕ) : ℝ)) n = ph (1 + k) n * (1 + k + n) / (1 + k) := by
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc, eq_div_iff (by positivity), mul_comm,
    ← ph_shift, ph_succ]

private lemma ph_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < ph a n :=
  prod_pos fun i _ => by positivity

private lemma ph_one (n : ℕ) : ph 1 n = n ! := by
  induction n with
  | zero => simp [ph]
  | succ n ih => rw [ph_succ, ih, Nat.factorial_succ]; push_cast; ring

/-- `(a)_n ≤ (b)_n` for `0 < a ≤ b`. -/
private lemma ph_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ) : ph a n ≤ ph b n :=
  Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => by linarith

/-! ### the deformation and the certificate -/

private noncomputable def r (k : ℕ) : ℝ := 16 * ((k : ℝ) + 1) ^ 2 / ((4 * k + 1) * (4 * k + 3))

private noncomputable def F (k n : ℕ) : ℝ :=
  (6 * n + 4 * k + 1) * ph (1 / 2) n ^ 2 * ph (1 / 2 + 2 * k) n
    / (n ! * ph (1 + k) n ^ 2 * (-8) ^ n)

private noncomputable def G (k n : ℕ) : ℝ :=
  4 * r k * n * ph (1 / 2) n ^ 2 * ph (1 / 2 + 2 * k) n / (n ! * ph (1 + k) n ^ 2 * (-8) ^ n)

private lemma cert (k n : ℕ) : F (k + 1) n - r k * F k n = G k (n + 1) - G k n := by
  -- express the shifted rising factorials through the base ones
  set a : ℝ := 1 / 2 + 2 * k with ha
  have ha0 : 0 < a := by positivity
  have e1 : ph (1 / 2 + 2 * ((k + 1 : ℕ) : ℝ)) n * (a * (a + 1))
      = ph a n * ((a + n) * (a + 1 + n)) := by
    have h1 : ph a (n + 2) = ph a n * (a + n) * (a + ((n + 1 : ℕ) : ℝ)) := by rw [ph_succ, ph_succ]
    have h2 : ph a (n + 2) = a * ((a + 1) * ph (a + 1 + 1) n) := by rw [ph_shift, ph_shift]
    have : (1 / 2 + 2 * ((k + 1 : ℕ) : ℝ)) = a + 1 + 1 := by rw [ha]; push_cast; ring
    rw [this]
    push_cast at h1
    linear_combination h1 - h2
  have hB := ph_pos ha0 n
  have hQ := ph_pos (show (0 : ℝ) < 1 + k by positivity) n
  have hA := ph_pos (show (0 : ℝ) < 1 / 2 by norm_num) n
  have hB' : ph (1 / 2 + 2 * ((k + 1 : ℕ) : ℝ)) n
      = ph a n * ((a + n) * (a + 1 + n)) / (a * (a + 1)) := by
    rw [eq_div_iff (by positivity)]; exact e1
  simp only [F, G, r, hB', ph_one_add_succ k n, ph_succ, Nat.factorial_succ, pow_succ]
  rw [← ha]
  have hf : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  have h8 : ((-8 : ℝ)) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hk1 : (0 : ℝ) < 1 + k + n := by positivity
  have hk2 : (0 : ℝ) < 4 * k + 1 := by positivity
  have hk3 : (0 : ℝ) < 4 * k + 3 := by positivity
  push_cast
  rw [ha]
  field_simp
  ring

/-! ### bounds and convergence -/

private lemma ph_half_le_fact (n : ℕ) : ph (1 / 2) n ≤ n ! := by
  rw [← ph_one]; exact ph_le (by norm_num) (by norm_num) n

private lemma ph_half_le_one_add (k n : ℕ) : ph (1 / 2) n ≤ ph (1 + k) n :=
  ph_le (by norm_num) (by linarith [k.cast_nonneg (α := ℝ)]) n

private lemma ph_le_two_pow (k n : ℕ) : ph (1 / 2 + 2 * k) n ≤ 2 ^ n * ph (1 + k) n := by
  rw [ph, ph, show (2 : ℝ) ^ n = ∏ _i ∈ range n, (2 : ℝ) by simp, ← prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => by linarith

private lemma ph_half_le_shift (k n : ℕ) :
    ph (1 / 2) (n + 1) ≤ ph (1 + k) (n + 1) / (2 * (k + 1)) := by
  rw [ph_shift, ph_shift (1 + (k : ℝ)), le_div_iff₀ (by positivity)]
  have := ph_le (show (0 : ℝ) < 1 / 2 + 1 by norm_num) (show (1 / 2 + 1 : ℝ) ≤ 1 + k + 1 by
    have := k.cast_nonneg (α := ℝ); linarith) n
  have h0 := ph_pos (show (0 : ℝ) < 1 / 2 + 1 by norm_num) n
  nlinarith

private lemma abs_F (k n : ℕ) : |F k n|
    = (6 * n + 4 * k + 1) * ph (1 / 2) n ^ 2 * ph (1 / 2 + 2 * k) n
    / (n ! * ph (1 + k) n ^ 2 * 8 ^ n) := by
  have hA := ph_pos (show (0 : ℝ) < 1 / 2 by norm_num) n
  have hB := ph_pos (show (0 : ℝ) < 1 / 2 + 2 * k by positivity) n
  have hQ := ph_pos (show (0 : ℝ) < 1 + k by positivity) n
  have hf : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  rw [F]
  simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos hA, abs_of_pos hB,
    abs_of_pos hQ, abs_of_pos hf, abs_of_pos (by positivity : (0 : ℝ) < 6 * n + 4 * k + 1)]
  norm_num

private lemma F_bound (k n : ℕ) : |F k n| ≤ (6 * n + 4 * k + 1) * (1 / 4) ^ n := by
  have hA := ph_pos (show (0 : ℝ) < 1 / 2 by norm_num) n
  have hB := ph_pos (show (0 : ℝ) < 1 / 2 + 2 * k by positivity) n
  have hQ := ph_pos (show (0 : ℝ) < 1 + k by positivity) n
  have hf : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  have h1 := ph_half_le_fact n
  have h2 := ph_half_le_one_add k n
  have h3 := ph_le_two_pow k n
  rw [abs_F, div_le_iff₀ (by positivity)]
  have e : (6 * n + 4 * k + 1) * (1 / 4 : ℝ) ^ n * (n ! * ph (1 + k) n ^ 2 * 8 ^ n)
      = (6 * n + 4 * k + 1) * (n ! * ph (1 + k) n * (2 ^ n * ph (1 + k) n)) := by
    rw [show (8 : ℝ) ^ n = 4 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
    field_simp
    rw [← mul_pow]; norm_num
  rw [e]
  have key : ph (1 / 2) n ^ 2 * ph (1 / 2 + 2 * k) n
      ≤ n ! * ph (1 + k) n * (2 ^ n * ph (1 + k) n) := by
    calc ph (1 / 2) n ^ 2 * ph (1 / 2 + 2 * k) n
        = ph (1 / 2) n * ph (1 / 2) n * ph (1 / 2 + 2 * k) n := by ring
      _ ≤ n ! * ph (1 + k) n * (2 ^ n * ph (1 + k) n) := by gcongr
  rw [mul_assoc (6 * (n : ℝ) + 4 * k + 1)]
  exact mul_le_mul_of_nonneg_left key (by positivity)

private lemma tail_coeff_bound (k n : ℕ) :
    (6 * ((n + 1 : ℕ) : ℝ) + 4 * k + 1) / (2 * (k + 1)) ≤ 3 * (n + 1) + 2 := by
  rw [div_le_iff₀ (by positivity)]
  push_cast
  nlinarith [k.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)]

private lemma F_bound_succ (k n : ℕ) : |F k (n + 1)| ≤ (3 * (n + 1) + 2) * (1 / 4) ^ (n + 1) := by
  have hA := ph_pos (show (0 : ℝ) < 1 / 2 by norm_num) (n + 1)
  have hB := ph_pos (show (0 : ℝ) < 1 / 2 + 2 * k by positivity) (n + 1)
  have hQ := ph_pos (show (0 : ℝ) < 1 + k by positivity) (n + 1)
  have hf : (0 : ℝ) < (n + 1)! := by exact_mod_cast (n + 1).factorial_pos
  have h1 := ph_half_le_fact (n + 1)
  have h2 := ph_half_le_shift k n
  have h3 := ph_le_two_pow k (n + 1)
  rw [abs_F, div_le_iff₀ (by positivity)]
  have hk : (0 : ℝ) < 2 * (k + 1) := by positivity
  have hc := tail_coeff_bound k n
  have e : (3 * (n + 1) + 2) * (1 / 4 : ℝ) ^ (n + 1)
      * ((n + 1)! * ph (1 + k) (n + 1) ^ 2 * 8 ^ (n + 1))
      = (3 * (n + 1) + 2) * ((n + 1)! * ph (1 + k) (n + 1)
        * (2 ^ (n + 1) * ph (1 + k) (n + 1))) := by
    rw [show (8 : ℝ) ^ (n + 1) = 4 ^ (n + 1) * 2 ^ (n + 1) by rw [← mul_pow]; norm_num]
    field_simp
    rw [← mul_pow]; norm_num
  rw [e]
  calc (6 * ((n + 1 : ℕ) : ℝ) + 4 * k + 1) * ph (1 / 2) (n + 1) ^ 2 * ph (1 / 2 + 2 * k) (n + 1)
      = ((6 * ((n + 1 : ℕ) : ℝ) + 4 * k + 1) / (2 * (k + 1))) * ph (1 / 2) (n + 1)
          * ((2 * (k + 1)) * ph (1 / 2) (n + 1)) * ph (1 / 2 + 2 * k) (n + 1) := by field_simp
    _ ≤ (3 * (n + 1) + 2) * (n + 1)! * ph (1 + k) (n + 1) * (2 ^ (n + 1) * ph (1 + k) (n + 1)) := by
        have h2' : (2 * (k + 1)) * ph (1 / 2) (n + 1) ≤ ph (1 + k) (n + 1) := by
          rw [le_div_iff₀ hk] at h2; linarith
        gcongr
    _ = _ := by ring

private lemma summable_bound (c : ℝ) : Summable fun n : ℕ => (6 * n + c) * (1 / 4 : ℝ) ^ n := by
  have h1 : Summable fun n : ℕ => (n : ℝ) * (1 / 4 : ℝ) ^ n :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)).congr
      fun n => by simp
  have h2 := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  exact ((h1.mul_left 6).add (h2.mul_left c)).congr fun n => by ring

private lemma summable_F (k : ℕ) : Summable (F k) :=
  Summable.of_norm_bounded (summable_bound (4 * k + 1)) fun n => by
    rw [Real.norm_eq_abs]; simpa [add_assoc] using F_bound k n

private noncomputable def S (k : ℕ) : ℝ := ∑' n, F k n

/-! ### the recursion `S(k+1) = r_k S(k)` -/

private lemma G_zero (k : ℕ) : G k 0 = 0 := by simp [G]

private lemma tendsto_certificate (k : ℕ) (c : ℝ) {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun n : ℕ => c * n / (6 * n + 4 * k + 1) * f n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => c * n / (6 * n + 4 * k + 1)) atTop (𝓝 (c / 6)) := by
    simpa only [zero_add, add_comm (4 * (k : ℝ) + 1), ← add_assoc] using
      tendsto_add_mul_div_add_mul_atTop_nhds (0 : ℝ) (4 * k + 1) c (by norm_num : (6 : ℝ) ≠ 0)
  simpa only [mul_zero] using h.mul hf.tendsto_atTop_zero

private lemma G_tendsto (k : ℕ) : Tendsto (G k) atTop (𝓝 0) := by
  refine (tendsto_certificate k (4 * r k) (summable_F k)).congr fun n => ?_
  rw [G, F]; field_simp

private lemma tsum_eq_mul_prod_of_cert {f g : ℕ → ℕ → ℝ} {a : ℕ → ℝ}
    (hf : ∀ k, Summable (f k))
    (hcert : ∀ k n, f (k + 1) n - a k * f k n = g k (n + 1) - g k n)
    (hzero : ∀ k, g k 0 = 0) (hg : ∀ k, Tendsto (g k) atTop (𝓝 0)) (k : ℕ) :
    (∑' n, f k n) = (∑' n, f 0 n) * ∏ i ∈ range k, a i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := ((hf (k + 1)).hasSum.sub ((hf k).hasSum.mul_left (a k))).tendsto_sum_nat
    simp only [hcert, sum_range_sub, hzero, sub_zero] at hs
    rw [sub_eq_zero.mp (tendsto_nhds_unique hs (hg k)), ih, prod_range_succ]
    ring

/-- the partial products `∏_{i<k} r_i`. -/
private noncomputable def Pr (k : ℕ) : ℝ := ∏ i ∈ range k, r i

private lemma r_pos (k : ℕ) : 0 < r k := by unfold r; positivity

private lemma Pr_pos (k : ℕ) : 0 < Pr k := prod_pos fun i _ => r_pos i

private theorem S_eq (k : ℕ) : S k = S 0 * Pr k :=
  tsum_eq_mul_prod_of_cert summable_F cert G_zero G_tendsto k

/-! ### `S(k) ~ 4k+1` -/

private lemma F_zero (k : ℕ) : F k 0 = 4 * k + 1 := by simp [F, ph_zero]

private noncomputable def C : ℝ := ∑' n : ℕ, (3 * ((n : ℝ) + 1) + 2) * (1 / 4 : ℝ) ^ (n + 1)

private lemma summable_C : Summable
    fun n : ℕ => (3 * ((n : ℝ) + 1) + 2) * (1 / 4 : ℝ) ^ (n + 1) := by
  have := (summable_bound 5).comp_injective (add_left_injective 1)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) this
  simp only [Function.comp, Nat.cast_add, Nat.cast_one]
  gcongr <;> norm_num

private lemma tail_bound {f : ℕ → ℕ → ℝ} (hf : ∀ k, Summable (f k))
    (hzero : ∀ k, f k 0 = 4 * k + 1)
    (hbound : ∀ k n, |f k (n + 1)| ≤ (3 * (n + 1) + 2) * (1 / 4) ^ (n + 1)) (k : ℕ) :
    |(∑' n, f k n) - (4 * k + 1)| ≤ C := by
  rw [(hf k).tsum_eq_zero_add, hzero, add_sub_cancel_left]
  have hs := (hf k).comp_injective (add_left_injective 1)
  calc |∑' n, f k (n + 1)| ≤ ∑' n, |f k (n + 1)| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
    _ ≤ C := Summable.tsum_le_tsum (hbound k) hs.abs summable_C

private lemma initial_sum_eq {s p : ℕ → ℝ} {B L : ℝ} (hs : ∀ k, s k = s 0 * p k)
    (hp : ∀ k, 0 < p k) (htail : ∀ k, |s k - (4 * k + 1)| ≤ B)
    (hlim : Tendsto (fun k : ℕ => (4 * k + 1) / p k) atTop (𝓝 L)) : s 0 = L := by
  have hd : Tendsto (fun k : ℕ => 4 * (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have h0 : Tendsto (fun k : ℕ => (s k - (4 * k + 1)) / (4 * k + 1)) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (b := -B) (B := B)
      (.of_forall fun k => (abs_le.mp (htail k)).1) (.of_forall fun k => (abs_le.mp (htail k)).2) hd
  -- The product of (4k + 1) / p k and s k / (4k + 1) is constant, equal to s 0.
  have h := hlim.mul (h0.const_add 1)
  rw [add_zero, mul_one] at h
  refine tendsto_nhds_unique tendsto_const_nhds (h.congr fun k => ?_)
  rw [hs k]
  have := hp k
  field_simp
  ring

/-! ### the Wallis limit -/

private lemma tendsto_wallis_factor :
    Tendsto (fun k : ℕ => (4 * (k : ℝ) + 1) / (2 * k + 1)) atTop (𝓝 2) := by
  simpa only [add_comm (1 : ℝ), show (4 : ℝ) / 2 = 2 by norm_num] using
    tendsto_add_mul_div_add_mul_atTop_nhds 1 1 4 (by norm_num : (2 : ℝ) ≠ 0)

open Real.Wallis in
private lemma wallis_identity (k : ℕ) :
    ((4 * k + 1) / Pr k) ^ 2 * ((2 * k + 1) * W (2 * k) * W k) = 4 * k + 1 := by
  induction k with
  | zero => simp [Pr, W]
  | succ k ih =>
    have hP := Pr_pos k
    have hW1 := W_pos (2 * k)
    have hW2 := W_pos k
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, W_succ, W_succ, W_succ, Pr, prod_range_succ, ← Pr]
    push_cast at ih ⊢
    have hr : r k = 16 * ((k : ℝ) + 1) ^ 2 / ((4 * k + 1) * (4 * k + 3)) := rfl
    rw [hr]
    have hk1 : (0 : ℝ) < 4 * k + 1 := by positivity
    have e : ((4 * k + 1) / Pr k) ^ 2 = (4 * k + 1) / ((2 * k + 1) * W (2 * k) * W k) := by
      rw [eq_div_iff (by positivity)]; exact ih
    have e2 : ((4 * ((k : ℝ) + 1) + 1)
        / (Pr k * (16 * (k + 1) ^ 2 / ((4 * k + 1) * (4 * k + 3))))) ^ 2
        = ((4 * k + 1) / Pr k) ^ 2 * ((4 * k + 5) * (4 * k + 3) / (16 * (k + 1) ^ 2)) ^ 2 := by
      field_simp; ring
    rw [e2, e]
    field_simp
    ring

open Real.Wallis in
private lemma ratio_tendsto : Tendsto (fun k : ℕ => (4 * k + 1) / Pr k) atTop (𝓝 (2 * √2 / π)) := by
  have hW := tendsto_W_nhds_pi_div_two
  have hW2 : Tendsto (fun k : ℕ => W (2 * k)) atTop (𝓝 (π / 2)) :=
    hW.comp (tendsto_id.const_mul_atTop' (by norm_num))
  have hsq : Tendsto (fun k : ℕ => ((4 * k + 1) / Pr k) ^ 2) atTop (𝓝 (2 / (π / 2 * (π / 2)))) := by
    have := (tendsto_wallis_factor.div (hW2.mul hW) (by positivity))
    refine this.congr fun k => ?_
    have h := wallis_identity k
    have hpos : 0 < (2 * (k : ℝ) + 1) * W (2 * k) * W k := by
      have := W_pos (2 * k); have := W_pos k; positivity
    change (4 * (k : ℝ) + 1) / (2 * k + 1) / (W (2 * k) * W k) = _
    rw [(eq_div_iff hpos.ne').mpr h]
    have := W_pos (2 * k); have := W_pos k
    field_simp
  have hs := hsq.sqrt
  have hval : Real.sqrt (2 / (π / 2 * (π / 2))) = 2 * √2 / π := by
    rw [show 2 / (π / 2 * (π / 2)) = (2 * √2 / π) ^ 2 by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; field_simp]
    exact Real.sqrt_sq (by positivity)
  rw [hval] at hs
  refine hs.congr fun k => ?_
  exact Real.sqrt_sq (div_pos (by positivity) (Pr_pos k)).le

/-! ### the series -/

private theorem S_zero : S 0 = 2 * √2 / π :=
  initial_sum_eq S_eq Pr_pos (tail_bound summable_F F_zero F_bound_succ) ratio_tendsto

/-- **Ramanujan-type series for `1/π`**: `Σ (−1)ⁿ (6n+1) ((1/2)_n)³/(n!³ 8ⁿ) = 2√2/π`. -/
private theorem alternating_half_parameter_hasSum :
    HasSum (fun n : ℕ => (-1) ^ n * (6 * n + 1) * ((ascPochhammer ℝ n).eval (1 / 2)) ^ 3
      / ((n ! : ℝ) ^ 3 * 8 ^ n)) (2 * √2 / π) := by
  simp only [← ph_eq_eval]
  rw [← S_zero]
  convert (summable_F 0).hasSum using 1 <;> try rfl
  funext n
  simp only [F, Nat.cast_zero, mul_zero, add_zero, ph_one]
  rw [show (-8 : ℝ) ^ n = (-1) ^ n * 8 ^ n by rw [← mul_pow]; norm_num]
  have hf : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  have : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  field_simp
  rw [← pow_mul, show n * 2 = 2 * n by ring, pow_mul]; norm_num

/-! ## Ramanujan's first series: `Σ (6n+1)((1/2)_n)³/(n!³ 4ⁿ) = 4/π`

The same method with `F(k,n) = (6n+4k+1)(1/2)_n³/(n!(1+k)_n² 4ⁿ)`,
`r_k = ((2k+2)/(2k+1))²`, certificate
`G(k,n) = 8 r_k n/(6n+4k+1) · F(k,n)`, and `∏_{i<k} r_i = (2k+1) W_k`. -/

namespace Four

private noncomputable def r (k : ℕ) : ℝ := ((2 * (k : ℝ) + 2) / (2 * k + 1)) ^ 2

private noncomputable def F (k n : ℕ) : ℝ :=
  (6 * n + 4 * k + 1) * ph (1 / 2) n ^ 3 / (n ! * ph (1 + k) n ^ 2 * 4 ^ n)

private noncomputable def G (k n : ℕ) : ℝ :=
  8 * r k * n * ph (1 / 2) n ^ 3 / (n ! * ph (1 + k) n ^ 2 * 4 ^ n)

private lemma cert (k n : ℕ) : F (k + 1) n - r k * F k n = G k (n + 1) - G k n := by
  have hQ := ph_pos (show (0 : ℝ) < 1 + k by positivity) n
  have hA := ph_pos (show (0 : ℝ) < 1 / 2 by norm_num) n
  simp only [F, G, r, ph_one_add_succ k n, ph_succ, Nat.factorial_succ, pow_succ]
  have hf : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  have hk1 : (0 : ℝ) < 1 + k + n := by positivity
  have hk2 : (0 : ℝ) < 2 * k + 1 := by positivity
  push_cast
  field_simp
  ring

private lemma abs_F (k n : ℕ) : |F k n| = F k n := abs_of_nonneg (by
  have := ph_pos (show (0 : ℝ) < 1 / 2 by norm_num) n
  have := ph_pos (show (0 : ℝ) < 1 + k by positivity) n
  unfold F; positivity)

private lemma F_le (k n : ℕ) (c : ℝ) (hc : ph (1 / 2) n ≤ c * ph (1 + k) n) :
    F k n ≤ (6 * n + 4 * k + 1) * c * (1 / 4) ^ n := by
  have hA := ph_pos (show (0 : ℝ) < 1 / 2 by norm_num) n
  have hQ := ph_pos (show (0 : ℝ) < 1 + k by positivity) n
  have hf : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  have h1 := ph_half_le_fact n
  have h2 := ph_half_le_one_add k n
  rw [F, div_le_iff₀ (by positivity)]
  have e : (6 * n + 4 * k + 1) * c * (1 / 4 : ℝ) ^ n * (n ! * ph (1 + k) n ^ 2 * 4 ^ n)
      = (6 * n + 4 * k + 1) * (n ! * ph (1 + k) n * (c * ph (1 + k) n)) := by
    have h4 : (1 / 4 : ℝ) ^ n * 4 ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((6 * n + 4 * k + 1) * c * n ! * ph (1 + k) n ^ 2) * h4
  rw [e]
  have key : ph (1 / 2) n ^ 3 ≤ n ! * ph (1 + k) n * (c * ph (1 + k) n) := by
    calc ph (1 / 2) n ^ 3 = ph (1 / 2) n * ph (1 / 2) n * ph (1 / 2) n := by ring
      _ ≤ n ! * ph (1 + k) n * (c * ph (1 + k) n) := by gcongr
  exact mul_le_mul_of_nonneg_left key (by positivity)

private lemma F_bound (k n : ℕ) : |F k n| ≤ (6 * n + 4 * k + 1) * (1 / 4) ^ n := by
  rw [abs_F]
  simpa using F_le k n 1 (by rw [one_mul]; exact ph_half_le_one_add k n)

private lemma F_bound_succ (k n : ℕ) : |F k (n + 1)| ≤ (3 * (n + 1) + 2) * (1 / 4) ^ (n + 1) := by
  rw [abs_F]
  have h := F_le k (n + 1) (1 / (2 * (k + 1))) (by
    rw [one_div_mul_eq_div]; exact ph_half_le_shift k n)
  refine h.trans ?_
  gcongr
  rw [mul_one_div]
  exact tail_coeff_bound k n

private lemma summable_F (k : ℕ) : Summable (F k) :=
  Summable.of_norm_bounded (summable_bound (4 * k + 1)) fun n => by
    rw [Real.norm_eq_abs]; simpa [add_assoc] using F_bound k n

private noncomputable def S (k : ℕ) : ℝ := ∑' n, F k n

private lemma G_zero (k : ℕ) : G k 0 = 0 := by simp [G]

private lemma r_pos (k : ℕ) : 0 < r k := by unfold r; positivity

private lemma G_tendsto (k : ℕ) : Tendsto (G k) atTop (𝓝 0) := by
  refine (tendsto_certificate k (8 * r k) (summable_F k)).congr fun n => ?_
  rw [G, F]; field_simp

private noncomputable def Pr (k : ℕ) : ℝ := ∏ i ∈ range k, r i

private lemma Pr_pos (k : ℕ) : 0 < Pr k := prod_pos fun i _ => r_pos i

private theorem S_eq (k : ℕ) : S k = S 0 * Pr k :=
  tsum_eq_mul_prod_of_cert summable_F cert G_zero G_tendsto k

private lemma F_zero (k : ℕ) : F k 0 = 4 * k + 1 := by simp [F, ph_zero]

open Real.Wallis in
private lemma Pr_eq (k : ℕ) : Pr k = (2 * k + 1) * W k := by
  induction k with
  | zero => simp [Pr, W]
  | succ k ih =>
    rw [Pr, prod_range_succ, ← Pr, ih, W_succ, r]
    push_cast
    field_simp
    ring

open Real.Wallis in
private lemma ratio_tendsto : Tendsto (fun k : ℕ => (4 * k + 1) / Pr k) atTop (𝓝 (4 / π)) := by
  have := tendsto_wallis_factor.div tendsto_W_nhds_pi_div_two (by positivity)
  rw [show (2 : ℝ) / (π / 2) = 4 / π by field_simp; ring] at this
  refine this.congr fun k => ?_
  change (4 * (k : ℝ) + 1) / (2 * k + 1) / W k = _
  rw [Pr_eq]
  have := W_pos k
  field_simp

private theorem S_zero : S 0 = 4 / π :=
  initial_sum_eq S_eq Pr_pos (tail_bound summable_F F_zero F_bound_succ) ratio_tendsto

end Four

/-- **Ramanujan's first series for `1/π`** (*Modular equations and approximations to π*, 1914):
`Σ (6n+1) ((1/2)_n)³/(n!³ 4ⁿ) = 4/π`, i.e. `1 + 7·(1/2)³/4 + 13·((1·3)/(2·4))³/4² + ⋯ = 4/π`. -/
private theorem positive_half_parameter_hasSum :
    HasSum (fun n : ℕ => (6 * n + 1) * ((ascPochhammer ℝ n).eval (1 / 2)) ^ 3 /
      ((n ! : ℝ) ^ 3 * 4 ^ n)) (4 / π) := by
  simp only [← ph_eq_eval]
  rw [← Four.S_zero]
  convert (Four.summable_F 0).hasSum using 1 <;> try rfl
  funext n
  simp only [Four.F, Nat.cast_zero, mul_zero, add_zero, ph_one]
  have hf : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  field_simp

end MathlibExt.Analysis.Ramanujan.HalfParameter

namespace MathlibExt.Analysis.Ramanujan

open HalfParameter Finset

private theorem half_mul_four_pow (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2) * 4 ^ n = (n.centralBinom : ℝ) * n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : ((n + 1 : ℕ) : ℝ) * ((n + 1).centralBinom : ℝ) =
        2 * (2 * n + 1) * (n.centralBinom : ℝ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ n
    rw [ascPochhammer_succ_eval, pow_succ, Nat.factorial_succ]
    push_cast at hc ⊢
    linear_combination 2 * (2 * n + 1) * ih - n.factorial * hc

/-- Ramanujan's equation (28): the series with terms $(6n+1)\binom{2n}{n}^3/256^n$,
starting at $n=0$, converges to $4/\pi$.

Source: S. Ramanujan, *Modular equations and approximations to π* (1914), equation (28). -/
public theorem hasSum_centralBinom_cube_div_256 :
    HasSum (fun n : ℕ => (6 * n + 1 : ℝ) * (n.centralBinom : ℝ) ^ 3 / 256 ^ n) (4 / Real.pi) := by
  apply positive_half_parameter_hasSum.congr_fun
  intro n
  have h := half_mul_four_pow n
  have hp : (256 : ℝ) ^ n = (4 ^ n) ^ 3 * 4 ^ n := by
    rw [← pow_mul, ← pow_add, show n * 3 + n = 4 * n by omega, pow_mul]; norm_num
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [hp, (eq_div_iff (by positivity : (4 : ℝ) ^ n ≠ 0)).2 h]
  field_simp

/-- The alternating companion series with terms $(-1)^n(6n+1)\binom{2n}{n}^3/512^n$,
starting at $n=0$, converges to $2\sqrt{2}/\pi$.

Source: Jesús Guillera, *On WZ-pairs which prove Ramanujan series*,
[Table I](https://arxiv.org/abs/0904.0406v3), the row with $s=1/2$ and $z=-1/8$. -/
public theorem hasSum_centralBinom_cube_div_neg512 :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n * (6 * n + 1) * (n.centralBinom : ℝ) ^ 3 / 512 ^ n)
      (2 * Real.sqrt 2 / Real.pi) := by
  apply alternating_half_parameter_hasSum.congr_fun
  intro n
  have h := half_mul_four_pow n
  have hp : (512 : ℝ) ^ n = (4 ^ n) ^ 3 * 8 ^ n := by
    rw [show (512 : ℝ) = 4 ^ 3 * 8 by norm_num, mul_pow, ← pow_mul, ← pow_mul]; ring_nf
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [hp, (eq_div_iff (by positivity : (4 : ℝ) ^ n ≠ 0)).2 h]
  field_simp

end MathlibExt.Analysis.Ramanujan
