/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Occupancy
public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Poisson
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform error for the joint Poisson approximation

The backward equation for two independent rate-one-half Poisson processes has the same
generator as the discrete one-variable occupancy update. The local error is quadratic in
the time step, uniformly in both target counts.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Occupancy

noncomputable section

open Finset Rates
open scoped BigOperators

private def term (i a : ℕ) (t : ℝ) : ℝ :=
  if a ≤ i then (t / 2) ^ (i-a) / (i-a).factorial else 0

private theorem term_deriv (i a : ℕ) (t : ℝ) :
    HasDerivAt (term i a) (term i (a+1) t / 2) t := by
  rcases lt_trichotomy a i with h|h|h
  · set r := i - (a+1) with hr
    have hi : i-a = r+1 := by omega
    have hg : term i a = fun t : ℝ => (t/2)^(r+1) / (r+1).factorial := by
      funext x; simp [term, h.le, hi]
    rw [hg]
    have ha : a+1 ≤ i := by omega
    simp only [term, ha, ↓reduceIte, ← hr]
    convert (((hasDerivAt_id' t).div_const 2).pow (r+1)).div_const
      ((r+1).factorial : ℝ) using 1
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    have hp : 0 < (r.factorial : ℝ) := by positivity
    field_simp
  · subst i
    have he : term a a = fun _ => 1 := by funext; simp [term]
    rw [he]
    simpa [term] using (hasDerivAt_const t (1 : ℝ))
  · have he : term i a = fun _ => 0 := by funext; simp [term, not_le.mpr h]
    rw [he]
    simpa [term, show ¬a+1 ≤ i by omega] using (hasDerivAt_const t (0 : ℝ))

private theorem term_mem (i a : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ term i a t ∧ term i a t ≤ Real.exp (t/2) := by
  unfold term
  split
  · refine ⟨by positivity, ?_⟩
    exact (single_le_sum (f := fun k : ℕ => (t/2)^k / k.factorial)
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_self (i-a)))).trans
        (Real.sum_le_exp_of_nonneg (by positivity) _)
  · exact ⟨le_rfl, (Real.exp_pos _).le⟩

private def future (i j : ℕ) (t : ℝ) : TestFn := fun a b =>
  Real.exp (-t) * term i a t * term j b t

private theorem future_mem (i j a b : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    future i j t a b ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hi,hi'⟩ := term_mem i a ht
  obtain ⟨hj,hj'⟩ := term_mem j b ht
  unfold future
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ Real.exp (-t) * Real.exp (t/2) * Real.exp (t/2) := by gcongr
    _ = 1 := by rw [← Real.exp_add, ← Real.exp_add, show -t+t/2+t/2=0 by ring, Real.exp_zero]

private def L (g : TestFn) (a b : ℕ) : ℝ := (g (a+1) b + g a (b+1))/2 - g a b

private theorem future_deriv (i j a b : ℕ) (t : ℝ) :
    HasDerivAt (fun s => future i j s a b) (L (future i j t) a b) t := by
  have h := (((hasDerivAt_id' t).neg.exp).mul (term_deriv i a t)).mul (term_deriv j b t)
  convert h using 1
  · rfl
  · simp only [L, future, Pi.mul_apply, Pi.neg_apply]
    ring

private theorem future_lip (i j a b : ℕ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    |future i j s a b - future i j t a b| ≤ |s-t| := by
  have hh (x : ℝ) (hx : x ∈ Set.Ici (0 : ℝ)) : ‖L (future i j x) a b‖ ≤ 1 := by
    have h₁ := future_mem i j (a+1) b hx
    have h₂ := future_mem i j a (b+1) hx
    have h₃ := future_mem i j a b hx
    rw [Real.norm_eq_abs, abs_le, L]
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]
  have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (future_deriv i j a b x).hasDerivWithinAt) hh ht hs
  simpa only [Real.norm_eq_abs, one_mul] using h

private theorem local_error (i j a b : ℕ) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 < h) :
    |future i j (t+h) a b - (future i j t a b + L (future i j t) a b * h)| ≤ 2 * h^2 := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (fun s => future i j s a b)
    (fun s => L (future i j s) a b) (lt_add_of_pos_right t hh)
    (fun x _ => (future_deriv i j a b x).continuousAt.continuousWithinAt)
    (fun x _ => future_deriv i j a b x)
  rw [add_sub_cancel_left, eq_div_iff hh.ne'] at he
  have hd (x y : ℕ) := abs_le.mp (future_lip i j x y ht (ht.trans hc.1.le))
  have hdiff : |L (future i j c) a b - L (future i j t) a b| ≤ 2*h := by
    have hcd : |c-t| ≤ h := by rw [abs_of_pos (sub_pos.mpr hc.1)]; linarith [hc.2]
    rw [abs_le]
    unfold L
    constructor <;> linarith [hd (a+1) b,hd a (b+1),hd a b]
  rw [show future i j (t+h) a b - (future i j t a b + L (future i j t) a b * h) =
      (L (future i j c) a b - L (future i j t) a b) * h by linarith only [he],
    abs_mul, abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_right hdiff hh.le).trans (by ring_nf; exact le_rfl)

variable {n : ℕ}

private theorem step_error [NeZero n] (i j a b : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |act n (future i j t) a b - future i j (t+1/n) a b| ≤ 2 * (1 / (n : ℝ))^2 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  rw [abs_sub_comm, show act n (future i j t) a b =
    future i j t a b + L (future i j t) a b * (1/n) by unfold act L; field_simp; ring]
  exact local_error _ _ _ _ ht (by positivity)

private theorem mean_diff {α : Type} [Fintype α] [Nonempty α] {f g : α → ℝ} {r : ℝ}
    (h : ∀ x, |f x - g x| ≤ r) : |(𝔼 x, f x) - (𝔼 x, g x)| ≤ r := by
  rw [← expect_sub_distrib, abs_le]
  constructor
  · rw [← expect_const (s := (univ : Finset α)) univ_nonempty (-r)]
    exact expect_le_expect fun x _ => (abs_le.mp (h x)).1
  · exact expect_le univ_nonempty fun x _ => (abs_le.mp (h x)).2

private theorem word_approx [NeZero n] (k i j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |(𝔼 w : Word n k, stat w (future i j t)) - n * future i j (t + k / (n : ℝ)) 0 0| ≤
      k * ((n : ℝ) * (2 * (1 / n)^2)) := by
  induction k generalizing t with
  | zero => rw [expect_word_zero]; simp
  | succ k ih =>
    have hstep := mean_diff (f := fun w : Word n k => stat w (act n (future i j t)))
      (g := fun w => stat w (future i j (t+1/n))) (r := (n : ℝ) * (2 * (1 / n)^2)) (by
        intro w
        rw [stat, stat, ← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        refine (sum_le_sum (fun v _ => step_error (n := n) i j
          (count w (v,true)) (count w (v,false)) ht)).trans ?_
        simp)
    rw [expect_word_succ, Nat.cast_succ,
      show t + (k+1) / (n : ℝ) = (t+1/n) + k/n by ring]
    exact (abs_sub_le _ _ _).trans
      ((add_le_add hstep (ih (add_nonneg ht (by positivity)))).trans (by ring_nf; exact le_rfl))

/-- Indicator of one specific pair of signed degrees. -/
def cell (i j : ℕ) : TestFn := fun a b => if a = i ∧ b = j then 1 else 0

private theorem term_zero (i a : ℕ) : term i a 0 = if a = i then 1 else 0 := by
  rcases lt_trichotomy a i with ha|ha|ha
  · simp [term, ha.le, ha.ne, Nat.sub_ne_zero_of_lt ha]
  · simp [term, ha]
  · simp [term, not_le.mpr ha, ha.ne']

private theorem future_zero (i j : ℕ) : future i j 0 = cell i j := by
  funext a b
  simp only [future, term_zero, neg_zero, Real.exp_zero, one_mul, cell]
  split_ifs <;> simp_all

private theorem future_q (i j : ℕ) : future i j q 0 0 = freq i * freq j := by
  have hq : q / 2 = mu := by rw [q_eq]; ring
  simp only [future, term, Nat.zero_le, ↓reduceIte, Nat.sub_zero, freq, hq]
  rw [q_eq, two_mul, Real.exp_neg, Real.exp_add]
  field_simp

private theorem cell_bias [NeZero n] {k : ℕ} (i j : ℕ) (hk : (k : ℝ) ≤ q * n)
    (hl : q * n ≤ (k : ℝ) + 3) :
    |(𝔼 w : Word n k, stat w (cell i j)) - n * (freq i * freq j)| ≤ 25 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have h₁ := word_approx (n := n) k i j (t := 0) le_rfl
  rw [future_zero, zero_add] at h₁
  have h₂ := future_lip i j 0 0 q_pos.le (by positivity : 0 ≤ (k : ℝ) / n)
  rw [future_q, abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hn).2 hk))] at h₂
  have h₃ : |(n : ℝ) * future i j (k/n) 0 0 - n * (freq i * freq j)| ≤ 3 := by
    rw [← mul_sub, abs_mul, abs_of_pos hn]
    refine (mul_le_mul_of_nonneg_left h₂ hn.le).trans ?_
    rw [mul_neg, mul_sub, mul_div_cancel₀ _ hn.ne']
    linarith
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₃).trans ?_)
  unfold q at hk
  field_simp
  linarith

-- For `n ≠ 0` and `q*n - 3 ≤ k ≤ q*n`, the mean squared error for each cell is at most `1280*n`.
theorem mean_square [NeZero n] {k : ℕ} (i j : ℕ) (hk : (k : ℝ) ≤ q * n)
    (hl : q * n ≤ (k : ℝ) + 3) :
    (𝔼 w : Word n k, (stat w (cell i j) - n * (freq i * freq j))^2) ≤ 1280 * (n : ℝ) := by
  let c := (𝔼 v : Word n k, stat v (cell i j))
  have hb : |c - n * (freq i * freq j)| ≤ 25 := cell_bias i j hk hl
  have hsq : (c - n * (freq i * freq j))^2 ≤ 625 := by
    rw [abs_le] at hb
    nlinarith [hb.1,hb.2]
  have hv : (𝔼 w : Word n k, (stat w (cell i j) - c)^2) ≤ k := by
    apply stat_variance
    intro a b
    unfold cell
    split <;> simp
  have ha (w : Word n k) : (stat w (cell i j) - n * (freq i * freq j))^2 ≤
      2 * (stat w (cell i j) - c)^2 + 1250 := by
    nlinarith only [hsq, sq_nonneg ((stat w (cell i j) - c) - (c - n * (freq i * freq j)))]
  refine (expect_le_expect fun w _ => ha w).trans ?_
  rw [expect_add_distrib, ← mul_expect, expect_const univ_nonempty]
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  unfold q at hk
  linarith

-- For `n ≠ 0`, `b ≥ 1` and `k ≤ q*n`, bound the expected exponential statistic linearly in `n`.
theorem expWeight_bound [NeZero n] {k : ℕ} {b : ℝ} (hb : 1 ≤ b) (hk : (k : ℝ) ≤ q * n) :
    (𝔼 w : Word n k, stat w (expWeight b)) ≤ n * Real.exp (q * (b-1)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have h₁ : 0 ≤ b - 1 := sub_nonneg.mpr hb
  rw [expect_expWeight]
  apply mul_le_mul_of_nonneg_left _ hn.le
  calc
    _ ≤ Real.exp ((b-1)/n)^k := pow_le_pow_left₀ (by positivity)
      (by rw [add_comm]; exact Real.add_one_le_exp _) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp, ← mul_div_assoc, div_le_iff₀ hn]
      nlinarith only [mul_le_mul_of_nonneg_right hk h₁]

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Occupancy
