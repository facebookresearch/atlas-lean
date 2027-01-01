/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import MathlibExt.Dynamics.BourgainErgodic.Inverse
import Mathlib.Algebra.Ring.GeomSum

/-!
# Squared character sums on a finite grid

Sum the first `J` characters starting at frequency zero. The squared
modulus of their sum has mass `J²` on every translate of the grid
of `J` equally spaced nodes.
Away from the endpoints of the unit interval the geometric sum is
bounded by the reciprocal of the distance to the nearer endpoint.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.QuotientPrimeStrip

open Finset Real
open scoped FourierTransform

/-- Squared modulus of the sum of the first `J` characters at `x`,
starting with frequency zero. -/
def energy (J : ℕ) (x : ℝ) : ℝ :=
  ‖∑ v ∈ range J, (𝐞 (v * x) : ℂ)‖ ^ 2

/-- The Fourier sums of a finite sample at the positive integer
frequencies below `J` have norm at most `B`. -/
def SmallSums (s : Finset ℕ) (x : ℕ → ℝ) (J : ℕ) (B : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → k < J → ‖∑ p ∈ s, (𝐞 (k * x p) : ℂ)‖ ≤ B

variable {J : ℕ} {B : ℝ} {s : Finset ℕ} {x : ℕ → ℝ}

private lemma geom_character (J : ℕ) (x : ℝ) :
    (∑ v ∈ range J, (𝐞 (v * x) : ℂ)) * ((𝐞 x : ℂ) - 1) = (𝐞 (J * x) : ℂ) - 1 := by
  have he (v : ℕ) : (𝐞 (v * x) : ℂ) = (𝐞 x : ℂ) ^ v := by
    rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, Circle.coe_pow]
  simp_rw [he]
  exact geom_sum_mul _ _

private lemma gap_eq {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    PolynomialAverages.gap t = min t (1 - t) := by
  rw [PolynomialAverages.gap, abs_sub_round_eq_min, Int.fract_eq_self.mpr ⟨ht.le, hu⟩]

/-- On `[δ,1-δ]` with `δ > 0` the squared character sum is at most
`(1/δ)²` by `PolynomialAverages.linear_sum`, since the nearest integer is at least `δ` away. -/
theorem energy_le (J : ℕ) {δ t : ℝ} (hδ : 0 < δ) (hl : δ ≤ t) (hu : t ≤ 1 - δ) :
    energy J t ≤ (1 / δ) ^ 2 := by
  unfold energy
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [le_div_iff₀ hδ]
  have hgap : δ ≤ PolynomialAverages.gap t := by
    rw [gap_eq (hδ.trans_le hl) (by linarith)]
    exact le_min hl (by linarith)
  exact (mul_le_mul_of_nonneg_left hgap (norm_nonneg _)).trans
    (PolynomialAverages.linear_sum t J)

/-- The equally spaced sample has zero Fourier sums at frequencies
`1,…,J-1`, by geometric summation. -/
theorem grid_sums (J : ℕ) : SmallSums (range J) (fun j => j / (J : ℝ)) J 0 := by
  intro k hk hkJ
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast hk
  have hJ : (k : ℝ) < J := by exact_mod_cast hkJ
  have hJ₀ := hk₀.trans hJ
  have ht := (div_pos hk₀ hJ₀)
  have hu := (div_lt_one hJ₀).2 hJ
  have hne : (𝐞 (k / (J : ℝ)) : ℂ) - 1 ≠ 0 := by
    have hp : 0 < PolynomialAverages.gap (k / (J : ℝ)) := by
      rw [gap_eq ht hu]
      exact lt_min ht (sub_pos.mpr hu)
    exact norm_pos_iff.mp ((mul_pos (by norm_num : (0 : ℝ) < 4) hp).trans_le
      (PolynomialAverages.chord _).1)
  have he : 𝐞 ((J : ℝ) * (k / (J : ℝ))) = 1 := by
    rw [mul_div_cancel₀ _ hJ₀.ne', fourierChar_apply']
    exact_mod_cast Circle.exp_two_pi_mul_int (k : ℤ)
  have H := geom_character J (k / (J : ℝ))
  rw [he, Circle.coe_one, sub_self] at H
  have hmul (v : ℕ) : (k : ℝ) * (v / (J : ℝ)) = v * (k / (J : ℝ)) := by ring
  simp_rw [hmul]
  rw [(mul_eq_zero.mp H).resolve_right hne, norm_zero]

/-- Reflection about `c/2` preserves the upper bound on the Fourier
sums, by conjugating and multiplying by a character of norm one. -/
theorem SmallSums.reflect (hx : SmallSums s x J B) (c : ℝ) :
    SmallSums s (fun p => c - x p) J B := by
  intro k hk hkJ
  simp_rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul,
    ← Circle.star_addChar, ← mul_sum, ← star_sum]
  rw [norm_mul, Circle.norm_coe, norm_star, one_mul]
  exact hx k hk hkJ


private lemma diff_sum (hx : SmallSums s x J B) {v w : ℕ} (hw : w < v) (hv : v < J) :
    ‖∑ p ∈ s, (𝐞 (v * x p) : ℂ) * star (𝐞 (w * x p) : ℂ)‖ ≤ B := by
  refine le_trans (le_of_eq (congrArg norm ?_)) (hx (v - w) (by omega) (by omega))
  refine sum_congr rfl fun p _ => ?_
  rw [Circle.star_addChar, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, Nat.cast_sub hw.le,
    sub_mul, sub_eq_add_neg]

/-- The sum of squared moduli of the character sums differs from `J` times the sample
size by at most `J² B` when all positive Fourier sums below `J` have
norm bounded by `B ≥ 0`. -/
theorem SmallSums.energy_sum (hx : SmallSums s x J B) (hb : 0 ≤ B) :
    |∑ p ∈ s, energy J (x p) - (J : ℝ) * s.card| ≤ (J : ℝ) ^ 2 * B := by
  let F (v w p : ℕ) := (𝐞 (v * x p) : ℂ) * star (𝐞 (w * x p) : ℂ)
  have he (p : ℕ) : (energy J (x p) : ℂ) =
      ∑ v ∈ range J, ∑ w ∈ range J, F v w p := by
    unfold energy
    rw [Complex.sq_norm, ← Complex.mul_conj, ← Complex.star_def, star_sum, sum_mul]
    simp only [mul_sum, F]
  have hdiag (v : ℕ) (p : ℕ) : F v v p = 1 := by
    unfold F
    rw [Circle.star_addChar, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one, Circle.coe_one]
  have hc (v : ℕ) (hv : v ∈ range J) (w : ℕ) (hw : w ∈ range J) :
      ‖(∑ p ∈ s, F v w p) - (if v = w then (s.card : ℂ) else 0)‖ ≤ B := by
    rcases lt_trichotomy w v with h | rfl | h
    · rw [ite_eq_right h.ne', sub_zero]
      exact diff_sum hx h (mem_range.mp hv)
    · simpa [hdiag] using hb
    rw [ite_eq_right h.ne, sub_zero, ← norm_star, star_sum]
    simp only [F, star_mul, star_star]
    exact diff_sum hx h (mem_range.mp hw)
  have hy : ((∑ p ∈ s, energy J (x p) - (J : ℝ) * s.card : ℝ) : ℂ) =
      ∑ v ∈ range J, ∑ w ∈ range J,
        ((∑ p ∈ s, F v w p) - (if v = w then (s.card : ℂ) else 0)) := by
    rw [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_natCast]
    simp_rw [he, sum_sub_distrib]
    rw [sum_comm (s := s)]
    congr 1
    · exact sum_congr rfl fun _ _ => sum_comm
    · simp only [sum_ite_eq]
      rw [sum_congr (s₂ := range J) (g := fun _ => (s.card : ℂ)) rfl
        (fun v hv => ite_eq_left hv)]
      simp
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hy]
  calc
    _ ≤ ∑ _v ∈ range J, ∑ _w ∈ range J, B :=
      (norm_sum_le _ _).trans (sum_le_sum fun v hv =>
        (norm_sum_le _ _).trans (sum_le_sum (hc v hv)))
    _ = _ := by simp [sq, mul_assoc]

/-- The exact mass over the `J` equally spaced nodes is `J²`,
for every real translate and also for the empty grid. -/
theorem grid_mass (J : ℕ) (x : ℝ) :
    ∑ j ∈ range J, energy J (x - j / (J : ℝ)) = (J : ℝ) ^ 2 := by
  have h := ((grid_sums J).reflect x).energy_sum le_rfl
  rw [mul_zero, abs_nonpos_iff, sub_eq_zero, card_range, ← sq] at h
  exact h

end MathlibExt.NumberTheory.QuotientPrimeStrip
