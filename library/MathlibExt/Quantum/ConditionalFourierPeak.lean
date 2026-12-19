/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Trigonometric

/-! # Conditional Fourier peaks of a truncated arithmetic progression -/

@[expose] public section

namespace PeriodicFourierPeak

open Finset

/-- **Length of a truncated residue class.**
In a Fourier register of length $M$, the positions $a,a+r,a+2r,\ldots$ strictly below $M$ have
this count when $0\le a<r\le M$. The natural difference $M-1-a$ is truncated at zero and the
division by $r$ is floor division. The count can depend on the offset if $r$ does not divide $M$.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, §20.7.2, pp. 426–427, register table and Lemma 20.22, equation (7).
The draft uses a ceiling independent of the offset; this definition counts the actual fiber. -/
def fiberSize (M r a : ℕ) : ℕ := (M - 1 - a) / r + 1

private noncomputable abbrev phase (M t : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * (t : ℝ) / M : ℝ) : ℂ) * Complex.I)

private theorem phase_add (M u v : ℕ) : phase M (u + v) = phase M u * phase M v := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_period {M : ℕ} (hM : 0 < M) (k : ℕ) : phase M (k*M) = 1 := by
  unfold phase
  have h : 2 * Real.pi * ((k*M : ℕ) : ℝ) / M = k * (2*Real.pi) := by
    push_cast
    field_simp
  rw [h]
  push_cast
  rw [mul_assoc, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

private theorem norm_phase (M t : ℕ) : ‖phase M t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- **Normalized Fourier coefficient conditional on an observed residue class.**
Take the uniform unit vector on the positions $a+jr<M$ for $0\le a<r\le M$ and apply the
positive-sign discrete Fourier transform. Its coefficient at frequency $x$ is the sum of
$\exp(2\pi i(a+jr)x/M)$ over the fiber, divided by $\sqrt{ML}$, where $L$ is the fiber size.
This is an amplitude after conditioning, not a joint measurement probability.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, §20.7.2, register table on p. 426 and equation (7) on p. 427.
Here the offset phase is retained and the normalization uses the actual class size. -/
noncomputable def coefficient (M r a x : ℕ) : ℂ :=
  (∑ j ∈ range (fiberSize M r a),
    Complex.exp (((2 * Real.pi * (((a+j*r)*x : ℕ) : ℝ) / M : ℝ) : ℂ) * Complex.I)) /
    (Real.sqrt ((M : ℝ) * fiberSize M r a) : ℂ)

private theorem indices {M r a : ℕ} (ha : a < r) (hr : r ≤ M) (j : ℕ) :
    j < fiberSize M r a ↔ a+j*r < M := by
  have hr0 : 0 < r := by omega
  unfold fiberSize
  rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hr0]
  omega

private theorem reduced {M r a x : ℕ} (hM : 0 < M) :
    ‖coefficient M r a x‖ =
      ‖∑ j ∈ range (fiberSize M r a), phase M (j*((r*x)%M))‖ /
        Real.sqrt ((M : ℝ) * fiberSize M r a) := by
  have term (j : ℕ) : phase M ((a+j*r)*x) = phase M (a*x) * phase M (j*((r*x)%M)) := by
    have eq : (a+j*r)*x = a*x+j*((r*x)%M)+(j*((r*x)/M))*M := by
      have := congrArg (j * ·) (Nat.mod_add_div (r*x) M)
      simp only [Nat.mul_add] at this
      nlinarith only [this]
    rw [eq, phase_add, phase_period hM, mul_one, phase_add]
  change ‖(∑ j ∈ range (fiberSize M r a), phase M ((a+j*r)*x)) / _‖ = _
  simp only [term, ← mul_sum, norm_div, norm_mul, norm_phase, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- **Conditional Fourier amplitude near a period peak.**
Let $0\le a<r\le M$ and $x<M$ be natural numbers. If the least nonnegative residue of $rx$
modulo $M$ is strictly smaller than $r/10$ (ordinary real division), the magnitude of the
normalized Fourier coefficient of the uniform fiber at $a$ is at least $1/(4\sqrt r)$. The
bound includes zero residue, either possible fiber length, and registers not divisible by $r$.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, §20.7.2, Lemma 20.22 and equations (7)–(8), pp. 427–428. The
source gives an order-of-magnitude conditional amplitude for this one-sided residue test in a
power-of-two register at least $N^3$. Here $M\ge r$ suffices, with an explicit constant and an
offset-dependent normalization; no claim counts how many frequencies pass the test. -/
theorem conditional_peak {M r a : ℕ} (ha : a < r) (hr : r ≤ M) (x : Fin M)
    (hgood : 10 * ((r * x.val) % M) < r) : 1 / (4 * Real.sqrt r) ≤ ‖coefficient M r a x.val‖ := by
  let L := fiberSize M r a
  let t := (r*x.val)%M
  have hr0 : 0 < r := by omega
  have hM : 0 < M := by omega
  have hl : 0 < L := Nat.zero_lt_succ _
  have hsize : M ≤ 2 * (L*r) := by
    have hlast : ¬ a + L*r < M := fun h => (Nat.lt_irrefl L) ((indices ha hr L).mpr h)
    have := Nat.mul_le_mul_right r hl
    omega
  have hlower (j : ℕ) (hj : j ∈ range L) : (1/2 : ℝ) ≤ (phase M (j*t)).re := by
    have hpos := (indices ha hr j).mp (mem_range.mp hj)
    have hsmall : 10*(j*t) ≤ M := by
      calc 10*(j*t) = j*(10*t) := by ring
           _ ≤ j*r := Nat.mul_le_mul_left _ hgood.le
           _ ≤ M := by omega
    have hangle : 2 * Real.pi * ((j*t : ℕ) : ℝ) / M ≤ Real.pi / 3 := by
      have hc : 10 * ((j*t : ℕ) : ℝ) ≤ M := by exact_mod_cast hsmall
      apply (div_le_iff₀ (by exact_mod_cast hM : (0 : ℝ) < M)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hc Real.pi_pos.le,
        mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (j*t) : (0:ℝ) ≤ _)]
    rw [phase, Complex.exp_ofReal_mul_I_re, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hangle
  have hsum : (L : ℝ)/2 ≤ ‖∑ j ∈ range L, phase M (j*t)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.re_sum]
    simpa [div_eq_mul_inv] using Finset.sum_le_sum hlower
  have hMr : (M : ℝ) ≤ 2*((L : ℝ)*r) := by exact_mod_cast hsize
  have hroot : Real.sqrt ((M : ℝ)*L) ≤ 2 * (L : ℝ) * Real.sqrt r := by
    have hm := mul_le_mul_of_nonneg_right hMr (Nat.cast_nonneg L : (0 : ℝ) ≤ _)
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (L : ℝ)) (Nat.cast_nonneg r : (0 : ℝ) ≤ _)]
  rw [reduced hM]
  change _ ≤ _ / Real.sqrt ((M : ℝ)*L)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := mul_le_mul_of_nonneg_right hsum (show 0 ≤ 4 * Real.sqrt r by positivity)
  nlinarith

end PeriodicFourierPeak
