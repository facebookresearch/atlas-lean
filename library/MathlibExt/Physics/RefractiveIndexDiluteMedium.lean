/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Asymptotics

/-!
# Refractive index of a dilute medium of bound charges

For a finite family of species of bound charges, each a damped oscillator, the dilute-medium index
is `n ω = 1 + ∑ j, A j / (ω₀ j ^ 2 - ω ^ 2 + i γ j ω)` with `A j = N j q j ^ 2 / (2 ε₀ m j)`.

## Main results

* `MathlibExt.Physics.refractive_index_dilute_medium_of_real_resonances`: the properties of this
  index, for real resonances of either sign.
* `WantedExt.Physics.refractive_index_dilute_medium`: the same for nonnegative resonances.
-/

open Asymptotics Filter Topology
open scoped BigOperators

namespace MathlibExt.Physics

/-- **Properties of the dilute-medium index.** Take a finite family of species `j` with
densities `N j ≥ 0`, charges `q j`, masses `m j > 0`, real resonances `ω₀ j` and damping rates
`γ j ≥ 0`, a permittivity `ε₀ > 0` and a frequency `ω > 0`. Let `A j = N j q j ^ 2 / (2 ε₀ m j)`,
`n ν = 1 + ∑ j, A j / (ω₀ j ^ 2 - ν ^ 2 + i γ j ν)`, `n' = re (n ω)` and `n'' = -im (n ω)`. Then
`n ω = n' - i n''` and `n'' = ∑ j, A j γ j ω / ((ω₀ j ^ 2 - ω ^ 2) ^ 2 + γ j ^ 2 ω ^ 2) ≥ 0`. For
`c > 0` the plane wave `exp (i ω (t - n ω z / c))` equals `exp (-ω n'' z / c) exp (i φ)` with the
phase `φ = ω (t - n' z / c)`, its squared modulus is `exp (-2 ω n'' z / c)`, at most `1` for
`z ≥ 0`, and if `n' ≠ 0` then `c / n'` is the only velocity of constant phase. Without damping,
below every resonance and with some `N j q j ≠ 0`, `n' > 1` and `ν ↦ re (n ν)` has a positive
derivative at `ω`. For free charges, `ω₀ j = γ j = 0`, with `ωpSq = ∑ j, N j q j ^ 2 / (ε₀ m j)`,
`n ω = 1 - ωpSq / (2 ω ^ 2)`, its square is `1 - ωpSq / ω ^ 2 + (ωpSq / (2 ω ^ 2)) ^ 2`, and after
scaling every density by `δ` the squared index differs from `1 - δ ωpSq / ω ^ 2` by `O(δ ^ 2)` as
`δ → 0`.

The hypothesis `_hAway` keeps `ω` off `±ω₀ j` for every undamped species `j`, where its summand
divides by zero. Since `x / 0 = 0` in Lean, every conclusion holds there as well, and the proof
does not use it. -/
public theorem refractive_index_dilute_medium_of_real_resonances {ι : Type*} [Fintype ι]
    (N q m ω₀ γ : ι → ℝ) (ε₀ ω : ℝ)
    (hN : ∀ j, 0 ≤ N j) (hm : ∀ j, 0 < m j) (hγ : ∀ j, 0 ≤ γ j)
    (hε₀ : 0 < ε₀) (hω : 0 < ω)
    (_hAway : ∀ j, γ j = 0 → ω ^ 2 ≠ ω₀ j ^ 2) :
    let A : ι → ℝ := fun j => N j * q j ^ 2 / (2 * ε₀ * m j)
    let n : ℝ → ℂ := fun ν => 1 + ∑ j,
      (A j : ℂ) / (((ω₀ j ^ 2 - ν ^ 2 : ℝ) : ℂ) + Complex.I * (γ j * ν : ℝ))
    let nReal : ℝ := (n ω).re
    let nAbs : ℝ := -(n ω).im
    let wave : ℝ → ℝ → ℝ → ℂ := fun c t z =>
      Complex.exp (Complex.I * (ω : ℂ) * ((t : ℂ) - n ω * (z : ℂ) / (c : ℂ)))
    let phase : ℝ → ℝ → ℝ → ℝ := fun c t z => ω * (t - nReal * z / c)
    let ωpSq : ℝ := ∑ j, N j * q j ^ 2 / (ε₀ * m j)
    n ω = (nReal : ℂ) - Complex.I * (nAbs : ℂ) ∧
    nAbs = ∑ j, A j * (γ j * ω) /
      ((ω₀ j ^ 2 - ω ^ 2) ^ 2 + γ j ^ 2 * ω ^ 2) ∧
    0 ≤ nAbs ∧
    (∀ c : ℝ, 0 < c →
      (∀ t z : ℝ,
        wave c t z = (Real.exp (-ω * nAbs * z / c) : ℂ) *
          Complex.exp (Complex.I * (phase c t z : ℂ)) ∧
        Complex.normSq (wave c t z) = Real.exp (-2 * ω * nAbs * z / c)) ∧
      (∀ t z : ℝ, 0 ≤ z → Complex.normSq (wave c t z) ≤ 1) ∧
      (nReal ≠ 0 → ∀ v : ℝ,
        (∀ t z s : ℝ, phase c (t + s) (z + v * s) = phase c t z) ↔ v = c / nReal)) ∧
    ((∀ j, γ j = 0) → (∀ j, ω < ω₀ j) → (∃ j, N j * q j ≠ 0) →
      1 < nReal ∧ 0 < deriv (fun ν : ℝ => (n ν).re) ω) ∧
    ((∀ j, ω₀ j = 0 ∧ γ j = 0) →
      n ω = ((1 - ωpSq / (2 * ω ^ 2) : ℝ) : ℂ) ∧
      (n ω) ^ 2 = ((1 - ωpSq / ω ^ 2 + (ωpSq / (2 * ω ^ 2)) ^ 2 : ℝ) : ℂ) ∧
      (fun δ : ℝ => (1 + (δ : ℂ) * (n ω - 1)) ^ 2 -
        ((1 - δ * ωpSq / ω ^ 2 : ℝ) : ℂ)) =O[𝓝 0] fun δ : ℝ => δ ^ 2) := by
  intro A n nReal nAbs wave phase ωpSq
  have hA : ∀ j, 0 ≤ A j := fun j =>
    div_nonneg (mul_nonneg (hN j) (sq_nonneg _)) (mul_pos (mul_pos two_pos hε₀) (hm j)).le
  -- The real and imaginary parts of the index, summand by summand (`Complex.div_im`).
  have him : (n ω).im =
      -∑ j, A j * (γ j * ω) / ((ω₀ j ^ 2 - ω ^ 2) ^ 2 + (γ j * ω) ^ 2) := by
    simp only [n, Complex.add_im, Complex.one_im, Complex.im_sum, zero_add,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.div_im]
    simp only [Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have h1 : n ω = (nReal : ℂ) - Complex.I * (nAbs : ℂ) := by
    apply Complex.ext <;> simp [nReal, nAbs]
  have hnAbs : nAbs = ∑ j, A j * (γ j * ω) / ((ω₀ j ^ 2 - ω ^ 2) ^ 2 + γ j ^ 2 * ω ^ 2) := by
    simp only [nAbs, him, neg_neg]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h3 : 0 ≤ nAbs := by
    rw [hnAbs]
    exact Finset.sum_nonneg fun j _ =>
      div_nonneg (mul_nonneg (hA j) (mul_nonneg (hγ j) hω.le)) (by positivity)
  -- The plane wave.
  have hwave : ∀ c t z : ℝ, wave c t z = (Real.exp (-ω * nAbs * z / c) : ℂ) *
      Complex.exp (Complex.I * (phase c t z : ℂ)) := by
    intro c t z
    simp only [wave, phase]
    rw [h1, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination ((ω : ℂ) * (nAbs : ℂ) * (z : ℂ) / (c : ℂ)) * Complex.I_sq
  have hnorm : ∀ c t z : ℝ, Complex.normSq (wave c t z) = Real.exp (-2 * ω * nAbs * z / c) := by
    intro c t z
    rw [hwave, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq
      (Complex.exp _), Complex.norm_exp_I_mul_ofReal, one_pow, mul_one, ← Real.exp_add]
    congr 1
    ring
  have hphase : ∀ c : ℝ, 0 < c → nReal ≠ 0 → ∀ v : ℝ,
      (∀ t z s : ℝ, phase c (t + s) (z + v * s) = phase c t z) ↔ v = c / nReal := by
    intro c hc hn v
    constructor
    · intro h
      have h0 := h 0 0 1
      simp only [phase] at h0
      have key : ω * (c - nReal * v) / c = 0 := by
        have e : ω * (0 + 1 - nReal * (0 + v * 1) / c) - ω * (0 - nReal * 0 / c) =
            ω * (c - nReal * v) / c := by
          field_simp
          ring
        rw [← e, h0, sub_self]
      rcases div_eq_zero_iff.mp key with key | key
      · rcases mul_eq_zero.mp key with key | key
        · exact absurd key hω.ne'
        · rw [eq_div_iff hn]
          linarith
      · exact absurd key hc.ne'
    · intro hv t z s
      subst hv
      simp only [phase]
      field_simp
      ring
  -- Without damping the index is real.
  have hnreal : (∀ j, γ j = 0) → ∀ ν, n ν = ((1 + ∑ j, A j / (ω₀ j ^ 2 - ν ^ 2) : ℝ) : ℂ) := by
    intro h0 ν
    simp only [n, h0, zero_mul, Complex.ofReal_zero, mul_zero, add_zero]
    push_cast
    rfl
  have hnormal : (∀ j, γ j = 0) → (∀ j, ω < ω₀ j) → (∃ j, N j * q j ≠ 0) →
      1 < nReal ∧ 0 < deriv (fun ν : ℝ => (n ν).re) ω := by
    intro h0 hlt hex
    have hre : (fun ν : ℝ => (n ν).re) = fun ν => 1 + ∑ j, A j / (ω₀ j ^ 2 - ν ^ 2) := by
      funext ν
      rw [hnreal h0 ν, Complex.ofReal_re]
    have hden : ∀ j, 0 < ω₀ j ^ 2 - ω ^ 2 := fun j => by nlinarith [hlt j]
    obtain ⟨j₀, hj₀⟩ := hex
    have hA₀ : 0 < A j₀ := by
      have hN0 : 0 < N j₀ := lt_of_le_of_ne (hN j₀) (Ne.symm (left_ne_zero_of_mul hj₀))
      have hq0 : 0 < q j₀ ^ 2 := by
        have := right_ne_zero_of_mul hj₀
        positivity
      exact div_pos (mul_pos hN0 hq0) (mul_pos (mul_pos two_pos hε₀) (hm j₀))
    constructor
    · have e : nReal = 1 + ∑ j, A j / (ω₀ j ^ 2 - ω ^ 2) := congrFun hre ω
      have hpos : 0 < ∑ j, A j / (ω₀ j ^ 2 - ω ^ 2) :=
        Finset.sum_pos' (fun j _ => div_nonneg (hA j) (hden j).le)
          ⟨j₀, Finset.mem_univ _, div_pos hA₀ (hden j₀)⟩
      linarith
    · rw [hre]
      -- the derivative of the real index, term by term (`HasDerivAt.fun_sum`)
      have hd : HasDerivAt (fun ν => 1 + ∑ j, A j / (ω₀ j ^ 2 - ν ^ 2))
          (∑ j, A j * (2 * ω) / (ω₀ j ^ 2 - ω ^ 2) ^ 2) ω := by
        apply HasDerivAt.const_add
        apply HasDerivAt.fun_sum
        intro j _
        have hg : HasDerivAt (fun ν => ω₀ j ^ 2 - ν ^ 2) (-(2 * ω)) ω := by
          simpa using (hasDerivAt_pow 2 ω).const_sub (ω₀ j ^ 2)
        have := (hasDerivAt_const ω (A j)).div hg (hden j).ne'
        convert this using 1
        ring
      rw [hd.deriv]
      exact Finset.sum_pos'
        (fun j _ => div_nonneg (mul_nonneg (hA j) (by linarith)) (sq_nonneg _))
        ⟨j₀, Finset.mem_univ _, div_pos (mul_pos hA₀ (by linarith)) (pow_pos (hden j₀) 2)⟩
  have hfree : (∀ j, ω₀ j = 0 ∧ γ j = 0) →
      n ω = ((1 - ωpSq / (2 * ω ^ 2) : ℝ) : ℂ) ∧
      (n ω) ^ 2 = ((1 - ωpSq / ω ^ 2 + (ωpSq / (2 * ω ^ 2)) ^ 2 : ℝ) : ℂ) ∧
      (fun δ : ℝ => (1 + (δ : ℂ) * (n ω - 1)) ^ 2 -
        ((1 - δ * ωpSq / ω ^ 2 : ℝ) : ℂ)) =O[𝓝 0] fun δ : ℝ => δ ^ 2 := by
    intro h0
    have hsum : ∑ j, A j / (ω₀ j ^ 2 - ω ^ 2) = -(ωpSq / (2 * ω ^ 2)) := by
      simp only [A, ωpSq, fun j => (h0 j).1, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := hm j
      have := hε₀.ne'
      have := hω.ne'
      field_simp
      ring
    have hn : n ω = ((1 - ωpSq / (2 * ω ^ 2) : ℝ) : ℂ) := by
      rw [hnreal (fun j => (h0 j).2) ω, hsum]
      ring_nf
    refine ⟨hn, ?_, ?_⟩
    · rw [hn]
      push_cast
      field_simp
      ring
    · have hfun : (fun δ : ℝ => (1 + (δ : ℂ) * (n ω - 1)) ^ 2 -
          ((1 - δ * ωpSq / ω ^ 2 : ℝ) : ℂ)) =
          fun δ : ℝ => (((ωpSq / (2 * ω ^ 2)) ^ 2 * δ ^ 2 : ℝ) : ℂ) := by
        funext δ
        rw [hn]
        push_cast
        field_simp
        ring
      rw [hfun]
      exact Complex.isBigO_ofReal_left.mpr (isBigO_const_mul_self _ _ _)
  exact ⟨h1, hnAbs, h3, fun c hc => ⟨fun t z => ⟨hwave c t z, hnorm c t z⟩,
    fun t z hz => by
      rw [hnorm]
      apply Real.exp_le_one_iff.mpr
      have : 0 ≤ ω * nAbs * z := mul_nonneg (mul_nonneg hω.le h3) hz
      have : -2 * ω * nAbs * z / c = -(2 * (ω * nAbs * z) / c) := by ring
      rw [this, neg_nonpos]
      positivity,
    hphase c hc⟩, hnormal, hfree⟩

end MathlibExt.Physics

namespace WantedExt.Physics

open MathlibExt.Physics

-- `MathlibExt.Physics.refractive_index_dilute_medium_of_real_resonances`, whose pole guard
-- follows from `hAway`, `hω₀` and `hω`.
/-- The dilute-medium index for fields proportional to `exp (i ω t)`, with signed charges `q`,
nonnegative densities `N`, positive masses `m`, nonnegative resonances `ω₀` and damping rates `γ`,
and positive vacuum permittivity `ε₀`. Frequencies are positive and avoid undamped resonances.
This statement uses a finite family of species; no convergence claim for an infinite mixture
is made. The formula defines the first-order model, whose physical use requires `|n - 1| ≪ 1`;
this qualitative validity condition is not replaced by a numerical cutoff.

Writing `n = n' - i n''`, absorption is `n'' = -im n ≥ 0`. The plane wave
`exp (i ω (t - n z / c))` has the stated real phase and relative intensity attenuation factor
`exp (-2 ω n'' z / c)`. For `c > 0` and `n' ≠ 0`, its unique constant-phase velocity is `c / n'`.
Relative intensity means squared complex amplitude, normalized to the unit incident wave.
Undamped active species below every resonance give `n' > 1` and a positive frequency derivative.

For free charges, `ωpSq` is the squared plasma frequency and `n = 1 - ωpSq / (2 ω²)`.
Squaring this formula retains a quadratic correction. Scaling every density by a real parameter
`δ` gives squared-index error `O(δ²)` as `δ → 0`, expressing the first-order approximation.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume I,
New Millennium Edition, Basic Books, 2010, Section 30-7 and Sections 31-1 to 31-5;
California Institute of Technology online edition:
https://www.feynmanlectures.caltech.edu/I_30.html and
https://www.feynmanlectures.caltech.edu/I_31.html. -/
public theorem refractive_index_dilute_medium {ι : Type*} [Fintype ι]
    (N q m ω₀ γ : ι → ℝ) (ε₀ ω : ℝ)
    (hN : ∀ j, 0 ≤ N j) (hm : ∀ j, 0 < m j)
    (hω₀ : ∀ j, 0 ≤ ω₀ j) (hγ : ∀ j, 0 ≤ γ j)
    (hε₀ : 0 < ε₀) (hω : 0 < ω)
    (hAway : ∀ j, γ j = 0 → ω ≠ ω₀ j) :
    let A : ι → ℝ := fun j => N j * q j ^ 2 / (2 * ε₀ * m j)
    let n : ℝ → ℂ := fun ν => 1 + ∑ j,
      (A j : ℂ) / (((ω₀ j ^ 2 - ν ^ 2 : ℝ) : ℂ) + Complex.I * (γ j * ν : ℝ))
    let nReal : ℝ := (n ω).re
    let nAbs : ℝ := -(n ω).im
    let wave : ℝ → ℝ → ℝ → ℂ := fun c t z =>
      Complex.exp (Complex.I * (ω : ℂ) * ((t : ℂ) - n ω * (z : ℂ) / (c : ℂ)))
    let phase : ℝ → ℝ → ℝ → ℝ := fun c t z => ω * (t - nReal * z / c)
    let ωpSq : ℝ := ∑ j, N j * q j ^ 2 / (ε₀ * m j)
    n ω = (nReal : ℂ) - Complex.I * (nAbs : ℂ) ∧
    nAbs = ∑ j, A j * (γ j * ω) /
      ((ω₀ j ^ 2 - ω ^ 2) ^ 2 + γ j ^ 2 * ω ^ 2) ∧
    0 ≤ nAbs ∧
    (∀ c : ℝ, 0 < c →
      (∀ t z : ℝ,
        wave c t z = (Real.exp (-ω * nAbs * z / c) : ℂ) *
          Complex.exp (Complex.I * (phase c t z : ℂ)) ∧
        Complex.normSq (wave c t z) = Real.exp (-2 * ω * nAbs * z / c)) ∧
      (∀ t z : ℝ, 0 ≤ z → Complex.normSq (wave c t z) ≤ 1) ∧
      (nReal ≠ 0 → ∀ v : ℝ,
        (∀ t z s : ℝ, phase c (t + s) (z + v * s) = phase c t z) ↔ v = c / nReal)) ∧
    ((∀ j, γ j = 0) → (∀ j, ω < ω₀ j) → (∃ j, N j * q j ≠ 0) →
      1 < nReal ∧ 0 < deriv (fun ν : ℝ => (n ν).re) ω) ∧
    ((∀ j, ω₀ j = 0 ∧ γ j = 0) →
      n ω = ((1 - ωpSq / (2 * ω ^ 2) : ℝ) : ℂ) ∧
      (n ω) ^ 2 = ((1 - ωpSq / ω ^ 2 + (ωpSq / (2 * ω ^ 2)) ^ 2 : ℝ) : ℂ) ∧
      (fun δ : ℝ => (1 + (δ : ℂ) * (n ω - 1)) ^ 2 -
        ((1 - δ * ωpSq / ω ^ 2 : ℝ) : ℂ)) =O[𝓝 0] fun δ : ℝ => δ ^ 2) :=
  refractive_index_dilute_medium_of_real_resonances N q m ω₀ γ ε₀ ω hN hm hγ hε₀ hω
    fun j hj h => hAway j hj ((pow_left_inj₀ hω.le (hω₀ j) two_ne_zero).mp h)

end WantedExt.Physics
