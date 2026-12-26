/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Analytic.Uniqueness

/-! # Lerch's formulas for the Hurwitz zeta function

This file proves `MetaMathlibExt.hurwitzZeta_zero_and_deriv`: for real `a > 0`, the Hurwitz zeta
function `ζ(s, a)` (built from Mathlib's `HurwitzZeta.hurwitzZeta` at `b = a - k`,
`k = ⌈a⌉₊ - 1`, minus the first `k` terms of the series) has value `1/2 - a` and complex
derivative `log Γ(a) - log(2π)/2` at `s = 0`.

The proof uses three facts about `ζ(s, a)`: it is the Dirichlet series `∑ (n + a)^{-s}` for
`1 < re s`, it satisfies `ζ(s, a + 1) = ζ(s, a) - a^{-s}`, and `ζ(s, 1)` is the Riemann zeta
function. For `1 ≤ x, y` and weights `θ₁, θ₂ ≥ 0` with `θ₁ + θ₂ = 1`, the combination
`θ₁ ζ(s, x) + θ₂ ζ(s, y) - ζ(s, θ₁ x + θ₂ y)` equals the series of the terms
`θ₁ (n + x)^{-s} + θ₂ (n + y)^{-s} - (n + θ₁ x + θ₂ y)^{-s}`. These terms are `O(n^{-3/2})`
uniformly on a bounded convex region of `re s > -1/2` that contains `0`, avoids `s = 1` and meets
`re s > 1`, so by the identity theorem both sides agree on that region. At `s = 0` this shows that
`a ↦ ζ(0, a)` is affine on `[1, ∞)`. Differentiating the series termwise at `s = 0` shows that
`a ↦ ∂ζ/∂s(0, a)` has real part convex on `[1, ∞)` (by concavity of `log`) and imaginary part affine
there. The shift relations `ζ(0, a + 1) = ζ(0, a) - 1` and
`∂ζ/∂s(0, a + 1) = ∂ζ/∂s(0, a) + log a` then extend these facts to `(0, ∞)`: with `ζ(0) = -1/2`
they give `ζ(0, a) = 1/2 - a`; the imaginary part of `∂ζ/∂s(0, a)` is constant, hence equal to
that of `ζ'(0) = -log(2π)/2`, which is `0`; and the real part is convex on `(0, ∞)`, so the
Bohr–Mollerup theorem (`Real.eq_Gamma_of_log_convex`) gives `∂ζ/∂s(0, a) = log Γ(a) - log(2π)/2`.

## Main results

* `MetaMathlibExt.hurwitzZeta_zero_and_deriv`: Lerch's formula for `ζ(s, a)` at `s = 0`.

## References

* *NIST Digital Library of Mathematical Functions*, Chapter 25, equations 25.11.4, 25.11.13 and
  25.11.18, <https://dlmf.nist.gov/25.11>.
-/

namespace MetaMathlibExt

open scoped BigOperators

/-- The real derivative of `u ↦ (n + u)^c` for `0 < n + u`. -/
private lemma hasDerivAt_ofReal_add_cpow (n : ℕ) (c : ℂ) {u : ℝ} (hu : 0 < (n : ℝ) + u) :
    HasDerivAt (fun u : ℝ ↦ (((n : ℝ) + u : ℝ) : ℂ) ^ c)
      (c * (((n : ℝ) + u : ℝ) : ℂ) ^ (c - 1)) u := by
  have h : HasDerivAt (fun w : ℂ ↦ ((n : ℂ) + w) ^ c) (c * ((n : ℂ) + u) ^ (c - 1) * 1) (u : ℂ) :=
    ((hasDerivAt_id _).const_add _).cpow_const (by
      convert Complex.ofReal_mem_slitPlane.2 hu using 1
      push_cast; rfl)
  simpa using h.comp_ofReal

/-- For `1 ≤ u` and `re c ≤ -3/2`, `‖(n + u)^c‖ ≤ (n + 1)^{-3/2}`. -/
private lemma norm_ofReal_add_cpow_le (n : ℕ) {u : ℝ} (hu : 1 ≤ u) {c : ℂ} (hc : c.re ≤ -3 / 2) :
    ‖(((n : ℝ) + u : ℝ) : ℂ) ^ c‖ ≤ ((n : ℝ) + 1) ^ (-3 / 2 : ℝ) := by
  have h1 : (1 : ℝ) ≤ n + u := by have := n.cast_nonneg (α := ℝ); linarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  calc ((n : ℝ) + u) ^ c.re ≤ ((n : ℝ) + u) ^ (-3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 hc
    _ ≤ ((n : ℝ) + 1) ^ (-3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)

/-- The majorant `C (n + 1)^{-3/2}` is summable. -/
private lemma summable_bound (C : ℝ) :
    Summable (fun n : ℕ ↦ C * ((n : ℝ) + 1) ^ (-3 / 2 : ℝ)) := by
  refine Summable.mul_left C ?_
  have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num : (-3 / 2 : ℝ) < -1))
  simpa using this

/-- A second-order bound for a convex combination of `u ↦ (n + u)^{-s}` on `[1, ∞)`, obtained
from the mean value inequality applied twice. -/
private lemma norm_combo_le (n : ℕ) {x y θ₁ θ₂ : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h1 : 0 ≤ θ₁)
    (h2 : 0 ≤ θ₂) (h12 : θ₁ + θ₂ = 1) {s : ℂ} (hs : -1 / 2 ≤ s.re) :
    ‖(θ₁ : ℂ) * (((n : ℝ) + x : ℝ) : ℂ) ^ (-s) + θ₂ * (((n : ℝ) + y : ℝ) : ℂ) ^ (-s) -
        (((n : ℝ) + (θ₁ * x + θ₂ * y) : ℝ) : ℂ) ^ (-s)‖ ≤
      ‖s‖ * ‖s + 1‖ * (y - x) ^ 2 * ((n : ℝ) + 1) ^ (-3 / 2 : ℝ) := by
  set m := θ₁ * x + θ₂ * y with hm_def
  set B := ‖s‖ * ‖s + 1‖ * ((n : ℝ) + 1) ^ (-3 / 2 : ℝ) with hB
  set φ : ℝ → ℂ := fun u ↦ (((n : ℝ) + u : ℝ) : ℂ) ^ (-s) with hφ
  set φ1 : ℝ → ℂ := fun u ↦ -s * (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 1) with hφ1
  set φ2 : ℝ → ℂ := fun u ↦ -s * ((-s - 1) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 1 - 1)) with hφ2
  set S := Set.uIcc x y with hS_def
  have hS : Convex ℝ S := convex_uIcc x y
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hS1 : ∀ u ∈ S, 1 ≤ u := by
    intro u hu
    rcases Set.mem_uIcc.1 hu with h | h <;> linarith [h.1]
  have hpos : ∀ u ∈ S, 0 < (n : ℝ) + u := fun u hu ↦ by linarith [hS1 u hu]
  have hmS : m ∈ S := by
    rw [hS_def, Set.mem_uIcc]
    rcases le_total x y with h | h
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith
  have hdist : ∀ u ∈ S, ∀ v ∈ S, ‖u - v‖ ≤ |y - x| := by
    intro u hu v hv
    rw [Real.norm_eq_abs, abs_le]
    rcases Set.mem_uIcc.1 hu with h | h <;> rcases Set.mem_uIcc.1 hv with h' | h' <;>
      constructor <;> cases abs_cases (y - x) <;> linarith [h.1, h.2, h'.1, h'.2]
  have hd1 : ∀ u ∈ S, HasDerivAt φ (φ1 u) u := fun u hu ↦
    hasDerivAt_ofReal_add_cpow n (-s) (hpos u hu)
  have hd2 : ∀ u ∈ S, HasDerivAt φ1 (φ2 u) u := fun u hu ↦
    (hasDerivAt_ofReal_add_cpow n (-s - 1) (hpos u hu)).const_mul (-s)
  have hb2 : ∀ u ∈ S, ‖φ2 u‖ ≤ B := by
    intro u hu
    simp only [hφ2, hB, norm_mul, norm_neg]
    rw [show -s - 1 = -(s + 1) by ring, norm_neg, mul_assoc]
    gcongr
    exact norm_ofReal_add_cpow_le n (hS1 u hu) (by simp; linarith)
  have hstep1 : ∀ u ∈ S, ‖φ1 u - φ1 m‖ ≤ B * |y - x| := by
    intro u hu
    calc ‖φ1 u - φ1 m‖ ≤ B * ‖u - m‖ :=
          hS.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun v hv ↦ (hd2 v hv).hasDerivWithinAt) hb2 hmS hu
      _ ≤ B * |y - x| := by
          gcongr
          exact hdist u hu m hmS
  set ψ : ℝ → ℂ := fun u ↦ φ u - φ1 m * (u : ℂ) with hψ
  have hψd : ∀ u ∈ S, HasDerivWithinAt ψ (φ1 u - φ1 m) S u := by
    intro u hu
    have h3 : HasDerivAt (fun u : ℝ ↦ φ1 m * (u : ℂ)) (φ1 m) u := by
      simpa using (hasDerivAt_id u).ofReal_comp.const_mul (φ1 m)
    exact ((hd1 u hu).sub h3).hasDerivWithinAt
  have hψb : ∀ u ∈ S, ‖ψ u - ψ m‖ ≤ B * (y - x) ^ 2 := by
    intro u hu
    calc ‖ψ u - ψ m‖ ≤ (B * |y - x|) * ‖u - m‖ :=
          hS.norm_image_sub_le_of_norm_hasDerivWithin_le hψd hstep1 hmS hu
      _ ≤ (B * |y - x|) * |y - x| := by
          gcongr
          exact hdist u hu m hmS
      _ = B * (y - x) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  have hxS : x ∈ S := Set.left_mem_uIcc
  have hyS : y ∈ S := Set.right_mem_uIcc
  have hid : (θ₁ : ℂ) * (((n : ℝ) + x : ℝ) : ℂ) ^ (-s) + θ₂ * (((n : ℝ) + y : ℝ) : ℂ) ^ (-s) -
      (((n : ℝ) + m : ℝ) : ℂ) ^ (-s) = θ₁ * (ψ x - ψ m) + θ₂ * (ψ y - ψ m) := by
    have h12c : (θ₁ : ℂ) + θ₂ = 1 := by exact_mod_cast h12
    have hmc : ((m : ℝ) : ℂ) = θ₁ * x + θ₂ * y := by rw [hm_def]; push_cast; ring
    change θ₁ * φ x + θ₂ * φ y - φ m = θ₁ * (φ x - φ1 m * x - (φ m - φ1 m * m)) +
      θ₂ * (φ y - φ1 m * y - (φ m - φ1 m * m))
    linear_combination (φ m - φ1 m * m) * h12c - φ1 m * hmc
  rw [hid]
  calc ‖(θ₁ : ℂ) * (ψ x - ψ m) + θ₂ * (ψ y - ψ m)‖
      ≤ θ₁ * (B * (y - x) ^ 2) + θ₂ * (B * (y - x) ^ 2) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] <;> gcongr
        · exact abs_of_nonneg h1 |>.le
        · exact hψb x hxS
        · exact abs_of_nonneg h2 |>.le
        · exact hψb y hyS
    _ = ‖s‖ * ‖s + 1‖ * (y - x) ^ 2 * ((n : ℝ) + 1) ^ (-3 / 2 : ℝ) := by
        rw [← add_mul, h12, one_mul, hB]; ring

/-- The Hurwitz zeta function `ζ(s, a)` for real `a > 0`, as in the main theorem. -/
private noncomputable def hz (a : ℝ) : ℂ → ℂ := fun s ↦
  HurwitzZeta.hurwitzZeta ((a - ((Nat.ceil a - 1 : ℕ) : ℝ) : ℝ) : UnitAddCircle) s -
    ∑ j ∈ Finset.range (Nat.ceil a - 1), ((a - ((Nat.ceil a - 1 : ℕ) : ℝ) + (j : ℝ) : ℝ) : ℂ) ^ (-s)

/-- The parameter `b = a - (⌈a⌉₊ - 1)` lies in `(0, 1]`. -/
private lemma ceil_bounds {a : ℝ} (ha : 0 < a) :
    0 < a - ((Nat.ceil a - 1 : ℕ) : ℝ) ∧ a - ((Nat.ceil a - 1 : ℕ) : ℝ) ≤ 1 := by
  have h1 : 1 ≤ Nat.ceil a := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 ha).ne'
  rw [Nat.cast_sub h1, Nat.cast_one]
  have := Nat.ceil_lt_add_one ha.le
  have := Nat.le_ceil a
  constructor <;> linarith

/-- The shift relation `ζ(s, a + 1) = ζ(s, a) - a^{-s}`. -/
private lemma hz_add_one {a : ℝ} (ha : 0 < a) (s : ℂ) :
    hz (a + 1) s = hz a s - (a : ℂ) ^ (-s) := by
  have h1 : 1 ≤ Nat.ceil a := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 ha).ne'
  have hk : Nat.ceil (a + 1) - 1 = (Nat.ceil a - 1) + 1 := by
    rw [Nat.ceil_add_one ha.le]; lia
  have hb : a + 1 - ((Nat.ceil (a + 1) - 1 : ℕ) : ℝ) = a - ((Nat.ceil a - 1 : ℕ) : ℝ) := by
    rw [hk]; push_cast; ring
  have hlast : a - ((Nat.ceil a - 1 : ℕ) : ℝ) + ((Nat.ceil a - 1 : ℕ) : ℝ) = a := by ring
  simp only [hz]
  rw [hb, hk, Finset.sum_range_succ, hlast]
  ring

/-- The Dirichlet series of `ζ(s, a)` for `1 < re s`. -/
private lemma hasSum_hz {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ (((n : ℝ) + a : ℝ) : ℂ) ^ (-s)) (hz a s) := by
  set k := Nat.ceil a - 1
  set b := a - (k : ℝ) with hb
  obtain ⟨hb0, hb1⟩ := ceil_bounds ha
  have h := (hasSum_nat_add_iff' k).2
    (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨hb0.le, hb1⟩ hs)
  convert h using 1
  · ext n
    rw [Complex.cpow_neg, one_div]
    congr 2
    push_cast; ring
  · simp only [hz]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.cpow_neg, one_div]
    congr 2
    push_cast; ring

/-- `ζ(s, a)` is differentiable away from `s = 1`. -/
private lemma differentiableAt_hz {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (hz a) s := by
  obtain ⟨hb0, -⟩ := ceil_bounds ha
  refine (HurwitzZeta.differentiableAt_hurwitzZeta _ hs).sub ?_
  refine DifferentiableAt.fun_sum fun j _ ↦ ?_
  refine differentiableAt_id.neg.const_cpow (Or.inl ?_)
  exact_mod_cast (by positivity : (0 : ℝ) < a - ((Nat.ceil a - 1 : ℕ) : ℝ) + j).ne'

/-- `ζ(s, 1)` is the Riemann zeta function. -/
private lemma hz_one : hz 1 = riemannZeta := by
  ext s
  simp only [hz, Nat.ceil_one, Nat.sub_self, Nat.cast_zero, sub_zero, Finset.range_zero,
    Finset.sum_empty]
  rw [AddCircle.coe_period, HurwitzZeta.hurwitzZeta_zero]

/-- The derivative of `s ↦ c^{-s}` at `s = 0` is `-log c`. -/
private lemma hasDerivAt_cpow_neg {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun s : ℂ ↦ (c : ℂ) ^ (-s)) (-(Real.log c : ℂ)) 0 := by
  have := (hasDerivAt_id (0 : ℂ)).neg.const_cpow (c := (c : ℂ)) (Or.inl (by exact_mod_cast hc.ne'))
  simpa [Complex.ofReal_log hc.le] using this

/-- The region used for the identity theorem. -/
private def region : Set ℂ :=
  {s | -1 / 2 < s.re ∧ s.re < 3 ∧ s.im < 3 ∧ s.re - s.im < 1 / 2}

/-- The region is open. -/
private lemma isOpen_region : IsOpen region := by
  refine (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
    ((isOpen_lt Complex.continuous_im continuous_const).inter
    (isOpen_lt (Complex.continuous_re.sub Complex.continuous_im) continuous_const)))

/-- The region is convex. -/
private lemma convex_region : Convex ℝ region := by
  have hl : IsLinearMap ℝ fun s : ℂ ↦ s.re - s.im :=
    ⟨fun u v ↦ by simp only [Complex.add_re, Complex.add_im]; ring,
      fun c u ↦ by simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        smul_eq_mul]; ring⟩
  exact (convex_halfSpace_gt Complex.reLm.isLinear _).inter
    ((convex_halfSpace_lt Complex.reLm.isLinear _).inter
    ((convex_halfSpace_lt Complex.imLm.isLinear _).inter (convex_halfSpace_lt hl _)))

/-- On the region, `‖s‖ ‖s + 1‖ ≤ 42`. -/
private lemma norm_le_of_mem_region {s : ℂ} (hs : s ∈ region) : ‖s‖ * ‖s + 1‖ ≤ 42 := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hn : ‖s‖ ≤ 6 := by
    refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
    have : |s.re| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
    have : |s.im| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hn1 : ‖s + 1‖ ≤ 7 := (norm_add_le _ _).trans (by simp; linarith)
  calc ‖s‖ * ‖s + 1‖ ≤ 6 * 7 := by gcongr
    _ = 42 := by norm_num

/-- For `1 ≤ x, y` and convex weights, the combination
`θ₁ ζ(s, x) + θ₂ ζ(s, y) - ζ(s, θ₁ x + θ₂ y)` vanishes at `s = 0`, and its derivative at `s = 0`
is the sum of the real numbers `log (n + θ₁ x + θ₂ y) - θ₁ log (n + x) - θ₂ log (n + y)`. -/
private lemma key {x y θ₁ θ₂ : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h1 : 0 ≤ θ₁) (h2 : 0 ≤ θ₂)
    (h12 : θ₁ + θ₂ = 1) :
    θ₁ * hz x 0 + θ₂ * hz y 0 - hz (θ₁ * x + θ₂ * y) 0 = 0 ∧
      HasSum (fun n : ℕ ↦ ((Real.log ((n : ℝ) + (θ₁ * x + θ₂ * y)) - θ₁ * Real.log ((n : ℝ) + x) -
          θ₂ * Real.log ((n : ℝ) + y) : ℝ) : ℂ))
        (θ₁ * deriv (hz x) 0 + θ₂ * deriv (hz y) 0 - deriv (hz (θ₁ * x + θ₂ * y)) 0) := by
  set m := θ₁ * x + θ₂ * y with hm_def
  have hm : 1 ≤ m := by nlinarith
  set g : ℕ → ℂ → ℂ := fun n s ↦ θ₁ * (((n : ℝ) + x : ℝ) : ℂ) ^ (-s) +
    θ₂ * (((n : ℝ) + y : ℝ) : ℂ) ^ (-s) - (((n : ℝ) + m : ℝ) : ℂ) ^ (-s) with hg
  set G : ℂ → ℂ := fun s ↦ θ₁ * hz x s + θ₂ * hz y s - hz m s with hG
  set T : ℂ → ℂ := fun s ↦ ∑' n, g n s with hT
  have hpos : ∀ (n : ℕ) {u : ℝ}, 1 ≤ u → (((n : ℝ) + u : ℝ) : ℂ) ≠ 0 := fun n u hu ↦ by
    exact_mod_cast (by positivity : (0 : ℝ) < n + u).ne'
  have hu : Summable (fun n : ℕ ↦ 42 * (y - x) ^ 2 * ((n : ℝ) + 1) ^ (-3 / 2 : ℝ)) :=
    summable_bound _
  have hbound : ∀ (n : ℕ) (w : ℂ), w ∈ region →
      ‖g n w‖ ≤ 42 * (y - x) ^ 2 * ((n : ℝ) + 1) ^ (-3 / 2 : ℝ) := by
    intro n w hw
    refine (norm_combo_le n hx hy h1 h2 h12 hw.1.le).trans ?_
    gcongr
    exact norm_le_of_mem_region hw
  have hgd : ∀ n, Differentiable ℂ (g n) := fun n ↦
    (((differentiable_id.neg.const_cpow (Or.inl (hpos n hx))).const_mul _).add
      ((differentiable_id.neg.const_cpow (Or.inl (hpos n hy))).const_mul _)).sub
      (differentiable_id.neg.const_cpow (Or.inl (hpos n hm)))
  have h1U : (1 : ℂ) ∉ region := fun h ↦ by
    have := h.2.2.2; simp at this; linarith
  have hGd : DifferentiableOn ℂ G region := fun s hs ↦ by
    have hs1 : s ≠ 1 := fun h ↦ h1U (h ▸ hs)
    exact ((((differentiableAt_hz (by linarith) hs1).const_mul _).add
      ((differentiableAt_hz (by linarith) hs1).const_mul _)).sub
      (differentiableAt_hz (by linarith) hs1)).differentiableWithinAt
  have hTd : DifferentiableOn ℂ T region :=
    Complex.differentiableOn_tsum_of_summable_norm hu (fun n ↦ (hgd n).differentiableOn)
      isOpen_region hbound
  have hp : (⟨2, 2⟩ : ℂ) ∈ region := by
    simp only [region, Set.mem_ofPred_eq]; norm_num
  have hGT : G =ᶠ[nhds (⟨2, 2⟩ : ℂ)] T := by
    have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (by norm_num : (1 : ℝ) < (⟨2, 2⟩ : ℂ).re)] with s hs
    have h := (((hasSum_hz (a := x) (by linarith) hs).mul_left (θ₁ : ℂ)).add
      ((hasSum_hz (a := y) (by linarith) hs).mul_left (θ₂ : ℂ))).sub
      (hasSum_hz (a := m) (by linarith) hs)
    exact h.tsum_eq.symm
  have hEq : Set.EqOn G T region :=
    (hGd.analyticOnNhd isOpen_region).eqOn_of_preconnected_of_eventuallyEq
      (hTd.analyticOnNhd isOpen_region) convex_region.isPreconnected hp hGT
  have h0 : (0 : ℂ) ∈ region := by
    simp only [region, Set.mem_ofPred_eq]; norm_num
  have h12c : (θ₁ : ℂ) + θ₂ = 1 := by exact_mod_cast h12
  constructor
  · change G 0 = 0
    rw [hEq h0, hT]
    have : ∀ n, g n 0 = 0 := fun n ↦ by
      simp only [hg, neg_zero, Complex.cpow_zero]
      linear_combination h12c
    simp [this]
  · have hD : deriv G 0 = deriv T 0 :=
      Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_region.mem_nhds h0) hEq)
    have hGder : deriv G 0 =
        θ₁ * deriv (hz x) 0 + θ₂ * deriv (hz y) 0 - deriv (hz m) 0 :=
      (((((differentiableAt_hz (by linarith) zero_ne_one).hasDerivAt).const_mul (θ₁ : ℂ)).add
        (((differentiableAt_hz (by linarith) zero_ne_one).hasDerivAt).const_mul (θ₂ : ℂ))).sub
        ((differentiableAt_hz (by linarith) zero_ne_one).hasDerivAt)).deriv
    rw [← hGder, hD]
    convert Complex.hasSum_deriv_of_summable_norm hu (fun n ↦ (hgd n).differentiableOn)
      isOpen_region hbound h0 using 1
    ext n
    have hd : HasDerivAt (g n) (θ₁ * -(Real.log ((n : ℝ) + x) : ℂ) +
        θ₂ * -(Real.log ((n : ℝ) + y) : ℂ) - -(Real.log ((n : ℝ) + m) : ℂ)) 0 :=
      (((hasDerivAt_cpow_neg (c := (n : ℝ) + x) (by positivity)).const_mul (θ₁ : ℂ)).add
      ((hasDerivAt_cpow_neg (c := (n : ℝ) + y) (by positivity)).const_mul (θ₂ : ℂ))).sub
      (hasDerivAt_cpow_neg (c := (n : ℝ) + m) (by positivity))
    rw [hd.deriv]
    push_cast
    ring

/-- `∂ζ/∂s(0, a + 1) = ∂ζ/∂s(0, a) + log a`. -/
private lemma deriv_hz_add_one {a : ℝ} (ha : 0 < a) :
    deriv (hz (a + 1)) 0 = deriv (hz a) 0 + (Real.log a : ℂ) := by
  have h : HasDerivAt (fun s ↦ hz a s - (a : ℂ) ^ (-s)) (deriv (hz a) 0 - -(Real.log a : ℂ)) 0 :=
    ((differentiableAt_hz ha zero_ne_one).hasDerivAt).sub (hasDerivAt_cpow_neg ha)
  rw [show hz (a + 1) = fun s ↦ hz a s - (a : ℂ) ^ (-s) from funext (hz_add_one ha), h.deriv]
  ring

/-- On `[1, ∞)`, the real part of `a ↦ ∂ζ/∂s(0, a)` is convex and its imaginary part is affine. -/
private lemma comb_re_im {x y θ₁ θ₂ : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h1 : 0 ≤ θ₁) (h2 : 0 ≤ θ₂)
    (h12 : θ₁ + θ₂ = 1) :
    (deriv (hz (θ₁ * x + θ₂ * y)) 0).re ≤
        θ₁ * (deriv (hz x) 0).re + θ₂ * (deriv (hz y) 0).re ∧
      (deriv (hz (θ₁ * x + θ₂ * y)) 0).im =
        θ₁ * (deriv (hz x) 0).im + θ₂ * (deriv (hz y) 0).im := by
  have h := (key hx hy h1 h2 h12).2
  have hre := Complex.hasSum_re h
  have him := Complex.hasSum_im h
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.add_re,
    Complex.sub_im, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hre him
  constructor
  · have := hre.nonneg fun n ↦ by
      have hc := strictConcaveOn_log_Ioi.concaveOn.2
        (Set.mem_Ioi.2 (by positivity : (0 : ℝ) < n + x))
        (Set.mem_Ioi.2 (by positivity : (0 : ℝ) < n + y)) h1 h2 h12
      simp only [smul_eq_mul] at hc
      rw [show θ₁ * ((n : ℝ) + x) + θ₂ * ((n : ℝ) + y) = n + (θ₁ * x + θ₂ * y) by
        linear_combination (n : ℝ) * h12] at hc
      linarith
    linarith
  · have := him.unique hasSum_zero
    linarith

/-- A `1`-periodic function on `(0, ∞)` that is affine on `[1, ∞)` is constant on `(0, ∞)`. -/
private lemma eq_of_periodic_affine (W : ℝ → ℝ) (hper : ∀ a, 0 < a → W (a + 1) = W a)
    (haff : ∀ x y θ₁ θ₂ : ℝ, 1 ≤ x → 1 ≤ y → 0 ≤ θ₁ → 0 ≤ θ₂ → θ₁ + θ₂ = 1 →
      W (θ₁ * x + θ₂ * y) = θ₁ * W x + θ₂ * W y) {a : ℝ} (ha : 0 < a) : W a = W 1 := by
  have h := haff 1 (a + 2) (1 / (a + 1)) (a / (a + 1)) le_rfl (by linarith) (by positivity)
    (by positivity) (by field_simp; ring)
  rw [show 1 / (a + 1) * 1 + a / (a + 1) * (a + 2) = a + 1 by field_simp; ring,
    show a + 2 = a + 1 + 1 by ring, hper (a + 1) (by linarith), hper a ha] at h
  field_simp at h
  linarith

/-- The value `ζ(0, a) = 1/2 - a`. -/
private lemma hz_zero {a : ℝ} (ha : 0 < a) : hz a 0 = 1 / 2 - a := by
  have hper : ∀ a : ℝ, 0 < a → hz (a + 1) 0 = hz a 0 - 1 := fun a ha ↦ by
    rw [hz_add_one ha, neg_zero, Complex.cpow_zero]
  have haff : ∀ x y θ₁ θ₂ : ℝ, 1 ≤ x → 1 ≤ y → 0 ≤ θ₁ → 0 ≤ θ₂ → θ₁ + θ₂ = 1 →
      hz (θ₁ * x + θ₂ * y) 0 = θ₁ * hz x 0 + θ₂ * hz y 0 := fun x y θ₁ θ₂ hx hy h1 h2 h12 ↦ by
    linear_combination -(key hx hy h1 h2 h12).1
  have h1 : hz 1 0 = -1 / 2 := by rw [hz_one, riemannZeta_zero]
  have hre := eq_of_periodic_affine (fun a ↦ (hz a 0 + a).re)
    (fun a ha ↦ by simp only [hper a ha]; push_cast; simp only [Complex.add_re, Complex.sub_re,
      Complex.one_re]; ring)
    (fun x y θ₁ θ₂ hx hy h1 h2 h12 ↦ by
      simp only [haff x y θ₁ θ₂ hx hy h1 h2 h12]; push_cast
      simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]; ring) ha
  have him := eq_of_periodic_affine (fun a ↦ (hz a 0).im)
    (fun a ha ↦ by simp [hper a ha])
    (fun x y θ₁ θ₂ hx hy h1 h2 h12 ↦ by
      simp only [haff x y θ₁ θ₂ hx hy h1 h2 h12, Complex.add_im, Complex.im_ofReal_mul]) ha
  simp only [h1] at hre him
  apply Complex.ext <;> simp at hre him ⊢ <;> norm_num at hre him ⊢ <;> linarith

/-- `∂ζ/∂s(0, 1) = ζ'(0) = -log(2π)/2`. -/
private lemma deriv_hz_one : deriv (hz 1) 0 = ((-(Real.log (2 * Real.pi) / 2) : ℝ) : ℂ) := by
  rw [hz_one, deriv_riemannZeta_zero, show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by
    push_cast; ring, ← Complex.ofReal_log (by positivity)]
  push_cast
  ring

/-- The derivative `∂ζ/∂s(0, a) = log Γ(a) - log(2π)/2`, by the Bohr–Mollerup theorem. -/
private lemma deriv_hz {a : ℝ} (ha : 0 < a) :
    deriv (hz a) 0 = ((Real.log (Real.Gamma a) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) := by
  set R : ℝ → ℝ := fun a ↦ (deriv (hz a) 0).re with hR
  have hRper : ∀ {a : ℝ}, 0 < a → R (a + 1) = R a + Real.log a := fun ha ↦ by
    simp only [hR, deriv_hz_add_one ha, Complex.add_re, Complex.ofReal_re]
  have hR1 : R 1 = -(Real.log (2 * Real.pi) / 2) := by
    simp only [hR, deriv_hz_one, Complex.ofReal_re]
  have hconv : ConvexOn ℝ (Set.Ioi 0) R := by
    refine ⟨convex_Ioi 0, fun x hx y hy θ₁ θ₂ h1 h2 h12 ↦ ?_⟩
    simp only [smul_eq_mul]
    have hx' : (0 : ℝ) < x := hx
    have hy' : (0 : ℝ) < y := hy
    have hm : 0 < θ₁ * x + θ₂ * y := by
      rcases h1.eq_or_lt with h | h
      · subst h; simp only [zero_add] at h12; subst h12; simpa using hy'
      · positivity
    have hc := strictConcaveOn_log_Ioi.concaveOn.2 hx hy h1 h2 h12
    simp only [smul_eq_mul] at hc
    have hcomb := (comb_re_im (x := x + 1) (y := y + 1) (by linarith) (by linarith) h1 h2 h12).1
    rw [show θ₁ * (x + 1) + θ₂ * (y + 1) = θ₁ * x + θ₂ * y + 1 by linear_combination h12] at hcomb
    change R (θ₁ * x + θ₂ * y + 1) ≤ θ₁ * R (x + 1) + θ₂ * R (y + 1) at hcomb
    rw [hRper hm, hRper hx', hRper hy'] at hcomb
    nlinarith
  have hΓ := Real.eq_Gamma_of_log_convex (f := fun a ↦ Real.exp (R a - R 1))
    ((hconv.add_const (-R 1)).congr fun a _ ↦ by simp [sub_eq_add_neg])
    (fun {y} hy ↦ by
      simp only [hRper hy]
      rw [show R y + Real.log y - R 1 = Real.log y + (R y - R 1) by ring, Real.exp_add,
        Real.exp_log hy])
    (fun _ ↦ Real.exp_pos _) (by simp) (Set.mem_Ioi.2 ha)
  have hRa : R a = Real.log (Real.Gamma a) - Real.log (2 * Real.pi) / 2 := by
    have := congrArg Real.log hΓ
    simp only [Real.log_exp] at this
    linarith
  set I : ℝ → ℝ := fun a ↦ (deriv (hz a) 0).im with hI
  have hIa : I a = I 1 := eq_of_periodic_affine I
    (fun a ha ↦ by simp only [hI, deriv_hz_add_one ha, Complex.add_im, Complex.ofReal_im, add_zero])
    (fun x y θ₁ θ₂ hx hy h1 h2 h12 ↦ (comb_re_im hx hy h1 h2 h12).2) ha
  have hI1 : I 1 = 0 := by simp only [hI, deriv_hz_one, Complex.ofReal_im]
  apply Complex.ext
  · simpa [hR] using hRa
  · change I a = _
    rw [hIa, hI1, Complex.ofReal_im]

@[expose] public section

/-- **Lerch's formula for the Hurwitz zeta function at $s = 0$.** For every real $a > 0$,
the Hurwitz zeta function has value $1/2-a$ and complex derivative
$\log \Gamma(a)-\log(2\pi)/2$ at $s = 0$.

Mathlib's `HurwitzZeta.hurwitzZeta` takes a parameter modulo $1$. To recover the Hurwitz zeta
function for arbitrary positive $a$, write $a=b+k$ with $k=\lceil a\rceil-1\in\mathbb N$ and
$0<b\le1$. Subtract $\sum_{j=0}^{k-1}(b+j)^{-s}$ from the function with parameter $b$.
For $a=1$, this gives the value and derivative of the Riemann zeta function at zero.

Source: *NIST Digital Library of Mathematical Functions*, Chapter 25, equations 25.11.4,
25.11.13 and 25.11.18, <https://dlmf.nist.gov/25.11>. -/
public theorem hurwitzZeta_zero_and_deriv (a : ℝ) (ha : 0 < a) :
    let k := Nat.ceil a - 1
    let b := a - (k : ℝ)
    let zeta : ℂ → ℂ := fun s ↦
      HurwitzZeta.hurwitzZeta (b : UnitAddCircle) s -
        ∑ j ∈ Finset.range k, ((b + (j : ℝ) : ℝ) : ℂ) ^ (-s)
    zeta 0 = (1 : ℂ) / 2 - (a : ℂ) ∧
      HasDerivAt zeta ((Real.log (Real.Gamma a) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) 0 := by
  intro k b zeta
  change hz a 0 = 1 / 2 - a ∧
    HasDerivAt (hz a) ((Real.log (Real.Gamma a) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) 0
  exact ⟨hz_zero ha, deriv_hz ha ▸ (differentiableAt_hz ha zero_ne_one).hasDerivAt⟩

end

end MetaMathlibExt
