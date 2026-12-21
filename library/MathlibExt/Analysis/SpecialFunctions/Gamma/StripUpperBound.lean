/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import MathlibExt.Analysis.Complex.PhragmenLindelofHalfStripInterpolation
public import MathlibExt.NumberTheory.LSeries.LindelofOfRiemannHypothesis

/-!
# An upper bound for the Gamma function in vertical strips

In every vertical strip `σ₁ ≤ Re s ≤ σ₂` with `1/2 ≤ σ₁`, the Gamma function decays like
`exp (-(π / 2) |Im s|)` up to a power of `|Im s|`: there are `C` and `A` with
`‖Γ(s)‖ ≤ C |Im s|^A exp (-(π / 2) |Im s|)` for `|Im s| ≥ 1`. This is the upper half of the
complex Stirling estimate `|Γ(σ + it)| ~ √(2π) |t|^(σ - 1/2) e^(-π|t|/2)`, with a non-optimal
exponent `A`.

## Proof

On the line `Re s = 1/2` the reflection formula gives `‖Γ(1/2 + it)‖² = π / cosh (π t)`, and on the
line `Re s = n + 1/2` the recurrence `Γ(s + 1) = s Γ(s)` multiplies this by a polynomial in `t`.
Inside the strip `‖Γ(s)‖ ≤ Γ(Re s)` is bounded. The Phragmén–Lindelöf principle in a vertical
half-strip (`PhragmenLindelof.exists_norm_le_mul_exp_interp_of_upper_vertical_half_strip`),
applied to `Γ(s) / (s + 1)^n`, carries the bound `exp (-(π / 2) Im s)` from the two sides inside;
the lower half-plane follows from `Γ(conj s) = conj Γ(s)`.

## Main results

* `Complex.exists_norm_Gamma_le_mul_rpow_mul_exp`.
-/

@[expose] public section

open Complex Set Real

namespace Complex

-- The module `MathlibExt/Analysis/ArchDatumRDerivative.lean` has private Gamma lemmas of the same
-- kind (`‖Γ(1/2 + iy)‖² = π / cosh (π y)`, `‖Γ(s)‖ ≤ ‖Γ(Re s)‖`, comparisons of `‖Γ‖` at two
-- abscissae on one line, lower bounds, and bounds for `1/Γ`), but none states a decaying upper
-- bound for `Γ` in a vertical strip, and that module carries the archimedean Whittaker theory.
-- The bound here is proved from Mathlib, `MetaMathlibExt.norm_Gamma_le_Gamma_re` and the
-- half-strip Phragmén–Lindelöf principle, with its remaining helpers kept private. Mathlib's
-- `Complex.norm_Gamma_le_norm_Gamma_add_one` bounds `‖Γ(s)‖` by `‖Γ(s + 1)‖`, the opposite
-- direction to the step from `Re s = 1/2` to `Re s = n + 1/2` needed here.

-- `‖Γ(1/2 + it)‖² = π / cosh (π t)`, from the reflection formula.
private theorem norm_Gamma_one_half_add_sq (t : ℝ) :
    ‖Gamma (1 / 2 + t * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * t) := by
  set z : ℂ := 1 / 2 + t * I with hz
  have h1 : 1 - z = (starRingEnd ℂ) z := by
    apply Complex.ext <;> simp [hz]; norm_num
  have hrefl := Gamma_mul_Gamma_one_sub z
  rw [h1, Gamma_conj] at hrefl
  have hsin : Complex.sin (Real.pi * z) = (Real.cosh (Real.pi * t) : ℂ) := by
    rw [hz, mul_add, Complex.sin_add, show (Real.pi : ℂ) * (1 / 2) = (Real.pi / 2 : ℝ) by
      push_cast; ring]
    rw [← ofReal_sin, ← ofReal_cos, Real.sin_pi_div_two, Real.cos_pi_div_two,
      show (Real.pi : ℂ) * (t * I) = ((Real.pi * t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.cos_mul_I, Complex.sin_mul_I, ofReal_cosh]
    simp
  have hn : ‖Gamma z * (starRingEnd ℂ) (Gamma z)‖ = ‖Gamma z‖ ^ 2 := by
    rw [norm_mul, Complex.norm_conj, sq]
  rw [← hn, hrefl, hsin, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos (Real.cosh_pos _)]

-- `‖Γ(1/2 + it)‖ ≤ √(2π) exp (-(π / 2) |t|)`.
private theorem norm_Gamma_one_half_add_le (t : ℝ) :
    ‖Gamma (1 / 2 + t * I)‖ ≤ √(2 * Real.pi) * Real.exp (-(Real.pi / 2) * |t|) := by
  have hc : Real.exp (Real.pi * |t|) / 2 ≤ Real.cosh (Real.pi * t) := by
    rw [← Real.cosh_abs, abs_mul, abs_of_pos Real.pi_pos, Real.cosh_eq]
    linarith [Real.exp_pos (-(Real.pi * |t|))]
  have hsq : ‖Gamma (1 / 2 + t * I)‖ ^ 2 ≤
      (√(2 * Real.pi) * Real.exp (-(Real.pi / 2) * |t|)) ^ 2 := by
    rw [norm_Gamma_one_half_add_sq, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    have he : Real.exp ((2 : ℕ) * (-(Real.pi / 2) * |t|)) = (Real.exp (Real.pi * |t|))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; push_cast; ring
    rw [he, div_le_iff₀ (Real.cosh_pos _)]
    have hE := Real.exp_pos (Real.pi * |t|)
    calc Real.pi = 2 * Real.pi * (Real.exp (Real.pi * |t|))⁻¹ * (Real.exp (Real.pi * |t|) / 2) := by
          field_simp
      _ ≤ 2 * Real.pi * (Real.exp (Real.pi * |t|))⁻¹ * Real.cosh (Real.pi * t) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

-- Two complex numbers with the same imaginary part and `0 ≤ Re u ≤ Re v` satisfy `‖u‖ ≤ ‖v‖`.
private theorem norm_le_norm_of_re_le {u v : ℂ} (him : u.im = v.im) (h0 : 0 ≤ u.re)
    (h : u.re ≤ v.re) : ‖u‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, him]
  nlinarith

-- On the line `Re s = 1/2`, `‖Γ(s + m)‖ ≤ ‖s + m + 1‖^m ‖Γ(s)‖`.
private theorem norm_Gamma_add_nat_le (z : ℂ) (hz : z.re = 1 / 2) (m : ℕ) :
    ‖Gamma (z + m)‖ ≤ ‖z + m + 1‖ ^ m * ‖Gamma z‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hne : z + m ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp [hz] at this; linarith
    have hrec : Gamma (z + ((m + 1 : ℕ) : ℂ)) = (z + m) * Gamma (z + m) := by
      rw [show z + ((m + 1 : ℕ) : ℂ) = z + m + 1 by push_cast; ring, Gamma_add_one _ hne]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hmono : ‖z + m + 1‖ ≤ ‖z + ((m + 1 : ℕ) : ℂ) + 1‖ :=
      norm_le_norm_of_re_le (by simp) (by simp [hz]; linarith) (by simp)
    have hmono' : ‖z + m‖ ≤ ‖z + ((m + 1 : ℕ) : ℂ) + 1‖ :=
      norm_le_norm_of_re_le (by simp) (by simp [hz]; linarith) (by simp; linarith)
    rw [hrec, norm_mul, pow_succ]
    calc ‖z + m‖ * ‖Gamma (z + m)‖ ≤ ‖z + ((m + 1 : ℕ) : ℂ) + 1‖ * (‖z + m + 1‖ ^ m * ‖Gamma z‖) :=
          mul_le_mul hmono' ih (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖z + ((m + 1 : ℕ) : ℂ) + 1‖ * (‖z + ((m + 1 : ℕ) : ℂ) + 1‖ ^ m * ‖Gamma z‖) := by
          gcongr
      _ = _ := by ring

-- The bound in the upper half of the strip `1/2 ≤ Re s ≤ n + 1/2`, for `Γ(s) / (s + 1)^n`.
private theorem exists_norm_Gamma_le_upper (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ n + 1 / 2 → 1 ≤ s.im →
      ‖Gamma s‖ ≤ C * ‖s + 1‖ ^ n * Real.exp (-(Real.pi / 2) * s.im) := by
  set b : ℝ := n + 1 / 2 with hb
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hab : (1 / 2 : ℝ) < b + 1 := by rw [hb]; linarith
  -- `Γ(Re s)` is bounded on `[1/2, b + 1]`.
  obtain ⟨K, hK⟩ : ∃ K, ∀ x ∈ Icc (1 / 2 : ℝ) (b + 1), ‖Real.Gamma x‖ ≤ K := by
    refine isCompact_Icc.exists_bound_of_continuousOn fun x hx => ?_
    refine (Real.differentiableAt_Gamma fun m h => ?_).continuousAt.continuousWithinAt
    have : (0 : ℝ) < x := by linarith [hx.1]
    linarith [show (-(m : ℝ)) ≤ 0 by simp [Nat.cast_nonneg]]
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK (1 / 2) ⟨le_rfl, hab.le⟩)
  set f : ℂ → ℂ := fun s => Gamma s / (s + 1) ^ n with hf
  have hpow : ∀ s : ℂ, 0 ≤ s.re → 1 ≤ ‖(s + 1) ^ n‖ := by
    intro s hs
    rw [norm_pow]
    refine one_le_pow₀ ?_
    calc (1 : ℝ) ≤ (s + 1).re := by simp; linarith
      _ ≤ ‖s + 1‖ := Complex.re_le_norm _
  have hfle : ∀ s : ℂ, 0 ≤ s.re → ‖f s‖ ≤ ‖Gamma s‖ := by
    intro s hs
    rw [hf, norm_div]
    exact div_le_self (norm_nonneg _) (hpow s hs)
  have hGK : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ b + 1 → ‖Gamma s‖ ≤ K := fun s h1 h2 =>
    (MetaMathlibExt.norm_Gamma_le_Gamma_re (by linarith)).trans
      ((le_abs_self _).trans (by simpa using hK s.re ⟨h1, h2⟩))
  have hdiff : DifferentiableOn ℂ f {w : ℂ | 1 / 2 ≤ w.re} := by
    intro w hw
    have hw' : (1 / 2 : ℝ) ≤ w.re := hw
    refine (DifferentiableAt.div ?_ (by fun_prop) (pow_ne_zero _ ?_)).differentiableWithinAt
    · refine differentiableAt_Gamma _ fun m h => ?_
      have := congrArg Complex.re h
      simp at this
      linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
    · intro h; have := congrArg Complex.re h; simp at this; linarith
  have hcl : closure (Ioo (1 / 2) b ×ℂ Ioi 1) ⊆ {w : ℂ | 1 / 2 ≤ w.re} :=
    closure_minimal (fun w hw => hw.1.1.le) (isClosed_le continuous_const Complex.continuous_re)
  obtain ⟨C', hC'⟩ := PhragmenLindelof.exists_norm_le_mul_exp_interp_of_upper_vertical_half_strip
    (a := 1 / 2) (b := b) (T := 1) (C := √(2 * Real.pi)) (M := K) (α := -(Real.pi / 2))
    (β := -(Real.pi / 2)) (f := f)
    ((hdiff.mono hcl).diffContOnCl)
    ⟨0, div_pos Real.pi_pos (by rw [hb]; linarith), Real.log (max K 1),
      Asymptotics.IsBigO.of_bound 1 (Filter.eventually_inf_principal.2
        (Filter.Eventually.of_forall fun w hw => by
          rw [zero_mul, Real.exp_zero, mul_one, Real.exp_log (by positivity : (0 : ℝ) < max K 1),
            one_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ max K 1)]
          exact (hfle w (by linarith [hw.1.1])).trans
            ((hGK w hw.1.1.le (by linarith [hw.1.2])).trans (le_max_left _ _))))⟩
    (fun w hw hT => by
      have hw' : w = 1 / 2 + w.im * I := by
        apply Complex.ext <;> simp [hw]
      have h := norm_Gamma_one_half_add_le w.im
      rw [← hw', abs_of_pos (by linarith : (0 : ℝ) < w.im)] at h
      exact (hfle w (by rw [hw]; norm_num)).trans h)
    (fun w hw hT => by
      set z : ℂ := 1 / 2 + w.im * I with hz
      have hzre : z.re = 1 / 2 := by simp [hz]
      have hwz : w = z + n := by
        apply Complex.ext
        · simp [hz, hw, hb]; ring
        · simp [hz]
      have hpos : 0 < ‖(w + 1) ^ n‖ := lt_of_lt_of_le one_pos (hpow w (by rw [hw, hb]; positivity))
      rw [hf]
      simp only
      rw [norm_div, div_le_iff₀ hpos]
      have h1 := norm_Gamma_add_nat_le z hzre n
      rw [← hwz] at h1
      have h2 := norm_Gamma_one_half_add_le w.im
      rw [abs_of_pos (by linarith : (0 : ℝ) < w.im)] at h2
      rw [norm_pow]
      calc ‖Gamma w‖ ≤ ‖w + 1‖ ^ n * ‖Gamma z‖ := h1
        _ ≤ ‖w + 1‖ ^ n * (√(2 * Real.pi) * Real.exp (-(Real.pi / 2) * w.im)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring)
    (fun w hw h1 h2 => (hfle w (by linarith)).trans (hGK w h1 (by linarith)))
  refine ⟨C', fun s h1 h2 h3 => ?_⟩
  have hs := hC' s h1 h2 h3
  have he : (-(Real.pi / 2) + (-(Real.pi / 2) - -(Real.pi / 2)) * (s.re - 1 / 2) / (b - 1 / 2)) =
      -(Real.pi / 2) := by ring
  rw [he] at hs
  have hne : (s + 1) ^ n ≠ 0 := pow_ne_zero _ (by
    intro h; have := congrArg Complex.re h; simp at this; linarith)
  have hGs : Gamma s = f s * (s + 1) ^ n := by rw [hf]; field_simp
  rw [hGs, norm_mul, norm_pow]
  have hC'0 : 0 ≤ C' * Real.exp (-(Real.pi / 2) * s.im) := (norm_nonneg _).trans hs
  calc ‖f s‖ * ‖s + 1‖ ^ n ≤ C' * Real.exp (-(Real.pi / 2) * s.im) * ‖s + 1‖ ^ n :=
        mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

/-- **An upper bound for the Gamma function in vertical strips.** For real $\sigma_1, \sigma_2$ with
$1/2 \le \sigma_1$ there are $C, A \ge 0$ such that
$\|\Gamma(s)\| \le C\,|\operatorname{Im} s|^A \exp(-(\pi/2)\,|\operatorname{Im} s|)$ for every complex
$s$ with $\sigma_1 \le \operatorname{Re} s \le \sigma_2$ and $|\operatorname{Im} s| \ge 1$.

Source: E. C. Titchmarsh, *The theory of functions*, 2nd ed., Oxford (1939), §4.42, for the
asymptotic $|\Gamma(\sigma + it)| \sim \sqrt{2\pi}\,|t|^{\sigma - 1/2} e^{-\pi|t|/2}$, of which this
is the upper half with a non-optimal exponent; the proof here goes through the reflection formula
and the Phragmén–Lindelöf principle instead. -/
theorem exists_norm_Gamma_le_mul_rpow_mul_exp (σ₁ σ₂ : ℝ) (h : 1 / 2 ≤ σ₁) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → 1 ≤ |s.im| →
      ‖Gamma s‖ ≤ C * |s.im| ^ A * Real.exp (-(Real.pi / 2) * |s.im|) := by
  set n : ℕ := ⌈σ₂⌉₊ + 1 with hn
  obtain ⟨C', hC'⟩ := exists_norm_Gamma_le_upper n (by omega)
  have hσn : σ₂ ≤ n + 1 / 2 := by
    have := Nat.le_ceil σ₂
    have h' : ((⌈σ₂⌉₊ : ℕ) : ℝ) + 1 = n := by rw [hn]; push_cast; ring
    linarith
  set K : ℝ := |σ₂| + 2 with hK
  refine ⟨max C' 0 * K ^ n, n, by positivity, by positivity, fun s h1 h2 h3 => ?_⟩
  -- Reduce to the upper half-plane through `Γ(conj s) = conj Γ(s)`.
  have key : ∀ w : ℂ, σ₁ ≤ w.re → w.re ≤ σ₂ → 1 ≤ w.im →
      ‖Gamma w‖ ≤ max C' 0 * K ^ n * |w.im| ^ (n : ℝ) * Real.exp (-(Real.pi / 2) * |w.im|) := by
    intro w hw1 hw2 hw3
    have hw := hC' w (by linarith) (by linarith) hw3
    have habs : |w.im| = w.im := abs_of_pos (by linarith)
    have hnorm : ‖w + 1‖ ≤ K * w.im := by
      calc ‖w + 1‖ ≤ |(w + 1).re| + |(w + 1).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = |w.re + 1| + w.im := by simp [habs]
        _ ≤ (|σ₂| + 1) + w.im := by
            gcongr
            rw [abs_le]; constructor <;> cases abs_cases σ₂ <;> linarith
        _ ≤ K * w.im := by rw [hK]; nlinarith [abs_nonneg σ₂]
    rw [habs, Real.rpow_natCast]
    calc ‖Gamma w‖ ≤ C' * ‖w + 1‖ ^ n * Real.exp (-(Real.pi / 2) * w.im) := hw
      _ ≤ max C' 0 * ‖w + 1‖ ^ n * Real.exp (-(Real.pi / 2) * w.im) := by
          gcongr; exact le_max_left _ _
      _ ≤ max C' 0 * (K * w.im) ^ n * Real.exp (-(Real.pi / 2) * w.im) := by gcongr
      _ = _ := by rw [mul_pow]; ring_nf
  rcases le_or_gt 0 s.im with him | him
  · rw [abs_of_nonneg him] at h3
    exact key s h1 h2 h3
  · have hc := key ((starRingEnd ℂ) s) (by simpa using h1) (by simpa using h2)
      (by rw [abs_of_neg him] at h3; simpa using h3)
    rwa [Gamma_conj, Complex.norm_conj, Complex.conj_im, abs_neg] at hc

end Complex
