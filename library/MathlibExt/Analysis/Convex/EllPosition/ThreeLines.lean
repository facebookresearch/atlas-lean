/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A two-constants bound in the unit disc

Let `f` be an entire function with `f (conj z) = conj (f z)`, bounded by `m` on the real
segment `[-1, 1]` and by `d m` (`d ≥ 1`) on the closed unit disc. Then for `‖z‖ ≤ 1`,
`‖f z‖ ≤ m d ^ ((4 / π) arctan ‖z‖)`, and consequently `‖f' (0)‖ ≤ m d ^ ((4 / π) arctan r) / r`
for `0 < r ≤ 1`.

The proof maps the open strip `0 < re ζ < π / 2` onto the open upper half disc by
`ζ ↦ (e^{iζ} - 1) / (e^{iζ} + 1)` (the line `re ζ = 0` onto the open segment `(-1, 1)` and the
line `re ζ = π / 2` onto the open upper semicircle `{w : ‖w‖ = 1, 0 < im w}`) and applies
Hadamard's three lines theorem; the harmonic measure of the upper semicircle in the upper half
disc at `z` is `(2 / π) arg ((1 + z) / (1 - z)) ≤ (4 / π) arctan ‖z‖`. Points of the lower
half disc are reached through the symmetry `f (conj z) = conj (f z)`.

## References

* G. Pisier, *Holomorphic semigroups and the geometry of Banach spaces*, Ann. of Math. 115 (1982)
  (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.ConvexGeometry

set_option autoImplicit false

open Complex Set Metric
open Complex.HadamardThreeLines

/-- **A conformal map from a strip to the disc.** This is the function
$\phi : \mathbb{C} \to \mathbb{C}$, $\phi(\zeta) = (e^{i\zeta} - 1)/(e^{i\zeta} + 1)$, with the
convention $w/0 = 0$ at the points where $e^{i\zeta} = -1$. It maps the closed strip
$0 \le \operatorname{Re} \zeta \le \pi/2$ into the closed unit disc and its edge
$\operatorname{Re} \zeta = 0$ into the interval $[-1, 1]$ (proved below).

Source: defined here. -/
noncomputable def stripToDisc (ζ : ℂ) : ℂ := (cexp (I * ζ) - 1) / (cexp (I * ζ) + 1)

/-- For `0 ≤ re ζ ≤ π / 2`, `re (exp (i ζ)) ≥ 0`. -/
private theorem re_cexp_I_mul_nonneg {ζ : ℂ} (h0 : 0 ≤ ζ.re) (h1 : ζ.re ≤ Real.pi / 2) :
    0 ≤ (cexp (I * ζ)).re := by
  rw [Complex.exp_re]
  have e1 : (I * ζ).re = -ζ.im := by simp
  have e2 : (I * ζ).im = ζ.re := by simp
  rw [e1, e2]
  exact mul_nonneg (Real.exp_pos _).le
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩)

/-- `w + 1 ≠ 0` when `re w ≥ 0`. -/
private theorem add_one_ne_zero_of_re_nonneg {w : ℂ} (hw : 0 ≤ w.re) : w + 1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

/-- `‖w - 1‖ ≤ ‖w + 1‖` when `re w ≥ 0`. -/
private theorem norm_sub_one_le_norm_add_one {w : ℂ} (hw : 0 ≤ w.re) : ‖w - 1‖ ≤ ‖w + 1‖ := by
  have h1 : ‖w - 1‖ ^ 2 ≤ ‖w + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, add_im, add_zero]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

/-- **Norm bound for the strip-to-disc map.** Let $\phi(\zeta) = (e^{i\zeta} - 1)/(e^{i\zeta} + 1)$.
If $0 \le \operatorname{Re} \zeta \le \pi/2$, then $|\phi(\zeta)| \le 1$. -/
theorem norm_stripToDisc_le {ζ : ℂ} (h0 : 0 ≤ ζ.re) (h1 : ζ.re ≤ Real.pi / 2) :
    ‖stripToDisc ζ‖ ≤ 1 := by
  have hw := re_cexp_I_mul_nonneg h0 h1
  rw [stripToDisc, norm_div]
  exact div_le_one_of_le₀ (norm_sub_one_le_norm_add_one hw) (norm_nonneg _)

/-- **Complex differentiability of the strip-to-disc map on the closed strip.** Let
$\phi(\zeta) = (e^{i\zeta} - 1)/(e^{i\zeta} + 1)$. If $0 \le \operatorname{Re} \zeta \le \pi/2$,
then $\phi$ is complex differentiable at $\zeta$. -/
theorem differentiableAt_stripToDisc {ζ : ℂ} (h0 : 0 ≤ ζ.re) (h1 : ζ.re ≤ Real.pi / 2) :
    DifferentiableAt ℂ stripToDisc ζ := by
  have hw := re_cexp_I_mul_nonneg h0 h1
  have hd : DifferentiableAt ℂ (fun ζ : ℂ ↦ cexp (I * ζ)) ζ :=
    (differentiableAt_id.const_mul I).cexp
  exact (hd.sub_const 1).div (hd.add_const 1) (add_one_ne_zero_of_re_nonneg hw)

/-- **Image of the imaginary axis under the strip-to-disc map.** Let
$\phi(\zeta) = (e^{i\zeta} - 1)/(e^{i\zeta} + 1)$. If $\operatorname{Re} \zeta = 0$, then
$\phi(\zeta)$ is a real number $\rho$ with $|\rho| \le 1$. -/
theorem stripToDisc_of_re_eq_zero {ζ : ℂ} (h : ζ.re = 0) :
    ∃ ρ : ℝ, |ρ| ≤ 1 ∧ stripToDisc ζ = ρ := by
  have hζ : I * ζ = ((-ζ.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [h]
  set e := Real.exp (-ζ.im) with he
  have hepos : 0 < e := Real.exp_pos _
  refine ⟨(e - 1) / (e + 1), ?_, ?_⟩
  · rw [abs_div, abs_of_pos (by linarith : 0 < e + 1)]
    exact div_le_one_of_le₀ (by rw [abs_le]; constructor <;> linarith) (by linarith)
  · rw [stripToDisc, hζ, ← Complex.ofReal_exp, ← he]
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]

/-- **A two-constants bound in the unit disc.** Let $f : \mathbb{C} \to \mathbb{C}$ be an entire
function with $f(\bar z) = \overline{f(z)}$ for every $z$, and let $m \ge 0$ and $d \ge 1$ be real
numbers such that $|f(\rho)| \le m$ for every real $\rho$ with $|\rho| \le 1$ and $|f(z)| \le d m$
for every complex $z$ with $|z| \le 1$. Then $|f(z)| \le m \, d^{(4/\pi) \arctan |z|}$ for every
complex $z$ with $|z| \le 1$. -/
theorem norm_le_of_strip_bounds (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hconj : ∀ z, f ((starRingEnd ℂ) z) = (starRingEnd ℂ) (f z)) {m d : ℝ} (hm : 0 ≤ m)
    (hd : 1 ≤ d) (hreal : ∀ ρ : ℝ, |ρ| ≤ 1 → ‖f ρ‖ ≤ m)
    (hdisc : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ d * m) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖f z‖ ≤ m * d ^ (4 / Real.pi * Real.arctan ‖z‖) := by
  have hpi := Real.pi_pos
  rcases hz.lt_or_eq with hz1 | hz1
  swap
  · rw [hz1, Real.arctan_one, show 4 / Real.pi * (Real.pi / 4) = 1 by field_simp,
      Real.rpow_one, mul_comm]
    exact hdisc z hz
  rcases hm.lt_or_eq with hm0 | hm0
  swap
  · have := hdisc z hz
    rw [← hm0, mul_zero] at this
    rw [← hm0, zero_mul]
    exact this
  suffices key : ∀ w : ℂ, ‖w‖ < 1 → 0 ≤ w.im →
      ‖f w‖ ≤ m * d ^ (4 / Real.pi * Real.arctan ‖w‖) by
    rcases le_total 0 z.im with h | h
    · exact key z hz1 h
    · have := key ((starRingEnd ℂ) z) (by rwa [Complex.norm_conj])
        (by rw [Complex.conj_im]; linarith)
      rwa [hconj, Complex.norm_conj, Complex.norm_conj] at this
  intro w hw1 hwim
  set F : ℂ → ℂ := fun ζ ↦ f (stripToDisc ζ) with hFdef
  have hclosed : IsClosed (verticalClosedStrip 0 (Real.pi / 2)) :=
    isClosed_Icc.preimage continuous_re
  have hsub : closure (verticalStrip 0 (Real.pi / 2)) ⊆ verticalClosedStrip 0 (Real.pi / 2) :=
    closure_minimal (fun ζ hζ ↦ ⟨hζ.1.le, hζ.2.le⟩) hclosed
  have hdiffF : ∀ ζ ∈ verticalClosedStrip 0 (Real.pi / 2), DifferentiableAt ℂ F ζ :=
    fun ζ hζ ↦ (hf _).comp ζ (differentiableAt_stripToDisc hζ.1 hζ.2)
  have hdc : DiffContOnCl ℂ F (verticalStrip 0 (Real.pi / 2)) :=
    DifferentiableOn.diffContOnCl fun ζ hζ ↦ (hdiffF ζ (hsub hζ)).differentiableWithinAt
  have hbdd : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 (Real.pi / 2)) := by
    refine ⟨d * m, ?_⟩
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hdisc _ (norm_stripToDisc_le hζ.1 hζ.2)
  have ha : ∀ ζ ∈ re ⁻¹' {(0 : ℝ)}, ‖F ζ‖ ≤ m := by
    intro ζ hζ
    obtain ⟨ρ, hρ, hρeq⟩ := stripToDisc_of_re_eq_zero (show ζ.re = 0 from hζ)
    simp only [hFdef, hρeq]
    exact hreal ρ hρ
  have hb : ∀ ζ ∈ re ⁻¹' {Real.pi / 2}, ‖F ζ‖ ≤ d * m := by
    intro ζ hζ
    have h' : ζ.re = Real.pi / 2 := hζ
    exact hdisc _ (norm_stripToDisc_le (by rw [h']; positivity) h'.le)
  -- the preimage of `w`
  have hw1' : (1 : ℂ) - w ≠ 0 := by
    intro h
    have : ‖w‖ = 1 := by rw [← sub_eq_zero.1 h]; simp
    linarith
  have hw1'' : (1 : ℂ) + w ≠ 0 := by
    intro h
    have : w = -1 := by linear_combination h
    rw [this] at hw1
    simp at hw1
  set w₀ := (1 + w) / (1 - w) with hw₀
  have hw₀ne : w₀ ≠ 0 := div_ne_zero hw1'' hw1'
  have hN : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.2 hw1'
  have hnorm2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre : w₀.re = (1 - ‖w‖ ^ 2) / Complex.normSq (1 - w) := by
    rw [hw₀, Complex.div_re, hnorm2]
    simp only [add_re, one_re, sub_re, add_im, one_im, sub_im]
    field_simp
    ring
  have him : w₀.im = 2 * w.im / Complex.normSq (1 - w) := by
    rw [hw₀, Complex.div_im]
    simp only [add_re, one_re, sub_re, add_im, one_im, sub_im]
    field_simp
    ring
  have hr2 : ‖w‖ ^ 2 < 1 := by
    have := norm_nonneg w
    nlinarith
  have hrepos : 0 < w₀.re := by rw [hre]; exact div_pos (by linarith) hN
  have himnn : 0 ≤ w₀.im := by rw [him]; exact div_nonneg (by linarith) hN.le
  set ζ₀ := -I * Complex.log w₀ with hζ₀
  have hζ₀re : ζ₀.re = Complex.arg w₀ := by
    simp [hζ₀, Complex.log_im]
  have harg0 : 0 ≤ Complex.arg w₀ := Complex.arg_nonneg_iff.2 himnn
  have harglt : Complex.arg w₀ < Real.pi / 2 := by
    have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hrepos)
    exact (le_abs_self _).trans_lt this
  have hexp : cexp (I * ζ₀) = w₀ := by
    rw [hζ₀, ← mul_assoc, show I * -I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_mul,
      Complex.exp_log hw₀ne]
  have hFζ₀ : F ζ₀ = f w := by
    simp only [hFdef, stripToDisc, hexp, hw₀]
    congr 1
    field_simp
    ring
  have hmem : ζ₀ ∈ verticalClosedStrip 0 (Real.pi / 2) := by
    change ζ₀.re ∈ Icc 0 (Real.pi / 2)
    rw [hζ₀re]
    exact ⟨harg0, harglt.le⟩
  have h3 := norm_le_interp_of_mem_verticalClosedStrip' (by positivity) hmem hdc hbdd ha hb
  rw [hFζ₀, hζ₀re, sub_zero, sub_zero] at h3
  set θ := Complex.arg w₀ / (Real.pi / 2) with hθ
  have hmd : m ^ (1 - θ) * (d * m) ^ θ = m * d ^ θ := by
    rw [Real.mul_rpow (by linarith) hm, ← mul_assoc, mul_comm (m ^ (1 - θ)), mul_assoc,
      ← Real.rpow_add hm0, sub_add_cancel, Real.rpow_one, mul_comm]
  rw [hmd] at h3
  -- the harmonic-measure estimate
  have harg : Complex.arg w₀ ≤ 2 * Real.arctan ‖w‖ := by
    have htan : Real.tan (Complex.arg w₀) = 2 * w.im / (1 - ‖w‖ ^ 2) := by
      rw [Complex.tan_arg, hre, him]
      field_simp
    have hb2 : 2 * w.im / (1 - ‖w‖ ^ 2) ≤ (‖w‖ + ‖w‖) / (1 - ‖w‖ * ‖w‖) := by
      have h1 : w.im ≤ ‖w‖ := Complex.im_le_norm w
      rw [← sq]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hadd := Real.arctan_add (x := ‖w‖) (y := ‖w‖) (by nlinarith [norm_nonneg w])
    calc Complex.arg w₀ = Real.arctan (Real.tan (Complex.arg w₀)) :=
          (Real.arctan_tan (by linarith) harglt).symm
      _ ≤ Real.arctan ((‖w‖ + ‖w‖) / (1 - ‖w‖ * ‖w‖)) := by
          rw [htan]; exact Real.arctan_mono hb2
      _ = 2 * Real.arctan ‖w‖ := by rw [← hadd]; ring
  have hθle : θ ≤ 4 / Real.pi * Real.arctan ‖w‖ := by
    rw [hθ, div_le_iff₀ (by positivity)]
    calc Complex.arg w₀ ≤ 2 * Real.arctan ‖w‖ := harg
      _ = 4 / Real.pi * Real.arctan ‖w‖ * (Real.pi / 2) := by field_simp; ring
  calc ‖f w‖ ≤ m * d ^ θ := h3
    _ ≤ m * d ^ (4 / Real.pi * Real.arctan ‖w‖) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd hθle) hm

/-- **Derivative bound at the origin.** Let $f : \mathbb{C} \to \mathbb{C}$ be an entire function
with $f(\bar z) = \overline{f(z)}$ for every $z$, and let $m \ge 0$ and $d \ge 1$ be real numbers
such that $|f(\rho)| \le m$ for every real $\rho$ with $|\rho| \le 1$ and $|f(z)| \le d m$ for every
complex $z$ with $|z| \le 1$. Then $|f'(0)| \le m \, d^{(4/\pi) \arctan r} / r$ for every real $r$
with $0 < r \le 1$. -/
theorem norm_deriv_zero_le_of_strip_bounds (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hconj : ∀ z, f ((starRingEnd ℂ) z) = (starRingEnd ℂ) (f z)) {m d : ℝ} (hm : 0 ≤ m)
    (hd : 1 ≤ d) (hreal : ∀ ρ : ℝ, |ρ| ≤ 1 → ‖f ρ‖ ≤ m)
    (hdisc : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ d * m) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ‖deriv f 0‖ ≤ m * d ^ (4 / Real.pi * Real.arctan r) / r := by
  refine norm_deriv_le_of_forall_mem_sphere_norm_le hr0 hf.diffContOnCl fun z hz ↦ ?_
  have hzr : ‖z‖ = r := by simpa using hz
  have := norm_le_of_strip_bounds f hf hconj hm hd hreal hdisc (z := z) (by rw [hzr]; exact hr1)
  rwa [hzr] at this

end MathlibExt.ConvexGeometry
