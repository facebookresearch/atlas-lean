/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Half-angle and whole-angle beta integrals

The half-angle substitution evaluates the product of two complex powers. For a nonnegative
integer cosine exponent `m` and a complex sine exponent `v` with `-1 < v.re`, reflection about
`π / 2` gives the whole-angle integral: the two halves add for even `m` and cancel for odd `m`,
including when the sine power is integrably singular at the endpoints.

## References

* Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related Sums*,
  INTEGERS 26 (2026), Article A19, pp. 1–24: Section 2, equation (7), and
  Lemma 1, equations (10) and (11), https://math.colgate.edu/~integers/aa19/aa19.pdf.
-/

namespace MetaMathlibExt

open Complex MeasureTheory Real Set

/-- **Generalized binomial coefficient of complex arguments.** For complex numbers $u$ and $v$, the
generalized binomial coefficient is
$$
\binom{u}{v} = \frac{\Gamma(u+1)}{\Gamma(v+1)\,\Gamma(u-v+1)},
$$
where $\Gamma$ is taken to be $0$ at the non-positive integers (its poles) and division by $0$
gives $0$. In particular $\binom{u}{v} = 0$ whenever $v$ or $u - v$ is a negative integer, and at
natural arguments $\binom{u}{v}$ is the ordinary binomial coefficient.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Section 2, equation (7). -/
@[expose] public noncomputable def gammaBinom (u v : ℂ) : ℂ :=
  Complex.Gamma (u + 1) / (Complex.Gamma (v + 1) * Complex.Gamma (u - v + 1))

/-- **Reciprocal of a generalized binomial coefficient.** The reciprocal is the product of the
   two lower Gamma factors divided by the upper one, including the zero cases under Lean's
   conventions for inversion and division. -/
public theorem inv_gammaBinom (u v : ℂ) :
    (gammaBinom u v)⁻¹ = Gamma (v + 1) * Gamma (u - v + 1) / Gamma (u + 1) := by
  rw [gammaBinom, inv_div]

/-- **The generalized binomial coefficient at natural arguments.** For all natural numbers $n$
and $k$, the generalized binomial coefficient of complex arguments at $(n, k)$, namely
$\Gamma(n+1)/(\Gamma(k+1)\,\Gamma(n-k+1))$, equals the ordinary binomial coefficient
$\binom{n}{k}$; in particular it is $0$ when $k > n$.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Section 2 (definitions of the binomial and the
generalized binomial coefficients). -/
public theorem gammaBinom_natCast (n k : ℕ) : gammaBinom n k = n.choose k := by
  unfold gammaBinom
  rcases le_or_gt k n with h | h
  · have e : (n : ℂ) - k + 1 = ((n - k : ℕ) : ℂ) + 1 := by
      rw [Nat.cast_sub h]
    rw [e, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
      Complex.Gamma_nat_eq_factorial, Nat.cast_choose ℂ h]
  · obtain ⟨d, rfl⟩ : ∃ d, k = n + d + 1 := ⟨k - n - 1, by omega⟩
    have e : (n : ℂ) - ((n + d + 1 : ℕ) : ℂ) + 1 = -(d : ℂ) := by
      push_cast; ring
    rw [e, Complex.Gamma_neg_nat_eq_zero, mul_zero, div_zero,
      Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

-- Absorb one factor of the Jacobian. The positive-base assumption is used only
-- in the open interval, so this cancellation imposes no endpoint convention.
private lemma mul_sq_cpow_half_sub_one {s : ℝ} (hs : 0 < s) (z : ℂ) :
    (s : ℂ) * ((s ^ 2 : ℝ) : ℂ) ^ ((z + 1) / 2 - 1) = (s : ℂ) ^ z := by
  have hn := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [sq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hs.le hs.le, ← Complex.cpow_add _ _ hn]
  conv_lhs => lhs; rw [← Complex.cpow_one (s : ℂ)]
  rw [← Complex.cpow_add _ _ hn]
  congr 1
  ring

private lemma sin_cos_half_pos {x : ℝ} (hx : x ∈ Ioo 0 π) :
    0 < Real.sin (x / 2) ∧ 0 < Real.cos (x / 2) :=
  ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩⟩

private lemma beta_pullback {x : ℝ} (hx : x ∈ Ioo 0 π) (u v : ℂ) :
    (Real.sin (x / 2) * Real.cos (x / 2)) •
        ((((Real.sin (x / 2) ^ 2 : ℝ) : ℂ) ^ ((v + 1) / 2 - 1)) *
          (1 - ((Real.sin (x / 2) ^ 2 : ℝ) : ℂ)) ^ ((u + 1) / 2 - 1)) =
      (Real.cos (x / 2) : ℂ) ^ u * (Real.sin (x / 2) : ℂ) ^ v := by
  obtain ⟨hs, hc⟩ := sin_cos_half_pos hx
  have hsq : (1 : ℂ) - ((Real.sin (x / 2) ^ 2 : ℝ) : ℂ) = ((Real.cos (x / 2) ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast (show 1 - Real.sin (x / 2) ^ 2 = Real.cos (x / 2) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (x / 2)])
  rw [Complex.real_smul, Complex.ofReal_mul, hsq, ← mul_sq_cpow_half_sub_one hc u,
    ← mul_sq_cpow_half_sub_one hs v]
  ring

private lemma beta_parameter_pos {z : ℂ} (hz : -1 < z.re) : 0 < ((z + 1) / 2).re := by
  rw [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
  linarith

-- With t = sin²(x/2) the Jacobian is sin(x/2) cos(x/2). Transport convergence
-- along the same substitution as the integral; neither endpoint need be regular.
private lemma halfAngle_integrable_and_beta (u v : ℂ) (hu : -1 < u.re) (hv : -1 < v.re) :
    IntervalIntegrable (fun x : ℝ ↦ (Real.cos (x / 2) : ℂ) ^ u * (Real.sin (x / 2) : ℂ) ^ v)
        volume 0 π ∧
      (∫ x in (0 : ℝ)..π, (Real.cos (x / 2) : ℂ) ^ u * (Real.sin (x / 2) : ℂ) ^ v) =
        Complex.betaIntegral ((v + 1) / 2) ((u + 1) / 2) := by
  let f (x : ℝ) := Real.sin (x / 2) ^ 2
  let d (x : ℝ) := Real.sin (x / 2) * Real.cos (x / 2)
  let g (t : ℝ) := (t : ℂ) ^ ((v + 1) / 2 - 1) * (1 - (t : ℂ)) ^ ((u + 1) / 2 - 1)
  have hder (x : ℝ) : HasDerivAt f (d x) x := by
    convert! (((hasDerivAt_id x).div_const 2).sin.pow 2) using 1
    dsimp [d]
    ring
  have hc : ContinuousOn f (uIcc 0 π) := fun x _ ↦ (hder x).continuousAt.continuousWithinAt
  have hd : ∀ x ∈ Ioo (min 0 π) (max 0 π), HasDerivAt f (d x) x := fun x _ ↦ hder x
  have hp : ∀ x ∈ Ioo (min 0 π) (max 0 π), 0 ≤ d x := by
    rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le]
    exact fun x hx ↦ mul_nonneg (sin_cos_half_pos hx).1.le (sin_cos_half_pos hx).2.le
  have he : EqOn (fun x ↦ d x • (g ∘ f) x)
      (fun x ↦ (Real.cos (x / 2) : ℂ) ^ u * (Real.sin (x / 2) : ℂ) ^ v) (Ioo 0 π) :=
    fun _ hx ↦ beta_pullback hx u v
  have h0 : f 0 = 0 := by simp [f]
  have hπ : f π = 1 := by simp [f]
  constructor
  · apply IntervalIntegrable.congr_uIoo _ (uIoo_of_le Real.pi_pos.le ▸ he)
    apply (intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonneg hc hd hp).2
    rw [h0, hπ]
    exact Complex.betaIntegral_convergent (beta_parameter_pos hv) (beta_parameter_pos hu)
  · rw [← intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le he,
      intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg hc hd hp, h0, hπ]
    rfl

/-- **Integrability of the mixed half-angle powers.** For complex exponents `u` and `v` with
real parts greater than `-1`, the product of the principal powers
$\cos(x/2)^u\sin(x/2)^v$ is interval integrable on $[0, \pi]$. -/
public theorem intervalIntegrable_cos_half_cpow_mul_sin_half_cpow (u v : ℂ)
    (hu : -1 < u.re) (hv : -1 < v.re) :
    IntervalIntegrable (fun x : ℝ ↦ (Real.cos (x / 2) : ℂ) ^ u * (Real.sin (x / 2) : ℂ) ^ v)
      volume 0 π :=
  (halfAngle_integrable_and_beta u v hu hv).1

/-- **Integrability of whole-angle trigonometric powers.** For every natural number $m$ and every
complex number $v$ with $\operatorname{Re} v > -1$, the product $\cos^m x \, \sin(x)^v$ is
interval integrable on $[0, \pi]$, where $\sin(x)^v$ is the principal complex power of the
nonnegative real $\sin x$.

Source: derived here from the half-angle integrability of Lemma 1 in Kunle Adegoke,
*A Short Proof of Knuth's Old Sum, Generalizations and Related Sums*, INTEGERS 26 (2026),
Article A19 (`integers-2026-A19-lem-1`). -/
public theorem intervalIntegrable_cos_pow_mul_sin_cpow (m : ℕ) (v : ℂ) (hv : -1 < v.re) :
    IntervalIntegrable (fun x : ℝ ↦ (Real.cos x : ℂ) ^ m * (Real.sin x : ℂ) ^ v)
      volume 0 π := by
  let f (x : ℝ) : ℂ := (Real.cos x : ℂ) ^ m * (Real.sin x : ℂ) ^ v
  have hm : -1 < (m : ℂ).re := by
    rw [Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hHalf : IntervalIntegrable (fun x : ℝ ↦ f (x / 2)) volume 0 π := by
    simpa only [f, Complex.cpow_natCast] using (halfAngle_integrable_and_beta m v hm hv).1
  have hUndo (x : ℝ) : 2 * x / 2 = x := by ring
  have hLeft : IntervalIntegrable f volume 0 (π / 2) := by
    simpa only [hUndo, zero_div] using hHalf.comp_mul_left (c := 2)
  have hReflect (x : ℝ) : f (π - x) = (-1 : ℂ) ^ m * f x := by
    simp only [f, Real.cos_pi_sub, Real.sin_pi_sub, Complex.ofReal_neg]
    rw [← neg_one_mul (Real.cos x : ℂ), mul_pow, mul_assoc]
  have hmid : π - π / 2 = π / 2 := by ring
  have hReflected : IntervalIntegrable (fun x ↦ f (π - x)) volume (π / 2) π := by
    simpa only [hmid, sub_zero] using (hLeft.comp_sub_left π).symm
  have hReflectBack : (fun x ↦ (-1 : ℂ) ^ m * f (π - x)) = f := by
    funext x
    rw [← hReflect (π - x), sub_sub_cancel]
  exact hLeft.trans (hReflectBack ▸ hReflected.const_mul ((-1 : ℂ) ^ m))

/-- For `-1 < z.re`, the Gamma value `Γ(z / 2 + 1)` is nonzero. -/
private lemma gamma_half_add_one_ne_zero (z : ℂ) (hz : -1 < z.re) :
    Complex.Gamma (z / 2 + 1) ≠ 0 :=
  Complex.Gamma_ne_zero_of_re_pos (by
    rw [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
    linarith)

-- Legendre duplication in the normalization of the generalized binomial.
private lemma gamma_half_eq (z : ℂ) (hz : -1 < z.re) :
    Complex.Gamma ((z + 1) / 2) =
      (2 : ℂ) ^ (-z) * (√π : ℝ) * gammaBinom z (z / 2) * Complex.Gamma (z / 2 + 1) := by
  have h := Complex.Gamma_mul_Gamma_add_half ((z + 1) / 2)
  rw [show (z + 1) / 2 + 1 / 2 = z / 2 + 1 by ring,
    show 2 * ((z + 1) / 2) = z + 1 by ring, show 1 - (z + 1) = -z by ring] at h
  have hn := gamma_half_add_one_ne_zero z hz
  rw [gammaBinom, show z - z / 2 = z / 2 by ring]
  generalize Complex.Gamma (z / 2 + 1) = a at hn h ⊢
  apply (mul_left_inj' hn).mp
  rw [h]
  field_simp

/-- **Integral of $\cos^u(x/2)\sin^v(x/2)$ over $[0, \pi]$.** For all complex numbers $u$ and $v$
with $\operatorname{Re} u > -1$ and $\operatorname{Re} v > -1$,
$$
\int_0^\pi \cos(x/2)^u \sin(x/2)^v \, dx =
2^{-u-v} \pi \binom{u}{u/2} \binom{v}{v/2} \binom{(u+v)/2}{u/2}^{-1},
$$
where the powers are principal complex powers of the nonnegative reals $\cos(x/2)$ and
$\sin(x/2)$, and $\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\,\Gamma(a-b+1))$ is the generalized
binomial coefficient of complex arguments.

This is equation (10) of the source.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Lemma 1 (`integers-2026-A19-lem-1`). -/
public theorem integral_cos_half_cpow_mul_sin_half_cpow (u v : ℂ) (hu : -1 < u.re)
    (hv : -1 < v.re) :
    ∫ x in (0 : ℝ)..Real.pi, ((Real.cos (x / 2) : ℂ)) ^ u * ((Real.sin (x / 2) : ℂ)) ^ v =
      (2 : ℂ) ^ (-u - v) * Real.pi * gammaBinom u (u / 2) * gammaBinom v (v / 2) *
        (gammaBinom ((u + v) / 2) (u / 2))⁻¹ := by
  have hπ : ((√π : ℝ) : ℂ) ^ 2 = (π : ℂ) := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  rw [(halfAngle_integrable_and_beta u v hu hv).2, Complex.betaIntegral_eq_Gamma_mul_div _ _
    (beta_parameter_pos hv) (beta_parameter_pos hu), gamma_half_eq v hv, gamma_half_eq u hu,
    show (v + 1) / 2 + (u + 1) / 2 = (u + v) / 2 + 1 by ring,
    show -u - v = -u + -v by ring, Complex.cpow_add _ _ (by norm_num)]
  rw [inv_gammaBinom, show (u + v) / 2 - u / 2 = v / 2 by ring, ← hπ]
  ring

/-- **Integral of $\sin(x/2)$ to a complex power over $[0, \pi]$.** For every complex number $u$
with $\operatorname{Re} u > -1$,
$$
\int_0^\pi \sin(x/2)^u \, dx = 2^{-u} \pi \binom{u}{u/2},
$$
where $\sin(x/2)^u$ is the principal complex power of the nonnegative real $\sin(x/2)$ and
$\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\,\Gamma(a-b+1))$ is the generalized binomial coefficient
of complex arguments.

This is the second equality of equation (8) of the source.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Lemma 1 (`integers-2026-A19-lem-1`). -/
public theorem integral_sin_half_cpow (u : ℂ) (hu : -1 < u.re) :
    ∫ x in (0 : ℝ)..Real.pi, ((Real.sin (x / 2) : ℂ)) ^ u =
      (2 : ℂ) ^ (-u) * Real.pi * gammaBinom u (u / 2) := by
  have hright : gammaBinom (u / 2) 0 = 1 := by
    simp [gammaBinom, Complex.Gamma_one, gamma_half_add_one_ne_zero u hu]
  have hzero : gammaBinom 0 0 = 1 := by simp [gammaBinom, Complex.Gamma_one]
  simpa only [Complex.cpow_zero, one_mul, neg_zero, zero_sub, zero_div, hzero, zero_add, hright,
    inv_one, mul_one] using integral_cos_half_cpow_mul_sin_half_cpow 0 u (by norm_num) hu

/-- **Integral of $\cos^m x \, \sin^v x$ over $[0, \pi]$.** For every natural number $m$ and every
complex number $v$ with $\operatorname{Re} v > -1$, the integral
$\int_0^\pi \cos^m x \, \sin(x)^v \, dx$ equals
$2^{-m-v} \pi \binom{m}{m/2} \binom{v}{v/2} \binom{(m+v)/2}{m/2}^{-1}$ if $m$ is even and $0$
if $m$ is odd. Here $\sin(x)^v$ is the principal complex power of the nonnegative real $\sin x$
and $\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\,\Gamma(a-b+1))$ is the generalized binomial
coefficient of complex arguments.

This is equation (11) of the source.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Lemma 1 (`integers-2026-A19-lem-1`). -/
public theorem integral_cos_pow_mul_sin_cpow (m : ℕ) (v : ℂ) (hv : -1 < v.re) :
    ∫ x in (0 : ℝ)..Real.pi, ((Real.cos x : ℂ)) ^ m * ((Real.sin x : ℂ)) ^ v =
      if Even m then
        (2 : ℂ) ^ (-(m : ℂ) - v) * Real.pi * gammaBinom m ((m : ℂ) / 2) *
          gammaBinom v (v / 2) * (gammaBinom ((m + v) / 2) ((m : ℂ) / 2))⁻¹
      else 0 := by
  let f (x : ℝ) : ℂ := (Real.cos x : ℂ) ^ m * (Real.sin x : ℂ) ^ v
  have hm : -1 < (m : ℂ).re := by
    rw [Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hInt : IntervalIntegrable f volume 0 π := intervalIntegrable_cos_pow_mul_sin_cpow m v hv
  have hmidMem : π / 2 ∈ uIcc (0 : ℝ) π :=
    mem_uIcc.mpr (Or.inl ⟨by positivity, half_le_self Real.pi_pos.le⟩)
  have hLeft : IntervalIntegrable f volume 0 (π / 2) :=
    hInt.mono_set (uIcc_subset_uIcc left_mem_uIcc hmidMem)
  have hRight : IntervalIntegrable f volume (π / 2) π :=
    hInt.mono_set (uIcc_subset_uIcc hmidMem right_mem_uIcc)
  have hReflect (x : ℝ) : f (π - x) = (-1 : ℂ) ^ m * f x := by
    simp only [f, Real.cos_pi_sub, Real.sin_pi_sub, Complex.ofReal_neg]
    rw [← neg_one_mul (Real.cos x : ℂ), mul_pow, mul_assoc]
  have hmid : π - π / 2 = π / 2 := by ring
  have hReverse : (∫ x in (0 : ℝ)..π / 2, f (π - x)) = ∫ x in π / 2..π, f x := by
    simpa only [hmid, sub_zero] using
      (intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2) f π)
  have hSplit : (∫ x in (0 : ℝ)..π, f x) =
      (∫ x in (0 : ℝ)..π / 2, f x) + (-1 : ℂ) ^ m * (∫ x in (0 : ℝ)..π / 2, f x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hLeft hRight, ← hReverse]
    simp only [hReflect, intervalIntegral.integral_const_mul]
  have hHalfArg (x : ℝ) : (1 / 2 : ℝ) * x = x / 2 := by ring
  have hScale : (∫ x in (0 : ℝ)..π, f (x / 2)) =
      (2 : ℂ) * (∫ x in (0 : ℝ)..π / 2, f x) := by
    have hs := intervalIntegral.integral_comp_mul_left (a := 0) (b := π) (c := 1 / 2) f
      (by norm_num)
    simp only [hHalfArg, zero_div] at hs
    simpa only [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, Complex.real_smul, Complex.ofReal_ofNat]
      using hs
  have hFormula : (∫ x in (0 : ℝ)..π, f (x / 2)) =
      (2 : ℂ) ^ (-(m : ℂ) - v) * Real.pi * gammaBinom m ((m : ℂ) / 2) *
        gammaBinom v (v / 2) * (gammaBinom ((m + v) / 2) ((m : ℂ) / 2))⁻¹ := by
    simpa only [f, Complex.cpow_natCast] using integral_cos_half_cpow_mul_sin_half_cpow m v hm hv
  change (∫ x in (0 : ℝ)..π, f x) = _
  by_cases he : Even m
  · have hsign : (-1 : ℂ) ^ m = 1 := by simpa only [one_pow] using he.neg_pow (1 : ℂ)
    rw [ite_eq_left he, ← hFormula, hScale, hSplit, hsign, one_mul, two_mul]
  · have ho : Odd m := (Nat.even_or_odd m).resolve_left he
    have hsign : (-1 : ℂ) ^ m = -1 := by simpa only [one_pow] using ho.neg_pow (1 : ℂ)
    rw [ite_eq_right he, hSplit, hsign, neg_one_mul, add_neg_cancel]

/-- **Convolution of generalized central binomial coefficients.** For complex numbers $u$ and
$w$ write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\,\Gamma(u-w+1))$ for the generalized
binomial coefficient, which is the ordinary binomial coefficient at natural arguments. For
every natural number $n$ and every real number $v > -1$,
$$\sum_{k=0}^{n} \binom{n}{k} \binom{2k+v}{(2k+v)/2} \binom{2n-2k+v}{(2n-2k+v)/2}
\binom{n+v}{(2k+v)/2}^{-1} = 2^{2n} \binom{v}{v/2}.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 6 (`integers-2026-A19-thm-6`). -/
public theorem sum_choose_gammaBinom_convolution (n : ℕ) (v : ℝ) (hv : -1 < v) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * gammaBinom (2 * k + v) ((2 * k + v) / 2) *
          gammaBinom (2 * n - 2 * k + v) ((2 * n - 2 * k + v) / 2) *
          (gammaBinom (n + v) ((2 * k + v) / 2))⁻¹ =
      2 ^ (2 * n) * gammaBinom v (v / 2) := by
  let a (k : ℕ) : ℂ := 2 * k + v
  let b (k : ℕ) : ℂ := 2 * n - 2 * k + v
  let f (u w : ℂ) (x : ℝ) : ℂ := (Real.cos (x / 2) : ℂ) ^ u * (Real.sin (x / 2) : ℂ) ^ w
  let c : ℂ := (2 : ℂ) ^ (-2 * n - 2 * v : ℂ) * Real.pi
  have htwo : (2 : ℂ) ≠ 0 := by norm_num
  have hc : c ≠ 0 := mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl htwo))
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have ha (k : ℕ) : -1 < (a k).re := by
    simp [a, Complex.mul_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hb (k : ℕ) (hk : k ≤ n) : -1 < (b k).re := by
    simp [b, Complex.mul_re]
    linarith [Nat.cast_le (α := ℝ).2 hk]
  have hpoint : EqOn
      (fun x ↦ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * f (a k) (b k) x)
      (f v v) (Ioo 0 π) := by
    intro x hx
    let C : ℂ := Real.cos (x / 2)
    let S : ℂ := Real.sin (x / 2)
    obtain ⟨hs, hc'⟩ := sin_cos_half_pos hx
    have hC : C ≠ 0 := Complex.ofReal_ne_zero.mpr hc'.ne'
    have hS : S ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hsq : C ^ 2 + S ^ 2 = 1 := by
      dsimp [C, S]
      rw [add_comm]
      exact_mod_cast Real.sin_sq_add_cos_sq (x / 2)
    change (∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (C ^ a k * S ^ b k)) =
      C ^ (v : ℂ) * S ^ (v : ℂ)
    calc
      _ = ∑ k ∈ Finset.range (n + 1),
          ((C ^ 2) ^ k * (S ^ 2) ^ (n - k) * n.choose k) * (C ^ (v : ℂ) * S ^ (v : ℂ)) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show a k = (k : ℂ) * 2 + v by dsimp [a]; ring,
          show b k = ((n - k : ℕ) : ℂ) * 2 + v by dsimp [b]; rw [Nat.cast_sub hkn]; ring,
          Complex.cpow_add _ _ hC, Complex.cpow_add _ _ hS, Complex.cpow_nat_mul,
          Complex.cpow_nat_mul, Complex.cpow_two, Complex.cpow_two]
        ring
      _ = _ := by rw [← Finset.sum_mul, ← add_pow, hsq, one_pow, one_mul]
  have hsum : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) *
      (∫ x in (0 : ℝ)..π, f (a k) (b k) x)) = ∫ x in (0 : ℝ)..π, f v v x := by
    rw [← intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le hpoint,
      intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_const_mul]
    · intro k hk
      exact ((halfAngle_integrable_and_beta _ _ (ha k)
        (hb k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))).1).const_mul _
  apply (mul_left_inj' hc).mp
  calc
    _ = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) *
        (∫ x in (0 : ℝ)..π, f (a k) (b k) x) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      change _ = (n.choose k : ℂ) * (∫ x in (0 : ℝ)..π,
        (Real.cos (x / 2) : ℂ) ^ a k * (Real.sin (x / 2) : ℂ) ^ b k)
      rw [integral_cos_half_cpow_mul_sin_half_cpow _ _ (ha k)
        (hb k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))),
        show (a k + b k) / 2 = (n : ℂ) + v by dsimp [a, b]; ring,
        show -a k - b k = -2 * (n : ℂ) - 2 * v by dsimp [a, b]; ring]
      dsimp [a, b, c]
      ring
    _ = ∫ x in (0 : ℝ)..π, f v v x := hsum
    _ = _ := by
      have hv' : -1 < (v : ℂ).re := by simpa only [Complex.ofReal_re] using hv
      have hcentral : gammaBinom v ((v : ℂ) / 2) ≠ 0 := by
        have h := gamma_half_add_one_ne_zero (v : ℂ) hv'
        rw [gammaBinom, show (v : ℂ) - v / 2 = v / 2 by ring]
        refine div_ne_zero (Complex.Gamma_ne_zero_of_re_pos ?_) (mul_ne_zero h h)
        rw [Complex.add_re, Complex.one_re]
        linarith [hv']
      have hscale : (2 : ℂ) ^ (-(v : ℂ) - v) * Real.pi = c * (2 : ℂ) ^ (2 * n) := by
        dsimp [c]
        rw [← Complex.cpow_natCast (2 : ℂ) (2 * n), mul_right_comm,
          ← Complex.cpow_add _ _ htwo]
        congr 2
        push_cast
        ring
      change (∫ x in (0 : ℝ)..π, (Real.cos (x / 2) : ℂ) ^ (v : ℂ) *
        (Real.sin (x / 2) : ℂ) ^ (v : ℂ)) = _
      rw [integral_cos_half_cpow_mul_sin_half_cpow _ _ hv' hv',
        show ((v : ℂ) + v) / 2 = v by ring, hscale]
      simp only [mul_assoc, mul_inv_cancel₀ hcentral, mul_one]
      ring

end MetaMathlibExt
