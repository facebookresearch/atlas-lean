/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-! # A second-derivative test for exponential sums

Group the summands by the integer part of `f' + √ρ`. Within each group, count the
points where `f'` is close to the integer and use cancellation on the remaining interval.
The cancellation comes from summation by parts with weights `1 / (1 - e(x))`, where
`x` is a phase increment reduced modulo one.
-/

namespace MetaMathlibExt

open Finset Real
open Complex (I)

noncomputable section

local notation "E" => fun x : ℝ ↦ Complex.exp (2 * π * I * (x : ℂ))

private def weight (x : ℝ) : ℂ := (1 - E x)⁻¹

private lemma weight_spec {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hx' : x ≤ 1 - δ) :
    weight x * (1 - E x) = 1 ∧ ‖weight x‖ ≤ 1 / (2 * δ) ∧
      weight x = (1 + I * (Real.cot (π * x) : ℂ)) / 2 := by
  have hs : δ ≤ Real.sin (π * x) := by
    rcases le_total x (1 / 2) with h | h
    · have := Real.le_sin_mul (x := 2 * x) (by linarith) (by linarith)
      rw [show π / 2 * (2 * x) = π * x by ring] at this
      linarith
    · have := Real.le_sin_mul (x := 2 * (1 - x)) (by linarith) (by linarith)
      rw [show π / 2 * (2 * (1 - x)) = π - π * x by ring, Real.sin_pi_sub] at this
      linarith
  have hn : 2 * δ ≤ ‖1 - E x‖ := by
    rw [norm_sub_rev, show E x = Complex.exp (I * ((2 * π * x : ℝ) : ℂ)) by
      dsimp; push_cast; ring_nf, Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2 * π * x / 2 = π * x by ring, Real.norm_eq_abs]
    exact (by linarith : 2 * δ ≤ 2 * Real.sin (π * x)).trans (le_abs_self _)
  have hne := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hn)
  unfold weight
  refine ⟨inv_mul_cancel₀ hne, ?_, ?_⟩
  · rw [norm_inv, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hn
  · rw [Complex.ofReal_cot, Complex.ofReal_mul, Complex.cot_pi_eq_exp_ratio]
    field_simp [Complex.I_ne_zero, hne]
    ring

-- The weights all have real part 1/2, and their imaginary parts decrease.
private lemma weight_variation {δ x y : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1 - δ) : ‖weight y - weight x‖ = (weight x).im - (weight y).im := by
  have hpos : ∀ t : ℝ, δ ≤ t → t ≤ 1 - δ → 0 < Real.sin (π * t) := by
    intro t ht ht'
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (hδ.trans_le ht))
      (mul_lt_of_lt_one_right pi_pos (by linarith))
  have hcot : Real.cot (π * y) ≤ Real.cot (π * x) := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
      div_le_div_iff₀ (hpos y (hx.trans hxy) hy) (hpos x hx (hxy.trans hy))]
    have h := Real.sin_nonneg_of_nonneg_of_le_pi
      (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hxy pi_pos.le))
      (by nlinarith [pi_pos] : π * y - π * x ≤ π)
    rw [Real.sin_sub] at h
    linarith
  rw [(weight_spec hδ hx (hxy.trans hy)).2.2, (weight_spec hδ (hx.trans hxy) hy).2.2]
  rw [show (1 + I * (Real.cot (π * y) : ℂ)) / 2 - (1 + I * (Real.cot (π * x) : ℂ)) / 2 =
    I * ((Real.cot (π * y) - Real.cot (π * x) : ℝ) : ℂ) / 2 by push_cast; ring]
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hcot)]
  simp [-Complex.ofReal_cot]
  ring

private lemma phase_step (u v : ℝ) (k : ℤ) : E (v - u - k) * E u = E v := by
  dsimp
  rw [← Complex.exp_add, ← mul_one (Complex.exp (2 * π * I * (v : ℂ))),
    ← Complex.exp_int_mul_two_pi_mul_I (-k), ← Complex.exp_add]
  push_cast
  ring_nf

private lemma norm_phase (x : ℝ) : ‖E x‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

-- Keep the last weight free. At each step we choose the preceding weight using the
-- actual increment; its imaginary part pays exactly for the variation of the weights.
/-- **First-derivative bound between successive integers.** Let $l≤u$ and $k$ be integers,
and $δ>0$. If $f$ is differentiable on the real line with nondecreasing derivative on
$[l,u]$ taking values in $[k+δ,k+1-δ]$, the sum of $e^{2π i f(n)}$ over the integers
in $[l,u]$ has modulus at most $2/δ+1$. -/
public lemma norm_sum_away {l u k : ℤ} (hlu : l ≤ u) {δ : ℝ} (hδ : 0 < δ)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hm : MonotoneOn (deriv f) (Set.Icc (l : ℝ) u))
    (hl : (k : ℝ) + δ ≤ deriv f l) (hu : deriv f u ≤ k + 1 - δ) :
    ‖∑ n ∈ Icc l u, E (f n)‖ ≤ 2 / δ + 1 := by
  let z (n : ℤ) := E (f n)
  let C := 1 / (2 * δ)
  have hsum (n : ℤ) (hn : l ≤ n) (hn' : n ≤ u) (x : ℝ)
      (hx : deriv f n - k ≤ x) (hx' : x ≤ 1 - δ) :
      ‖(∑ i ∈ Ico l n, z i) + weight x * z n‖ + (weight x).im ≤ 2 * C := by
    induction n using Int.inductionOn' (b := l) generalizing x with
    | zero =>
      have hw := (weight_spec hδ (by linarith : δ ≤ x) hx').2.1
      rw [Ico_self, sum_empty, zero_add, norm_mul, show ‖z l‖ = 1 from norm_phase _, mul_one]
      dsimp [C]
      linarith [(le_abs_self _).trans (Complex.abs_im_le_norm (weight x))]
    | pred n h _ => omega
    | succ n h ih =>
      have hln : (l : ℝ) ≤ n := by exact_mod_cast h
      have hnu : ((n + 1 : ℤ) : ℝ) ≤ u := by exact_mod_cast hn'
      have hn1 : (n : ℝ) < ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
      obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f hn1 hf.continuous.continuousOn
        hf.differentiableOn
      have ht' : t ∈ Set.Icc (l : ℝ) u := ⟨hln.trans ht.1.le, ht.2.le.trans hnu⟩
      have ht₁ := hm ⟨hln, hn1.le.trans hnu⟩ ht' ht.1.le
      have ht₂ := hm ht' ⟨hln.trans hn1.le, hnu⟩ ht.2.le
      have ht₀ := hm (Set.left_mem_Icc.mpr (hln.trans (hn1.le.trans hnu))) ht' ht'.1
      rw [show ((n + 1 : ℤ) : ℝ) - n = 1 by push_cast; ring, div_one] at he
      let y := deriv f t - k
      have hy : δ ≤ y := by dsimp [y]; linarith
      have hyx : y ≤ x := by dsimp [y]; linarith
      have hi := ih h (by omega) y (sub_le_sub_right ht₁ _) (hyx.trans hx')
      have hz : E y * z n = z (n + 1) := by
        dsimp only [y, z]
        rw [he]
        exact phase_step _ _ _
      have hw := (weight_spec hδ hy (hyx.trans hx')).1
      have heq : z n + weight x * z (n + 1) =
          weight y * z n + (weight x - weight y) * z (n + 1) := by
        rw [← hz]
        linear_combination -(z n) * hw
      rw [show Ico l (n + 1) = Icc l n by ext; simp,
        ← sum_Ico_add_eq_sum_Icc h, add_assoc, heq, ← add_assoc]
      refine (add_le_add_left (norm_add_le _ _) _).trans ?_
      rw [norm_mul, show ‖z (n + 1)‖ = 1 from norm_phase _, mul_one,
        weight_variation hδ hy hyx hx']
      linarith
  let x := deriv f u - k
  have hxu : x ≤ 1 - δ := by dsimp [x]; linarith
  have hreal : (l : ℝ) ≤ u := by exact_mod_cast hlu
  have hxl : δ ≤ x := by
    dsimp [x]
    linarith [hm (Set.left_mem_Icc.mpr hreal) (Set.right_mem_Icc.mpr hreal) hreal]
  have hw : ‖weight x‖ ≤ C := (weight_spec hδ hxl hxu).2.1
  have hi := hsum u hlu le_rfl x le_rfl hxu
  have him := (abs_le.mp ((Complex.abs_im_le_norm (weight x)).trans hw)).1
  change ‖∑ n ∈ Icc l u, z n‖ ≤ _
  rw [← sum_Ico_add_eq_sum_Icc hlu]
  have hh := norm_le_norm_add_norm_sub ((∑ i ∈ Ico l u, z i) + weight x * z u)
    (∑ i ∈ Ico l u, z i)
  rw [add_sub_cancel_left, norm_mul, show ‖z u‖ = 1 from norm_phase _, mul_one] at hh
  refine (norm_add_le _ _).trans ?_
  rw [show ‖z u‖ = 1 from norm_phase _]
  linarith [show 4 * C = 2 / δ by dsimp [C]; ring]

private lemma card_Icc_real {l u : ℤ} (h : l ≤ u) :
    (#(Icc l u) : ℝ) = u + 1 - (l : ℝ) := by
  exact_mod_cast Int.card_Icc_of_le l u (by omega)

-- Each strip [k - δ, k + 1 - δ) has a short initial part and a part where the
-- derivative stays away from integers. The latter may be empty, even for a full strip.
private lemma norm_sum_strip {a b : ℤ} {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hm : MonotoneOn (deriv f) (Set.Icc (a : ℝ) b))
    (hgap : ∀ x ∈ Set.Icc (a : ℝ) b, ∀ y ∈ Set.Icc (a : ℝ) b, x ≤ y →
      δ ^ 2 * (y - x) ≤ deriv f y - deriv f x) (k : ℤ) :
    ‖∑ n ∈ Icc a b with ⌊deriv f (n : ℤ) + δ⌋ = k, E (f n)‖ ≤ 4 / δ + 3 := by
  let s := (Icc a b).filter fun n ↦ ⌊deriv f (n : ℤ) + δ⌋ = k
  let p (n : ℤ) := deriv f n < k + δ
  have mem (n : ℤ) : n ∈ s ↔ n ∈ Icc a b ∧
      (k : ℝ) ≤ deriv f n + δ ∧ deriv f n + δ < k + 1 := by
    simp only [s, mem_filter, Int.floor_eq_iff]
  have hcast {n : ℤ} (hn : n ∈ s) : (n : ℝ) ∈ Set.Icc (a : ℝ) b := by
    rw [Set.mem_Icc]
    exact_mod_cast mem_Icc.mp ((mem n).mp hn).1
  have hnear : ‖∑ n ∈ s with p n, E (f n)‖ ≤ 2 / δ + 1 := by
    let t := s.filter p
    change ‖∑ n ∈ t, E (f n)‖ ≤ _
    rcases t.eq_empty_or_nonempty with ht | ht
    · rw [ht, sum_empty, norm_zero]; positivity
    let l := t.min' ht
    let u := t.max' ht
    have hl : l ∈ s ∧ p l := mem_filter.mp (t.min'_mem ht)
    have hu : u ∈ s ∧ p u := mem_filter.mp (t.max'_mem ht)
    have hlu : l ≤ u := t.min'_le_max' ht
    have hlen : (u : ℝ) - l ≤ 2 / δ := by
      have h := hgap _ (hcast hl.1) _ (hcast hu.1) (by exact_mod_cast hlu)
      have hlo := ((mem l).mp hl.1).2.1
      have hup : deriv f u < k + δ := hu.2
      rw [le_div_iff₀ hδ]
      apply le_of_mul_le_mul_left _ hδ
      linarith
    have hsub : t ⊆ Icc l u := fun n hn ↦ mem_Icc.mpr ⟨t.min'_le n hn, t.le_max' n hn⟩
    calc
      _ ≤ ∑ _n ∈ t, (1 : ℝ) := norm_sum_le_of_le _ fun _ _ ↦ (norm_phase _).le
      _ = (#t : ℝ) := by simp
      _ ≤ (#(Icc l u) : ℝ) := by exact_mod_cast card_le_card hsub
      _ ≤ 2 / δ + 1 := by rw [card_Icc_real hlu]; linarith
  have hfar : ‖∑ n ∈ s with ¬p n, E (f n)‖ ≤ 2 / δ + 1 := by
    let t := s.filter fun n ↦ ¬p n
    change ‖∑ n ∈ t, E (f n)‖ ≤ _
    rcases t.eq_empty_or_nonempty with ht | ht
    · rw [ht, sum_empty, norm_zero]; positivity
    let l := t.min' ht
    let u := t.max' ht
    have hl : l ∈ s ∧ ¬p l := mem_filter.mp (t.min'_mem ht)
    have hu : u ∈ s ∧ ¬p u := mem_filter.mp (t.max'_mem ht)
    have hlo : k + δ ≤ deriv f l := le_of_not_gt hl.2
    have hup := ((mem u).mp hu.1).2.2
    have hsub := Set.Icc_subset_Icc (hcast hl.1).1 (hcast hu.1).2
    have heq : t = Icc l u := by
      refine Subset.antisymm (fun n hn ↦ mem_Icc.mpr ⟨t.min'_le n hn, t.le_max' n hn⟩) ?_
      intro n hn
      have hn' : (n : ℝ) ∈ Set.Icc (l : ℝ) u := by rw [Set.mem_Icc]; exact_mod_cast mem_Icc.mp hn
      have hn₁ := hm (hcast hl.1) (hsub hn') hn'.1
      have hn₂ := hm (hsub hn') (hcast hu.1) hn'.2
      refine mem_filter.mpr ⟨(mem n).mpr ⟨mem_Icc.mpr ?_, ?_, ?_⟩, ?_⟩
      · exact_mod_cast Set.mem_Icc.mp (hsub hn')
      · linarith
      · linarith
      · exact not_lt.mpr (hlo.trans hn₁)
    rw [heq]
    exact norm_sum_away (t.min'_le_max' ht) hδ hf (hm.mono hsub) hlo (by linarith)
  rw [← sum_filter_add_sum_filter_not s p]
  exact (norm_add_le _ _).trans ((add_le_add hnear hfar).trans (by
    rw [show 4 / δ = 2 / δ + 2 / δ by ring]
    linarith))

private lemma norm_sum_convex {a b : ℤ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {ρ : ℝ} (hρ : 0 < ρ)
    (hf'' : ∀ t ∈ Set.Icc (a : ℝ) b, ρ ≤ deriv (deriv f) t) :
    ‖∑ n ∈ Icc a b, E (f n)‖ ≤ (|deriv f b - deriv f a| + 2) * (4 / √ρ + 3) := by
  have hd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hgap := (convex_Icc (a : ℝ) (b : ℝ)).mul_sub_le_image_sub_of_le_deriv
    hd.continuous.continuousOn (hd.differentiable one_ne_zero).differentiableOn
    (fun t ht ↦ hf'' t (interior_subset ht))
  have hm : MonotoneOn (deriv f) (Set.Icc (a : ℝ) b) := by
    intro x hx y hy hxy
    exact sub_nonneg.mp ((mul_nonneg hρ.le (sub_nonneg.mpr hxy)).trans (hgap x hx y hy hxy))
  let g (n : ℤ) := ⌊deriv f n + √ρ⌋
  have hg : MonotoneOn g (Set.Icc a b) := by
    intro m h₁ n h₂ hmn
    apply Int.floor_mono
    exact add_le_add_left (hm (by rw [Set.mem_Icc]; exact_mod_cast Set.mem_Icc.mp h₁)
      (by rw [Set.mem_Icc]; exact_mod_cast Set.mem_Icc.mp h₂) (by exact_mod_cast hmn)) _
  have ha := Set.left_mem_Icc.mpr hab.le
  have hb := Set.right_mem_Icc.mpr hab.le
  have hmaps : ∀ n ∈ Icc a b, g n ∈ Icc (g a) (g b) := by
    intro n hn
    have hn' := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨hg ha hn' hn'.1, hg hn' hb hn'.2⟩
  have hcard : (#(Icc (g a) (g b)) : ℝ) ≤ |deriv f b - deriv f a| + 2 := by
    rw [card_Icc_real (hg ha hb hab.le)]
    dsimp [g]
    linarith [Int.floor_le (deriv f b + √ρ), Int.lt_floor_add_one (deriv f a + √ρ),
      le_abs_self (deriv f b - deriv f a)]
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc
    _ ≤ ∑ _k ∈ Icc (g a) (g b), (4 / √ρ + 3) := by
      refine norm_sum_le_of_le _ fun k _ ↦ norm_sum_strip (Real.sqrt_pos.mpr hρ)
        (hf.differentiable (by norm_num)) hm ?_ k
      rw [Real.sq_sqrt hρ.le]
      exact hgap
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

end

open scoped ComplexConjugate

/-- **Second-derivative test for exponential sums.** Let $a < b$ be integers, let $\rho > 0$,
and let $f : \mathbb{R} \to \mathbb{R}$ be twice continuously differentiable, with either
$f''(t) \ge \rho$ for every $t \in [a, b]$ or $f''(t) \le -\rho$ for every $t \in [a, b]$. Then
$$\Bigl|\sum_{n=a}^{b} e(f(n))\Bigr| \le \bigl(|f'(b) - f'(a)| + 2\bigr)
\Bigl(\frac{4}{\sqrt{\rho}} + 3\Bigr),$$
where $e(x) = e^{2\pi i x}$.

Here $f$ is $C^2$ on all of $\mathbb{R}$; every $C^2$ function on $[a, b]$ extends to one, so
this loses nothing.

Source: Anji Dong, Katerina Saettone, Kendra Song and Alexandru Zaharescu, *An Equidistribution
Result for Differences Associated with Square Pyramidal Numbers*, Journal of Integer Sequences 29
(2026), Article 26.5.5, Lemma 4 (`jis-2026-26.5.5-lem-4`) (not read; unverified), quoted there
from Kuipers and Niederreiter, *Uniform Distribution of Sequences*,
Thm. 2.7 (not read; unverified). -/
public theorem norm_sum_exp_two_pi_I_le_of_iteratedDeriv_two {a b : ℤ} (hab : a < b)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {ρ : ℝ} (hρ : 0 < ρ)
    (hf'' : (∀ t ∈ Set.Icc (a : ℝ) b, ρ ≤ deriv (deriv f) t) ∨
      (∀ t ∈ Set.Icc (a : ℝ) b, deriv (deriv f) t ≤ -ρ)) :
    ‖∑ n ∈ Finset.Icc a b, Complex.exp (2 * Real.pi * Complex.I * (f n : ℂ))‖ ≤
      (|deriv f b - deriv f a| + 2) * (4 / Real.sqrt ρ + 3) := by
  rcases hf'' with h | h
  · exact norm_sum_convex hab hf hρ h
  have he : deriv (-f) = -deriv f := funext fun _ ↦ deriv.neg
  have hh := norm_sum_convex (f := -f) hab hf.neg hρ (by
    intro t ht
    rw [he, deriv.neg]
    linarith [h t ht])
  rw [he, Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm] at hh
  rw [← Complex.norm_conj, map_sum]
  simpa only [← Complex.exp_conj, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Pi.neg_apply, Complex.ofReal_neg, mul_neg, neg_mul] using hh

end MetaMathlibExt
