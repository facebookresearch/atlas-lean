/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.FlatLittlewood.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Flat Littlewood polynomials: the odd sine kernel

Analytic facts behind the odd sine polynomial of Balister, Bollobás, Morris, Sahasrabudhe and
Tiba (*Flat Littlewood polynomials exist*, Ann. of Math. 192 (2020), Section 5).

* `oddKernel n φ = ∑_{k odd, k < 2n} 2 cos(kφ)`, with `oddKernel n φ * sin φ = sin (2nφ)`
  (cf. Observation 5.7) and its comparison with `2n · sinc (2nφ)`.
* `abs_integral_mul_sin_le`: integration by parts against `sin (2nx + c)` over a whole number of
  half periods (a form of Lemma 5.9).
* `integral_sinc_ge`: a lower bound for sine integrals over windows of length at least `2π`
  around the origin (cf. Lemma 5.8(a)).
* `sum_sub_le_of_antitoneOn`: telescoping over sorted disjoint intervals.
-/

@[expose] public section

namespace MathlibExt.Analysis.FlatLittlewood

open Real Finset

/-- **Sums over odd frequencies.** For every function $f$ from the natural numbers to an additive
commutative monoid, $\sum_{k \text{ odd},\, k < 2n} f(k) = \sum_{j < n} f(2j + 1)$. -/
theorem sum_oddRange {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ oddRange n, f k = ∑ j ∈ range n, f (2 * j + 1) := by
  have himg : oddRange n = (range n).image (fun j => 2 * j + 1) := by
    ext k
    simp only [oddRange, mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hk, j, rfl⟩
      exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by omega, j, rfl⟩
  rw [himg, sum_image]
  intro x _ y _ h
  simp only at h
  omega

/-- **Odd Dirichlet kernel.**
$D_n(\varphi) = \sum_{k \text{ odd},\, k < 2n} 2\cos(k\varphi) = 2\sum_{j<n} \cos((2j+1)\varphi)$.

Source: a form of the kernel $\sin(2n\varphi)/\sin\varphi$ of Balister et al., *Flat Littlewood
polynomials exist*, Ann. of Math. 192 (2020), Observation 5.7 and the proof of Lemma 5.6, which
equals $D_n(\varphi)$ wherever $\sin\varphi \ne 0$. -/
noncomputable def oddKernel (n : ℕ) (φ : ℝ) : ℝ := ∑ k ∈ oddRange n, 2 * cos (k * φ)

/-- **Product of odd sines (a form of Balister et al., Observation 5.7, written with the kernel
$D_n$).**
$4\sum_{k} \sin(k\theta_0)\sin(k\theta) = D_n(\theta - \theta_0) - D_n(\theta + \theta_0)$, the sum
over the odd $k < 2n$, where $D_n(\varphi) = 2\sum_{j < n} \cos((2j+1)\varphi)$. -/
theorem four_sum_sin_mul_sin (n : ℕ) (θ θ₀ : ℝ) :
    4 * ∑ k ∈ oddRange n, sin (k * θ₀) * sin (k * θ) =
      oddKernel n (θ - θ₀) - oddKernel n (θ + θ₀) := by
  unfold oddKernel
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [mul_sub, mul_add, cos_sub, cos_add]
  ring

/-- **Closed form of the odd kernel.** $D_n(\varphi)\sin\varphi = \sin(2n\varphi)$. -/
private theorem oddKernel_mul_sin (n : ℕ) (φ : ℝ) : oddKernel n φ * sin φ = sin (2 * n * φ) := by
  rw [oddKernel, sum_oddRange]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_mul, ih]
    push_cast
    have h1 : 2 * ((n : ℝ) + 1) * φ = (2 * n + 1) * φ + φ := by ring
    have h2 : 2 * (n : ℝ) * φ = (2 * n + 1) * φ - φ := by ring
    rw [h1, h2, sin_add, sin_sub]
    ring

/-- **Odd kernel at the origin.** $D_n(0) = 2n$. -/
private theorem oddKernel_zero (n : ℕ) : oddKernel n 0 = 2 * n := by
  rw [oddKernel, sum_oddRange]
  simp [mul_comm]

/-- **Continuity of the odd kernel.** The function $D_n$ is continuous on $\mathbb{R}$,
where $D_n(\varphi) = 2\sum_{j < n} \cos((2j+1)\varphi)$. -/
theorem continuous_oddKernel (n : ℕ) : Continuous (oddKernel n) := by
  unfold oddKernel
  fun_prop

private theorem inv_sin_sub_inv_mem {φ : ℝ} (h0 : 0 < φ) (h1 : φ ≤ π / 2) :
    0 ≤ (sin φ)⁻¹ - φ⁻¹ ∧ (sin φ)⁻¹ - φ⁻¹ ≤ 1 := by
  have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hle : sin φ ≤ φ := sin_le h0.le
  have hcube := sin_ge_sub_cube h0.le
  have hj := mul_le_sin h0.le h1
  have h2pi : 1 / 2 ≤ 2 / π := by
    rw [div_le_div_iff₀ (by norm_num) pi_pos]
    linarith [pi_le_four]
  have hhalf : φ / 2 ≤ sin φ := by nlinarith
  rw [inv_sub_inv hs.ne' h0.ne']
  have hden : 0 < sin φ * φ := mul_pos hs h0
  constructor
  · exact div_nonneg (by linarith) hden.le
  · rw [div_le_one hden]
    have hpi2 : φ ≤ 3 := by linarith [pi_le_four]
    nlinarith [mul_nonneg (sq_nonneg φ) (by linarith : (0 : ℝ) ≤ 3 - φ),
      mul_nonneg h0.le (by linarith : (0 : ℝ) ≤ sin φ - φ / 2)]

private theorem abs_inv_sin_sub_inv_le {φ : ℝ} (hφ : |φ| ≤ π / 2) :
    |(sin φ)⁻¹ - φ⁻¹| ≤ 1 := by
  rcases lt_trichotomy φ 0 with h | h | h
  · have h' := inv_sin_sub_inv_mem (neg_pos.mpr h) (by rw [abs_of_neg h] at hφ; exact hφ)
    rw [sin_neg, inv_neg, inv_neg, neg_sub_neg] at h'
    rw [abs_le]
    constructor <;> linarith [h'.1, h'.2]
  · simp [h]
  · have h' := inv_sin_sub_inv_mem h (by rw [abs_of_pos h] at hφ; exact hφ)
    rw [abs_le]
    constructor <;> linarith [h'.1, h'.2]

/-- **Odd kernel against the sine integral kernel (cf. Claim 2 in the proof of Balister et al.,
Lemma 5.6; this pointwise bound is derived here).** For $|\varphi| \le \pi/2$,
$|D_n(\varphi) - 2n\,\mathrm{sinc}(2n\varphi)| \le 1$, where
$D_n(\varphi) = 2\sum_{j < n} \cos((2j+1)\varphi)$ and $\mathrm{sinc}\,x = \sin x / x$ for
$x \ne 0$, $\mathrm{sinc}\,0 = 1$. -/
theorem abs_oddKernel_sub_sinc (n : ℕ) {φ : ℝ} (hφ : |φ| ≤ π / 2) :
    |oddKernel n φ - 2 * n * sinc (2 * n * φ)| ≤ 1 := by
  rcases eq_or_ne φ 0 with rfl | hφ0
  · simp [oddKernel_zero, sinc_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [oddKernel, oddRange]
  have hlt : |φ| < π := lt_of_le_of_lt hφ (by linarith [pi_pos])
  have hs : sin φ ≠ 0 := by
    rw [Ne, sin_eq_zero_iff_of_lt_of_lt (by linarith [neg_abs_le φ]) (by linarith [le_abs_self φ])]
    exact hφ0
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h2 : 2 * (n : ℝ) * φ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hn') hφ0
  have hK : oddKernel n φ = sin (2 * n * φ) / sin φ := by
    rw [eq_div_iff hs, oddKernel_mul_sin]
  have hS : 2 * (n : ℝ) * sinc (2 * n * φ) = sin (2 * n * φ) / φ := by
    rw [sinc_of_ne_zero h2]
    field_simp
  rw [hK, hS, div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, abs_mul]
  calc |sin (2 * n * φ)| * |(sin φ)⁻¹ - φ⁻¹| ≤ 1 * 1 :=
        mul_le_mul (abs_sin_le_one _) (abs_inv_sin_sub_inv_le hφ) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private theorem abs_inv_sin_sub_inv_sub_le {ψ : ℝ} (h0 : 0 < ψ) (h1 : ψ ≤ π / 2) :
    |(sin ψ)⁻¹ - ψ⁻¹ - (π - ψ)⁻¹| ≤ 1 := by
  have h := inv_sin_sub_inv_mem h0 h1
  have hp : 1 ≤ π - ψ := by linarith [pi_gt_three]
  have hi1 : (π - ψ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  have hi0 : 0 ≤ (π - ψ)⁻¹ := inv_nonneg.mpr (by linarith)
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- **Odd kernel against its two poles (cf. Claim 1 in the proof of Balister et al., Lemma 5.6; this
pointwise bound is derived here).** For $0 < \psi < \pi$,
$|D_n(\psi) - (\psi^{-1} + (\pi - \psi)^{-1})\sin(2n\psi)| \le 1$, where
$D_n(\varphi) = 2\sum_{j < n} \cos((2j+1)\varphi)$. -/
theorem abs_oddKernel_sub_inv (n : ℕ) {ψ : ℝ} (h0 : 0 < ψ) (h1 : ψ < π) :
    |oddKernel n ψ - (ψ⁻¹ + (π - ψ)⁻¹) * sin (2 * n * ψ)| ≤ 1 := by
  have hs : 0 < sin ψ := sin_pos_of_pos_of_lt_pi h0 h1
  have hK : oddKernel n ψ = sin (2 * n * ψ) / sin ψ := by
    rw [eq_div_iff hs.ne', oddKernel_mul_sin]
  have hr : |(sin ψ)⁻¹ - ψ⁻¹ - (π - ψ)⁻¹| ≤ 1 := by
    rcases le_or_gt ψ (π / 2) with h | h
    · exact abs_inv_sin_sub_inv_sub_le h0 h
    · have e : (sin ψ)⁻¹ - ψ⁻¹ - (π - ψ)⁻¹ =
          (sin (π - ψ))⁻¹ - (π - ψ)⁻¹ - (π - (π - ψ))⁻¹ := by
        rw [sin_pi_sub, sub_sub_cancel]
        ring
      rw [e]
      exact abs_inv_sin_sub_inv_sub_le (by linarith) (by linarith)
  have e2 : oddKernel n ψ - (ψ⁻¹ + (π - ψ)⁻¹) * sin (2 * n * ψ) =
      sin (2 * n * ψ) * ((sin ψ)⁻¹ - ψ⁻¹ - (π - ψ)⁻¹) := by
    rw [hK]
    ring
  rw [e2, abs_mul]
  calc |sin (2 * n * ψ)| * |(sin ψ)⁻¹ - ψ⁻¹ - (π - ψ)⁻¹| ≤ 1 * 1 :=
        mul_le_mul (abs_sin_le_one _) hr (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private theorem hasDerivAt_neg_cos_div (n : ℕ) (c x : ℝ) (hn : 0 < n) :
    HasDerivAt (fun x => -cos (2 * n * x + c) / (2 * n)) (sin (2 * n * x + c)) x := by
  have h1 : HasDerivAt (fun x => 2 * (n : ℝ) * x + c) (2 * n) x :=
    (((hasDerivAt_id' x).const_mul (2 * (n : ℝ))).add_const c).congr_deriv (mul_one _)
  have h2 := (h1.cos.neg).div_const (2 * (n : ℝ))
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  convert h2 using 1
  rw [neg_mul, neg_neg, mul_div_assoc, div_self (mul_ne_zero two_ne_zero hn'), mul_one]

/-- **Integration by parts against a fast sine (a form of Balister et al., Lemma 5.9, for a
continuously differentiable antitone $h$ and a phase $c$, derived here).** Let $n > 0$ and $m$ be
natural numbers, $c$ and $p$ real, and $q = p + m\pi/n$. If $h$ has a continuous derivative
$h' \le 0$ on $[p, q]$, then
$\left|\int_p^q h(x)\sin(2nx + c)\,dx\right| \le (h(p) - h(q))/n$. -/
theorem abs_integral_mul_sin_le {h h' : ℝ → ℝ} {p c : ℝ} {n m : ℕ} (hn : 0 < n)
    (hd : ∀ x ∈ Set.uIcc p (p + m * π / n), HasDerivAt h (h' x) x)
    (hc : ContinuousOn h' (Set.uIcc p (p + m * π / n)))
    (hneg : ∀ x ∈ Set.uIcc p (p + m * π / n), h' x ≤ 0) :
    |∫ x in p..(p + m * π / n), h x * sin (2 * n * x + c)| ≤
      (h p - h (p + m * π / n)) / n := by
  set q := p + m * π / n with hq
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpq : p ≤ q := by
    have : (0 : ℝ) ≤ m * π / n := by positivity
    linarith
  set v : ℝ → ℝ := fun x => -cos (2 * n * x + c) / (2 * n) with hvdef
  have hv : ∀ x, HasDerivAt v (sin (2 * n * x + c)) x := fun x =>
    hasDerivAt_neg_cos_div n c x hn
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd (fun x _ => hv x)
    hc.intervalIntegrable (by apply Continuous.intervalIntegrable; fun_prop)
  have hvq : v q = v p := by
    simp only [hvdef, hq]
    have e : 2 * (n : ℝ) * (p + m * π / n) + c = (2 * n * p + c) + m * (2 * π) := by
      field_simp
      ring
    rw [e, cos_add_nat_mul_two_pi]
  have hftc : ∫ x in p..q, h' x = h q - h p :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  have hmem : ∀ x ∈ Set.Icc p q, x ∈ Set.uIcc p q := fun x hx => by
    rw [Set.uIcc_of_le hpq]; exact hx
  have hint_le : ∫ x in p..q, h' x ≤ 0 := by
    have := intervalIntegral.integral_mono_on hpq hc.intervalIntegrable
      (by simp : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) MeasureTheory.volume p q)
      (fun x hx => hneg x (hmem x hx))
    simpa using this
  have hbound : |∫ x in p..q, h' x * v x| ≤ (h p - h q) / (2 * n) := by
    calc |∫ x in p..q, h' x * v x| ≤ ∫ x in p..q, |h' x * v x| :=
          intervalIntegral.abs_integral_le_integral_abs hpq
      _ ≤ ∫ x in p..q, -h' x / (2 * n) := by
          apply intervalIntegral.integral_mono_on hpq
          · exact ((hc.mul hvc.continuousOn).intervalIntegrable).abs
          · exact (hc.neg.div_const _).intervalIntegrable
          · intro x hx
            have h1 := hneg x (hmem x hx)
            rw [abs_mul, abs_of_nonpos h1, hvdef]
            simp only
            rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]
            calc -h' x * (|cos (2 * n * x + c)| / (2 * n)) =
                  (-h' x / (2 * n)) * |cos (2 * n * x + c)| := by ring
              _ ≤ (-h' x / (2 * n)) * 1 :=
                  mul_le_mul_of_nonneg_left (abs_cos_le_one _)
                    (div_nonneg (neg_nonneg.mpr h1) (by positivity))
              _ = -h' x / (2 * n) := mul_one _
      _ = (h p - h q) / (2 * n) := by
          rw [intervalIntegral.integral_div, intervalIntegral.integral_neg, hftc]
          ring
  have hvp : |v p| ≤ 1 / (2 * n) := by
    simp only [hvdef]
    rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]
    exact div_le_div_of_nonneg_right (abs_cos_le_one _) (by positivity)
  have hd0 : 0 ≤ h p - h q := by linarith
  rw [hibp, hvq]
  have e : h q * v p - h p * v p - ∫ x in p..q, h' x * v x =
      (h q - h p) * v p + -∫ x in p..q, h' x * v x := by ring
  rw [e]
  calc |(h q - h p) * v p + -∫ x in p..q, h' x * v x| ≤
        |(h q - h p) * v p| + |-∫ x in p..q, h' x * v x| := abs_add_le _ _
    _ = (h p - h q) * |v p| + |∫ x in p..q, h' x * v x| := by
        rw [abs_mul, abs_neg, abs_sub_comm, abs_of_nonneg hd0]
    _ ≤ (h p - h q) * (1 / (2 * n)) + (h p - h q) / (2 * n) :=
        add_le_add (mul_le_mul_of_nonneg_left hvp hd0) hbound
    _ = (h p - h q) / n := by
        field_simp
        ring

/-- **Integration by parts against a fast sine, increasing case.** Let $n > 0$ and $m$ be natural
numbers, $c$ and $p$ real, and $q = p + m\pi/n$. If $h$ has a continuous derivative $h' \ge 0$ on
$[p, q]$, then
$\left|\int_p^q h(x)\sin(2nx + c)\,dx\right| \le (h(q) - h(p))/n$. -/
theorem abs_integral_mul_sin_le' {h h' : ℝ → ℝ} {p c : ℝ} {n m : ℕ} (hn : 0 < n)
    (hd : ∀ x ∈ Set.uIcc p (p + m * π / n), HasDerivAt h (h' x) x)
    (hc : ContinuousOn h' (Set.uIcc p (p + m * π / n)))
    (hpos : ∀ x ∈ Set.uIcc p (p + m * π / n), 0 ≤ h' x) :
    |∫ x in p..(p + m * π / n), h x * sin (2 * n * x + c)| ≤
      (h (p + m * π / n) - h p) / n := by
  have H := abs_integral_mul_sin_le (h := fun x => -h x) (h' := fun x => -h' x) (c := c) hn
    (fun x hx => (hd x hx).neg) hc.neg (fun x hx => neg_nonpos.mpr (hpos x hx))
  simp only [neg_mul, intervalIntegral.integral_neg, abs_neg] at H
  refine H.trans (le_of_eq ?_)
  ring

/-- **Telescoping over sorted intervals.** Let $L \le U$ and let $g$ be antitone on $[L, U]$.
If $p_i \le q_i$ for every index $i$ and $q_i \le p_j$ for all indices $i < j$, then every set $S$
of indices with $L \le p_i$ and $q_i \le U$ for all $i \in S$ satisfies
$\sum_{i \in S} (g(p_i) - g(q_i)) \le g(L) - g(U)$. -/
theorem sum_sub_le_of_antitoneOn {N : ℕ} {g : ℝ → ℝ} {L U : ℝ} {p q : Fin N → ℝ}
    (hg : AntitoneOn g (Set.Icc L U)) (hpq : ∀ i, p i ≤ q i)
    (hsep : ∀ i j, i < j → q i ≤ p j) (S : Finset (Fin N))
    (hL : ∀ i ∈ S, L ≤ p i) (hU : ∀ i ∈ S, q i ≤ U) (hLU : L ≤ U) :
    ∑ i ∈ S, (g (p i) - g (q i)) ≤ g L - g U := by
  suffices H : ∀ u, L ≤ u → u ≤ U → (∀ i ∈ S, L ≤ p i) → (∀ i ∈ S, q i ≤ u) →
      ∑ i ∈ S, (g (p i) - g (q i)) ≤ g L - g u from H U hLU le_rfl hL hU
  clear hL hU
  induction S using Finset.induction_on_max with
  | empty =>
    intro u hLu huU _ _
    simp only [sum_empty, sub_nonneg]
    exact hg ⟨le_rfl, hLu.trans huU⟩ ⟨hLu, huU⟩ hLu
  | insert a s ha ih =>
    intro u hLu huU hL hU
    rw [sum_insert (fun h => lt_irrefl a (ha a h))]
    have hLa : L ≤ p a := hL a (mem_insert_self a s)
    have hau : q a ≤ u := hU a (mem_insert_self a s)
    have hpa : p a ≤ U := (hpq a).trans (hau.trans huU)
    have hs := ih (p a) hLa hpa (fun i hi => hL i (mem_insert_of_mem hi))
      (fun i hi => hsep i a (ha i hi))
    have hqa : g u ≤ g (q a) := hg ⟨hLa.trans (hpq a), hau.trans huU⟩ ⟨hLu, huU⟩ hau
    linarith

private theorem sinc_nonneg_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π) : 0 ≤ sinc x := by
  rcases eq_or_lt_of_le h0 with rfl | h
  · simp [sinc_zero]
  · rw [sinc_of_ne_zero h.ne']
    exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi h0 h1) h0

private theorem integral_sinc_zero_pi_ge : 1.4 ≤ ∫ x in (0 : ℝ)..π, sinc x := by
  have hmono : ∫ x in (0 : ℝ)..π, (1 - x ^ 2 / 6) ≤ ∫ x in (0 : ℝ)..π, sinc x := by
    apply intervalIntegral.integral_mono_on pi_pos.le
    · apply Continuous.intervalIntegrable; fun_prop
    · exact continuous_sinc.intervalIntegrable _ _
    · intro x hx
      rcases eq_or_lt_of_le hx.1 with h | h
      · rw [← h]; simp [sinc_zero]
      · rw [sinc_of_ne_zero h.ne', le_div_iff₀ h]
        nlinarith [sin_ge_sub_cube h.le]
  have hval : ∫ x in (0 : ℝ)..π, (1 - x ^ 2 / 6) = π - π ^ 3 / 18 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_div,
      integral_pow, intervalIntegral.integral_const, smul_eq_mul]
    push_cast
    ring
  have h1 := pi_gt_d2
  have h2 := pi_lt_d2
  have h3 : π * π * π < 3.15 * 3.15 * 3.15 := by
    have : π * π < 3.15 * 3.15 := by nlinarith
    nlinarith
  have h4 : π ^ 3 = π * π * π := by ring
  rw [hval] at hmono
  nlinarith

private theorem integral_sin_div_ge {t : ℝ} (ht : π ≤ t) :
    -(2 / π) ≤ ∫ x in π..t, x⁻¹ * sin x := by
  have hpi := pi_pos
  have hmem : ∀ x ∈ Set.uIcc π t, 0 < x := fun x hx => by
    rw [Set.uIcc_of_le ht] at hx; linarith [hx.1]
  have hu : ∀ x ∈ Set.uIcc π t, HasDerivAt (fun y => y⁻¹) (-(x ^ 2)⁻¹) x :=
    fun x hx => hasDerivAt_inv (hmem x hx).ne'
  have hv : ∀ x ∈ Set.uIcc π t, HasDerivAt (fun y => -cos y) (sin x) x :=
    fun x _ => (hasDerivAt_cos x).neg.congr_deriv (neg_neg _)
  have hcont : ContinuousOn (fun x : ℝ => -(x ^ 2)⁻¹) (Set.uIcc π t) := by
    apply ContinuousOn.neg
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    exact pow_ne_zero 2 (hmem x hx).ne'
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hcont.intervalIntegrable
    (continuous_sin.intervalIntegrable _ _)
  rw [hibp]
  have hcont2 : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.uIcc π t) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    exact pow_ne_zero 2 (hmem x hx).ne'
  have hle : ∫ x in π..t, -(x ^ 2)⁻¹ * -cos x ≤ ∫ x in π..t, (x ^ 2)⁻¹ := by
    apply intervalIntegral.integral_mono_on ht
    · exact (hcont.mul (continuous_cos.neg.continuousOn)).intervalIntegrable
    · exact hcont2.intervalIntegrable
    · intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      have : 0 < (x ^ 2)⁻¹ := by positivity
      have hc := cos_le_one x
      nlinarith
  have hval : ∫ x in π..t, (x ^ 2)⁻¹ = π⁻¹ - t⁻¹ := by
    have hd : ∀ x ∈ Set.uIcc π t, HasDerivAt (fun y => -y⁻¹) ((x ^ 2)⁻¹) x :=
      fun x hx => (hasDerivAt_inv (hmem x hx).ne').neg.congr_deriv (neg_neg _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont2.intervalIntegrable]
    ring
  have ht0 : 0 < t := by linarith
  have hct : -cos t * t⁻¹ ≥ -t⁻¹ := by
    have := cos_le_one t
    have : 0 < t⁻¹ := inv_pos.mpr ht0
    nlinarith
  rw [cos_pi]
  have e2 : 2 / π = π⁻¹ + π⁻¹ := by ring
  rw [e2]
  linarith

private theorem integral_sinc_ge_of_pi_le {t : ℝ} (ht : π ≤ t) :
    3 / 4 ≤ ∫ x in (0 : ℝ)..t, sinc x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π)
    (continuous_sinc.intervalIntegrable _ _) (continuous_sinc.intervalIntegrable _ _)]
  have h1 := integral_sinc_zero_pi_ge
  have h2 : ∫ x in π..t, sinc x = ∫ x in π..t, x⁻¹ * sin x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le ht] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1, pi_pos]
    simp only
    rw [sinc_of_ne_zero hx0, div_eq_inv_mul]
  have h3 := integral_sin_div_ge ht
  have h4 : 2 / π < 0.64 := by
    rw [div_lt_iff₀ pi_pos]
    linarith [pi_gt_d2]
  rw [h2]
  linarith

private theorem integral_sinc_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ∫ x in (0 : ℝ)..t, sinc x := by
  rcases le_or_gt t π with h | h
  · exact intervalIntegral.integral_nonneg ht fun x hx => sinc_nonneg_of_mem hx.1 (hx.2.trans h)
  · linarith [integral_sinc_ge_of_pi_le h.le]

/-- **Sine integral over a long window (cf. Balister et al., Lemma 5.8(a); the weaker lower bound
$3/4$ is derived here).** If $u, v \ge 0$ and $u + v \ge 2\pi$, then
$\int_{-v}^{u} \mathrm{sinc}\,x\,dx \ge 3/4$, where $\mathrm{sinc}\,x = \sin x / x$ for
$x \ne 0$ and $\mathrm{sinc}\,0 = 1$. -/
theorem integral_sinc_ge {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 2 * π ≤ u + v) :
    3 / 4 ≤ ∫ x in -v..u, sinc x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (continuous_sinc.intervalIntegrable _ _) (continuous_sinc.intervalIntegrable _ _)]
  have hneg : ∫ x in -v..0, sinc x = ∫ x in (0 : ℝ)..v, sinc x := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := v) sinc
    simp only [sinc_neg, neg_zero] at this
    exact this.symm
  rw [hneg]
  rcases le_or_gt π u with h | h
  · linarith [integral_sinc_ge_of_pi_le h, integral_sinc_nonneg hv]
  · have : π ≤ v := by linarith
    linarith [integral_sinc_ge_of_pi_le this, integral_sinc_nonneg hu]

end MathlibExt.Analysis.FlatLittlewood
