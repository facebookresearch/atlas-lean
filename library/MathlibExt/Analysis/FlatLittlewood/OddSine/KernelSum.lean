/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.FlatLittlewood.SineKernel
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Flat Littlewood polynomials: the kernel sum of a bad family

For a bad family of intervals $I_i$ and signs $\alpha_i$, the kernel sum
$G(\theta_0) = \sum_i \alpha_i \int_{I_i}
(D_n(\theta - \theta_0) - D_n(\theta + \theta_0))\,d\theta$ is, up to the factor $K\sqrt n$,
the sine polynomial $\hat s_\alpha$ of Balister, Bollobás, Morris, Sahasrabudhe and Tiba
(*Flat Littlewood polynomials exist*, Ann. of Math. 192 (2020), Section 5). This file proves
a weaker form of their Lemma 5.6, with explicit constants: $|G| \le 80$ for every real
$\theta_0$, and $|G| \ge 1/20$ on the family, when the family has at most $n/1000$ intervals. The
upper bound on $[0, \pi/2]$ is the special case; it extends to all
$\theta_0$ by the symmetries $G(-x) = -G(x)$, $G(\pi - x) = G(x)$ and $G(x + 2\pi) = G(x)$.
-/

@[expose] public section

namespace MathlibExt.Analysis.FlatLittlewood

open Real Finset

variable {n : ℕ}

/-- **Kernel sum of a signed bad family.** For a bad family of intervals
$I_i = [a_i\pi/n, b_i\pi/n]$, $i < N$ (natural numbers $100 \le a_i < b_i \le a_i + 6$ with
$2b_i + 200 \le n$ and $b_i + 1 \le a_j$ for $i < j$), real weights $\alpha_i$ and real $\theta_0$,

$$G(\theta_0) = \sum_i \alpha_i \int_{I_i}
(D_n(\theta - \theta_0) - D_n(\theta + \theta_0))\,d\theta,$$

where $D_n(\varphi) = 2\sum_{j < n} \cos((2j+1)\varphi)$.

Source: a form of the renormalized sum $\tilde s_\alpha(\theta_0)$ in the proof of Balister et al.,
*Flat Littlewood polynomials exist*, Ann. of Math. 192 (2020), Lemma 5.6, equation (14), written
with the kernel $D_n$ of Observation 5.7 and with real weights $\alpha_i$ in place of signs. -/
noncomputable def kernelSum (F : BadFamily n) (α : Fin F.N → ℝ) (θ₀ : ℝ) : ℝ :=
  ∑ i, α i * ∫ θ in ((F.a i : ℝ) * π / n)..((F.b i : ℝ) * π / n),
    (oddKernel n (θ - θ₀) - oddKernel n (θ + θ₀))

private noncomputable def lo (F : BadFamily n) (i : Fin F.N) : ℝ := (F.a i : ℝ) * π / n

private noncomputable def hi (F : BadFamily n) (i : Fin F.N) : ℝ := (F.b i : ℝ) * π / n

private theorem facts (F : BadFamily n) (i : Fin F.N) :
    0 < n ∧ 0 < π / n ∧ (n : ℝ) * (π / n) = π ∧ 100 * (π / n) ≤ lo F i ∧
      hi F i + 100 * (π / n) ≤ π / 2 ∧ lo F i + π / n ≤ hi F i ∧
      hi F i ≤ lo F i + 6 * (π / n) := by
  have hn : 0 < n := by have := F.le_half i; omega
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hη : 0 < π / n := div_pos pi_pos hn'
  have hnη : (n : ℝ) * (π / n) = π := mul_div_cancel₀ π hn'.ne'
  have ha : (100 : ℝ) ≤ F.a i := by exact_mod_cast F.hundred_le i
  have hab : (F.a i : ℝ) + 1 ≤ F.b i := by exact_mod_cast Nat.succ_le_of_lt (F.a_lt_b i)
  have hb6 : (F.b i : ℝ) ≤ F.a i + 6 := by exact_mod_cast F.b_le i
  have hhalf : 2 * (F.b i : ℝ) + 200 ≤ n := by exact_mod_cast F.le_half i
  have elo : lo F i = F.a i * (π / n) := by rw [lo, mul_div_assoc]
  have ehi : hi F i = F.b i * (π / n) := by rw [hi, mul_div_assoc]
  rw [elo, ehi]
  refine ⟨hn, hη, hnη, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right ha hη.le; linarith
  · have := mul_le_mul_of_nonneg_right hhalf hη.le; linarith
  · have := mul_le_mul_of_nonneg_right hab hη.le; linarith
  · have := mul_le_mul_of_nonneg_right hb6 hη.le; linarith

private theorem hi_add_le_lo (F : BadFamily n) {i j : Fin F.N} (h : i < j) :
    hi F i + π / n ≤ lo F j := by
  have hη : 0 ≤ π / n := div_nonneg pi_pos.le (Nat.cast_nonneg n)
  have hs : (F.b i : ℝ) + 1 ≤ F.a j := by exact_mod_cast F.sep i j h
  rw [hi, lo, mul_div_assoc, mul_div_assoc]
  have := mul_le_mul_of_nonneg_right hs hη
  linarith

private theorem lo_le_hi (F : BadFamily n) (i : Fin F.N) : lo F i ≤ hi F i := by
  linarith [(facts F i).2.2.2.2.2.1, (facts F i).2.1]

private theorem hi_le_lo (F : BadFamily n) {i j : Fin F.N} (h : i < j) : hi F i ≤ lo F j := by
  linarith [hi_add_le_lo F h, (facts F i).2.1]

private theorem hi_eq_add (F : BadFamily n) (i : Fin F.N) :
    hi F i = lo F i + ((F.b i - F.a i : ℕ) : ℝ) * π / n := by
  rw [lo, hi, Nat.cast_sub (F.a_lt_b i).le]
  ring

private theorem mem_of_uIcc {F : BadFamily n} {i : Fin F.N} {x : ℝ}
    (hx : x ∈ Set.uIcc (lo F i) (lo F i + ((F.b i - F.a i : ℕ) : ℝ) * π / n)) :
    lo F i ≤ x ∧ x ≤ hi F i := by
  rw [← hi_eq_add, Set.uIcc_of_le (lo_le_hi F i)] at hx
  exact hx

private theorem inv_div_eq (hnη : (n : ℝ) * (π / n) = π) (k : ℝ) :
    (k * (π / n))⁻¹ / n = (k * π)⁻¹ := by
  rw [div_eq_mul_inv, ← mul_inv, show k * (π / n) * n = k * (n * (π / n)) by ring, hnη]

/-- The integral of `2n sinc (2n(x - θ₀))` over an interval of the family. -/
private noncomputable def sincInt (F : BadFamily n) (θ₀ : ℝ) (i : Fin F.N) : ℝ :=
  ∫ x in lo F i..hi F i, 2 * n * sinc (2 * n * x - 2 * n * θ₀)

/-- The integral of $(x + \theta_0)^{-1} \sin(2nx + 2n\theta_0)$ over an interval of the family. -/
private noncomputable def poleInt (F : BadFamily n) (θ₀ : ℝ) (i : Fin F.N) : ℝ :=
  ∫ x in lo F i..hi F i, (x + θ₀)⁻¹ * sin (2 * n * x + 2 * n * θ₀)

/-- The integral of $(\pi - x - \theta_0)^{-1} \sin(2nx + 2n\theta_0)$ over an interval of the
family. -/
private noncomputable def reflInt (F : BadFamily n) (θ₀ : ℝ) (i : Fin F.N) : ℝ :=
  ∫ x in lo F i..hi F i, (π - x - θ₀)⁻¹ * sin (2 * n * x + 2 * n * θ₀)

/-- The integral of $D_n(x - \theta_0) - D_n(x + \theta_0)$ over an interval of the family. -/
private noncomputable def kernelInt (F : BadFamily n) (θ₀ : ℝ) (i : Fin F.N) : ℝ :=
  ∫ x in lo F i..hi F i, (oddKernel n (x - θ₀) - oddKernel n (x + θ₀))

private theorem abs_sincInt_le_of_far (F : BadFamily n) (i : Fin F.N) {θ₀ : ℝ}
    (hfar : ∀ x, lo F i ≤ x → x ≤ hi F i → x ≠ θ₀) :
    |sincInt F θ₀ i| ≤ ((lo F i - θ₀)⁻¹ - (hi F i - θ₀)⁻¹) / n := by
  obtain ⟨hn, hη, hnη, -, -, hlh, -⟩ := facts F i
  have hn0 : (2 : ℝ) * n ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  have hcongr : sincInt F θ₀ i =
      ∫ x in lo F i..hi F i, (x - θ₀)⁻¹ * sin (2 * n * x + -(2 * n * θ₀)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (lo_le_hi F i)] at hx
    have hx0 : x - θ₀ ≠ 0 := sub_ne_zero.mpr (hfar x hx.1 hx.2)
    have hy : 2 * (n : ℝ) * x - 2 * n * θ₀ ≠ 0 := by
      rw [← mul_sub]; exact mul_ne_zero hn0 hx0
    simp only
    rw [sinc_of_ne_zero hy, ← sub_eq_add_neg, ← mul_sub]
    field_simp
  rw [hcongr, hi_eq_add]
  have hmem : ∀ x ∈ Set.uIcc (lo F i) (lo F i + ((F.b i - F.a i : ℕ) : ℝ) * π / n),
      x - θ₀ ≠ 0 :=
    fun x hx => sub_ne_zero.mpr (hfar x (mem_of_uIcc hx).1 (mem_of_uIcc hx).2)
  exact abs_integral_mul_sin_le (h := fun x => (x - θ₀)⁻¹)
    (h' := fun x => -1 / (x - θ₀) ^ 2) hn
    (fun x hx => ((hasDerivAt_id' x).sub_const θ₀).inv (hmem x hx))
    (ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => pow_ne_zero 2 (hmem x hx))
    (fun x _ => by rw [neg_div]; exact neg_nonpos.mpr (by positivity))

private theorem abs_poleInt_le (F : BadFamily n) (i : Fin F.N) {θ₀ : ℝ}
    (h0 : ∀ x, lo F i ≤ x → x ≤ hi F i → x + θ₀ ≠ 0) :
    |poleInt F θ₀ i| ≤ ((lo F i + θ₀)⁻¹ - (hi F i + θ₀)⁻¹) / n := by
  obtain ⟨hn, -, -, -, -, -, -⟩ := facts F i
  rw [poleInt, hi_eq_add]
  have hmem : ∀ x ∈ Set.uIcc (lo F i) (lo F i + ((F.b i - F.a i : ℕ) : ℝ) * π / n),
      x + θ₀ ≠ 0 := fun x hx => h0 x (mem_of_uIcc hx).1 (mem_of_uIcc hx).2
  exact abs_integral_mul_sin_le (h := fun x => (x + θ₀)⁻¹)
    (h' := fun x => -1 / (x + θ₀) ^ 2) hn
    (fun x hx => ((hasDerivAt_id' x).add_const θ₀).inv (hmem x hx))
    (ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => pow_ne_zero 2 (hmem x hx))
    (fun x _ => by rw [neg_div]; exact neg_nonpos.mpr (by positivity))

private theorem abs_reflInt_le (F : BadFamily n) (i : Fin F.N) {θ₀ : ℝ}
    (h1 : ∀ x, lo F i ≤ x → x ≤ hi F i → π - x - θ₀ ≠ 0) :
    |reflInt F θ₀ i| ≤ ((π - hi F i - θ₀)⁻¹ - (π - lo F i - θ₀)⁻¹) / n := by
  obtain ⟨hn, -, -, -, -, -, -⟩ := facts F i
  rw [reflInt, hi_eq_add]
  have hmem : ∀ x ∈ Set.uIcc (lo F i) (lo F i + ((F.b i - F.a i : ℕ) : ℝ) * π / n),
      π - x - θ₀ ≠ 0 := fun x hx => h1 x (mem_of_uIcc hx).1 (mem_of_uIcc hx).2
  exact abs_integral_mul_sin_le' (h := fun x => (π - x - θ₀)⁻¹)
    (h' := fun x => -(-1) / (π - x - θ₀) ^ 2) hn
    (fun x hx => (((hasDerivAt_id' x).const_sub π).sub_const θ₀).inv (hmem x hx))
    (ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => pow_ne_zero 2 (hmem x hx))
    (fun x _ => by rw [neg_neg]; positivity)

private theorem abs_sincInt_le (F : BadFamily n) (i : Fin F.N) (θ₀ : ℝ) :
    |sincInt F θ₀ i| ≤ 12 * π := by
  obtain ⟨hn, hη, hnη, -, -, hlh, h6⟩ := facts F i
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := lo F i) (b := hi F i)
    (f := fun x => 2 * (n : ℝ) * sinc (2 * n * x - 2 * n * θ₀)) (C := 2 * n) (fun x _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n)]
      calc 2 * (n : ℝ) * |sinc (2 * n * x - 2 * n * θ₀)| ≤ 2 * n * 1 :=
            mul_le_mul_of_nonneg_left (abs_sinc_le_one _) (by positivity)
        _ = 2 * n := mul_one _)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ hi F i - lo F i)] at hb
  have h2 : 2 * (n : ℝ) * (hi F i - lo F i) ≤ 2 * n * (6 * (π / n)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [sincInt]
  linarith

private theorem sincInt_ge (F : BadFamily n) (i : Fin F.N) {θ₀ : ℝ} (hlo : lo F i ≤ θ₀)
    (hhi : θ₀ ≤ hi F i) : 3 / 4 ≤ sincInt F θ₀ i := by
  obtain ⟨hn, hη, hnη, -, -, hlh, -⟩ := facts F i
  have hn0 : (2 : ℝ) * n ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  rw [sincInt, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_sub (f := sinc) hn0, smul_eq_mul,
    mul_inv_cancel_left₀ hn0]
  have hu : 0 ≤ 2 * (n : ℝ) * hi F i - 2 * n * θ₀ := by
    rw [← mul_sub]; exact mul_nonneg (by positivity) (by linarith)
  have hv : 0 ≤ 2 * (n : ℝ) * θ₀ - 2 * n * lo F i := by
    rw [← mul_sub]; exact mul_nonneg (by positivity) (by linarith)
  have huv : 2 * π ≤ (2 * (n : ℝ) * hi F i - 2 * n * θ₀) + (2 * n * θ₀ - 2 * n * lo F i) := by
    have := mul_le_mul_of_nonneg_left (by linarith : π / n ≤ hi F i - lo F i)
      (by positivity : (0 : ℝ) ≤ 2 * n)
    linarith
  have := integral_sinc_ge hu hv huv
  rwa [neg_sub] at this

private theorem abs_kernelInt_sub_sincInt_le (F : BadFamily n) (i : Fin F.N) {θ₀ : ℝ} (h0 : 0 ≤ θ₀)
    (h1 : θ₀ ≤ π / 2) :
    |kernelInt F θ₀ i - sincInt F θ₀ i| ≤
      2 * (hi F i - lo F i) + |poleInt F θ₀ i| + |reflInt F θ₀ i| := by
  obtain ⟨hn, hη, hnη, hlo, hhi, hlh, -⟩ := facts F i
  have hmem : ∀ x ∈ Set.uIcc (lo F i) (hi F i), lo F i ≤ x ∧ x ≤ hi F i := fun x hx => by
    rw [Set.uIcc_of_le (lo_le_hi F i)] at hx; exact hx
  have hK : IntervalIntegrable (fun x => oddKernel n (x - θ₀) - oddKernel n (x + θ₀))
      MeasureTheory.volume (lo F i) (hi F i) := by
    apply Continuous.intervalIntegrable
    exact ((continuous_oddKernel n).comp (continuous_id.sub continuous_const)).sub
      ((continuous_oddKernel n).comp (continuous_id.add continuous_const))
  have hM : IntervalIntegrable (fun x => 2 * (n : ℝ) * sinc (2 * n * x - 2 * n * θ₀))
      MeasureTheory.volume (lo F i) (hi F i) := by
    apply Continuous.intervalIntegrable
    exact continuous_const.mul (continuous_sinc.comp (by fun_prop))
  have hP : IntervalIntegrable (fun x => (x + θ₀)⁻¹ * sin (2 * n * x + 2 * n * θ₀))
      MeasureTheory.volume (lo F i) (hi F i) := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_) (by fun_prop)
    exact (by linarith [(hmem x hx).1] : 0 < x + θ₀).ne'
  have hQ : IntervalIntegrable (fun x => (π - x - θ₀)⁻¹ * sin (2 * n * x + 2 * n * θ₀))
      MeasureTheory.volume (lo F i) (hi F i) := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_) (by fun_prop)
    exact (by linarith [(hmem x hx).2] : 0 < π - x - θ₀).ne'
  have hsplit : ∫ x in lo F i..hi F i,
      ((oddKernel n (x - θ₀) - oddKernel n (x + θ₀)) -
        2 * (n : ℝ) * sinc (2 * n * x - 2 * n * θ₀) +
        (x + θ₀)⁻¹ * sin (2 * n * x + 2 * n * θ₀) +
        (π - x - θ₀)⁻¹ * sin (2 * n * x + 2 * n * θ₀)) =
      kernelInt F θ₀ i - sincInt F θ₀ i + poleInt F θ₀ i + reflInt F θ₀ i := by
    rw [intervalIntegral.integral_add ((hK.sub hM).add hP) hQ,
      intervalIntegral.integral_add (hK.sub hM) hP, intervalIntegral.integral_sub hK hM]
    rfl
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := lo F i) (b := hi F i)
    (C := 2) (f := fun x => (oddKernel n (x - θ₀) - oddKernel n (x + θ₀)) -
        2 * (n : ℝ) * sinc (2 * n * x - 2 * n * θ₀) +
        (x + θ₀)⁻¹ * sin (2 * n * x + 2 * n * θ₀) +
        (π - x - θ₀)⁻¹ * sin (2 * n * x + 2 * n * θ₀)) (fun x hx => by
      rw [Set.uIoc_of_le (lo_le_hi F i)] at hx
      have hx1 : lo F i < x := hx.1
      have hx2 : x ≤ hi F i := hx.2
      have hA := abs_oddKernel_sub_sinc n (φ := x - θ₀)
        (by rw [abs_le]; constructor <;> linarith)
      have hB := abs_oddKernel_sub_inv n (ψ := x + θ₀) (by linarith) (by linarith)
      rw [mul_sub] at hA
      rw [mul_add, sub_add_eq_sub_sub, add_mul] at hB
      obtain ⟨a1, a2⟩ := abs_le.mp hA
      obtain ⟨b1, b2⟩ := abs_le.mp hB
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith)
  rw [hsplit, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ hi F i - lo F i)] at hbound
  obtain ⟨c1, c2⟩ := abs_le.mp hbound
  rw [abs_le]
  constructor <;> linarith [le_abs_self (poleInt F θ₀ i), neg_abs_le (poleInt F θ₀ i),
    le_abs_self (reflInt F θ₀ i), neg_abs_le (reflInt F θ₀ i)]

private theorem sum_len_le (F : BadFamily n) (hN : (F.N : ℝ) ≤ n / 1000) :
    ∑ i, (hi F i - lo F i) ≤ 6 * π / 1000 := by
  rcases isEmpty_or_nonempty (Fin F.N) with hE | ⟨⟨i₀⟩⟩
  · rw [univ_eq_empty, sum_empty]; positivity
  obtain ⟨hn, hη, hnη, -, -, -, -⟩ := facts F i₀
  calc ∑ i, (hi F i - lo F i) ≤ ∑ _i : Fin F.N, 6 * (π / n) :=
        sum_le_sum fun i _ => by linarith [(facts F i).2.2.2.2.2.2]
    _ = F.N * (6 * (π / n)) := by simp
    _ ≤ (n / 1000) * (6 * (π / n)) := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = 6 * π / 1000 := by
        rw [show (n : ℝ) / 1000 * (6 * (π / n)) = 6 / 1000 * (n * (π / n)) by ring, hnη]
        ring

private theorem sum_abs_poleInt_le (F : BadFamily n) {θ₀ : ℝ} (h0 : 0 ≤ θ₀) :
    ∑ i, |poleInt F θ₀ i| ≤ 1 / (100 * π) := by
  rcases isEmpty_or_nonempty (Fin F.N) with hE | ⟨⟨i₀⟩⟩
  · rw [univ_eq_empty, sum_empty]; positivity
  obtain ⟨hn, hη, hnη, hlo₀, hhi₀, hlh₀, -⟩ := facts F i₀
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have htele : ∑ i, ((lo F i + θ₀)⁻¹ - (hi F i + θ₀)⁻¹) ≤
      (100 * (π / n) + θ₀)⁻¹ - (π / 2 + θ₀)⁻¹ :=
    sum_sub_le_of_antitoneOn (g := fun x => (x + θ₀)⁻¹) (L := 100 * (π / n)) (U := π / 2)
      (p := lo F) (q := hi F)
      (by
        intro a ha b hb hab
        change (b + θ₀)⁻¹ ≤ (a + θ₀)⁻¹
        exact inv_anti₀ (by linarith [ha.1]) (by linarith))
      (lo_le_hi F) (fun i j h => hi_le_lo F h) univ (fun i _ => (facts F i).2.2.2.1)
      (fun i _ => by linarith [(facts F i).2.2.2.2.1, (facts F i).2.1]) (by linarith)
  calc ∑ i, |poleInt F θ₀ i| ≤ ∑ i, ((lo F i + θ₀)⁻¹ - (hi F i + θ₀)⁻¹) / n :=
        sum_le_sum fun i _ => abs_poleInt_le F i fun x hx _ =>
          (by linarith [(facts F i).2.2.2.1, (facts F i).2.1] : 0 < x + θ₀).ne'
    _ = (∑ i, ((lo F i + θ₀)⁻¹ - (hi F i + θ₀)⁻¹)) / n := (sum_div _ _ _).symm
    _ ≤ ((100 * (π / n) + θ₀)⁻¹ - (π / 2 + θ₀)⁻¹) / n :=
        div_le_div_of_nonneg_right htele hn'.le
    _ ≤ (100 * (π / n))⁻¹ / n := by
        apply div_le_div_of_nonneg_right _ hn'.le
        have : 0 ≤ (π / 2 + θ₀)⁻¹ := inv_nonneg.mpr (by linarith [pi_pos])
        have : (100 * (π / n) + θ₀)⁻¹ ≤ (100 * (π / n))⁻¹ :=
          inv_anti₀ (by positivity) (by linarith)
        linarith
    _ = 1 / (100 * π) := by rw [inv_div_eq hnη, one_div]

private theorem sum_abs_reflInt_le (F : BadFamily n) {θ₀ : ℝ} (h1 : θ₀ ≤ π / 2) :
    ∑ i, |reflInt F θ₀ i| ≤ 1 / (100 * π) := by
  rcases isEmpty_or_nonempty (Fin F.N) with hE | ⟨⟨i₀⟩⟩
  · rw [univ_eq_empty, sum_empty]; positivity
  obtain ⟨hn, hη, hnη, hlo₀, hhi₀, hlh₀, -⟩ := facts F i₀
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have htele : ∑ i, (-(π - lo F i - θ₀)⁻¹ - -(π - hi F i - θ₀)⁻¹) ≤
      -(π - 0 - θ₀)⁻¹ - -(π - (π / 2 - 100 * (π / n)) - θ₀)⁻¹ :=
    sum_sub_le_of_antitoneOn (g := fun x => -(π - x - θ₀)⁻¹) (L := 0)
      (U := π / 2 - 100 * (π / n)) (p := lo F) (q := hi F)
      (by
        intro a ha b hb hab
        change -(π - b - θ₀)⁻¹ ≤ -(π - a - θ₀)⁻¹
        exact neg_le_neg (inv_anti₀ (by linarith [hb.2]) (by linarith)))
      (lo_le_hi F) (fun i j h => hi_le_lo F h) univ
      (fun i _ => by linarith [(facts F i).2.2.2.1, (facts F i).2.1])
      (fun i _ => by linarith [(facts F i).2.2.2.2.1]) (by linarith)
  have e : ∑ i, ((π - hi F i - θ₀)⁻¹ - (π - lo F i - θ₀)⁻¹) =
      ∑ i, (-(π - lo F i - θ₀)⁻¹ - -(π - hi F i - θ₀)⁻¹) :=
    sum_congr rfl fun i _ => by ring
  calc ∑ i, |reflInt F θ₀ i| ≤ ∑ i, ((π - hi F i - θ₀)⁻¹ - (π - lo F i - θ₀)⁻¹) / n :=
        sum_le_sum fun i _ => abs_reflInt_le F i fun x _ hx =>
          (by linarith [(facts F i).2.2.2.2.1, (facts F i).2.1] : 0 < π - x - θ₀).ne'
    _ = (∑ i, ((π - hi F i - θ₀)⁻¹ - (π - lo F i - θ₀)⁻¹)) / n := (sum_div _ _ _).symm
    _ ≤ ((π - (π / 2 - 100 * (π / n)) - θ₀)⁻¹ - (π - 0 - θ₀)⁻¹) / n := by
        apply div_le_div_of_nonneg_right _ hn'.le
        rw [e]
        linarith
    _ ≤ (100 * (π / n))⁻¹ / n := by
        apply div_le_div_of_nonneg_right _ hn'.le
        have : 0 ≤ (π - 0 - θ₀)⁻¹ := inv_nonneg.mpr (by linarith [pi_pos])
        have : (π - (π / 2 - 100 * (π / n)) - θ₀)⁻¹ ≤ (100 * (π / n))⁻¹ :=
          inv_anti₀ (by positivity) (by linarith)
        linarith
    _ = 1 / (100 * π) := by rw [inv_div_eq hnη, one_div]

private theorem sum_far_right_le (F : BadFamily n) {θ₀ : ℝ} :
    ∑ i ∈ univ.filter (fun i => θ₀ + π / n ≤ lo F i), |sincInt F θ₀ i| ≤ 1 / π := by
  rcases isEmpty_or_nonempty (Fin F.N) with hE | ⟨⟨i₀⟩⟩
  · rw [univ_eq_empty, filter_empty, sum_empty]; positivity
  obtain ⟨hn, hη, hnη, -, -, -, -⟩ := facts F i₀
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have htele : ∑ i ∈ univ.filter (fun i => θ₀ + π / n ≤ lo F i),
      ((lo F i - θ₀)⁻¹ - (hi F i - θ₀)⁻¹) ≤
      (θ₀ + π / n - θ₀)⁻¹ - (θ₀ + π / n + π + |θ₀| - θ₀)⁻¹ :=
    sum_sub_le_of_antitoneOn (g := fun x => (x - θ₀)⁻¹) (L := θ₀ + π / n)
      (U := θ₀ + π / n + π + |θ₀|) (p := lo F) (q := hi F)
      (by
        intro a ha b hb hab
        change (b - θ₀)⁻¹ ≤ (a - θ₀)⁻¹
        exact inv_anti₀ (by linarith [ha.1]) (by linarith))
      (lo_le_hi F) (fun i j h => hi_le_lo F h) _ (fun i hi' => (mem_filter.mp hi').2)
      (fun i _ => by linarith [(facts F i).2.2.2.2.1, (facts F i).2.1, pi_pos, neg_abs_le θ₀])
      (by linarith [pi_pos, abs_nonneg θ₀])
  calc ∑ i ∈ univ.filter (fun i => θ₀ + π / n ≤ lo F i), |sincInt F θ₀ i| ≤
        ∑ i ∈ univ.filter (fun i => θ₀ + π / n ≤ lo F i),
          ((lo F i - θ₀)⁻¹ - (hi F i - θ₀)⁻¹) / n :=
        sum_le_sum fun i hi' => abs_sincInt_le_of_far F i fun x hx _ =>
          (by linarith [(mem_filter.mp hi').2] : θ₀ < x).ne'
    _ = (∑ i ∈ univ.filter (fun i => θ₀ + π / n ≤ lo F i),
          ((lo F i - θ₀)⁻¹ - (hi F i - θ₀)⁻¹)) / n := (sum_div _ _ _).symm
    _ ≤ ((θ₀ + π / n - θ₀)⁻¹ - (θ₀ + π / n + π + |θ₀| - θ₀)⁻¹) / n :=
        div_le_div_of_nonneg_right htele hn'.le
    _ ≤ (1 * (π / n))⁻¹ / n := by
        apply div_le_div_of_nonneg_right _ hn'.le
        rw [add_sub_cancel_left, one_mul]
        have : 0 ≤ (θ₀ + π / n + π + |θ₀| - θ₀)⁻¹ :=
          inv_nonneg.mpr (by linarith [pi_pos, abs_nonneg θ₀])
        linarith
    _ = 1 / π := by rw [inv_div_eq hnη, one_mul, one_div]

private theorem sum_far_left_le (F : BadFamily n) {θ₀ : ℝ} :
    ∑ i ∈ univ.filter (fun i => hi F i ≤ θ₀ - π / n), |sincInt F θ₀ i| ≤ 1 / π := by
  rcases isEmpty_or_nonempty (Fin F.N) with hE | ⟨⟨i₀⟩⟩
  · rw [univ_eq_empty, filter_empty, sum_empty]; positivity
  obtain ⟨hn, hη, hnη, -, -, -, -⟩ := facts F i₀
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have htele : ∑ i ∈ univ.filter (fun i => hi F i ≤ θ₀ - π / n),
      ((lo F i - θ₀)⁻¹ - (hi F i - θ₀)⁻¹) ≤
      (θ₀ - π / n - π - |θ₀| - θ₀)⁻¹ - (θ₀ - π / n - θ₀)⁻¹ :=
    sum_sub_le_of_antitoneOn (g := fun x => (x - θ₀)⁻¹) (L := θ₀ - π / n - π - |θ₀|)
      (U := θ₀ - π / n) (p := lo F) (q := hi F)
      (by
        intro a ha b hb hab
        change (b - θ₀)⁻¹ ≤ (a - θ₀)⁻¹
        exact (inv_le_inv_of_neg (by linarith [hb.2]) (by linarith [hb.2])).mpr (by linarith))
      (lo_le_hi F) (fun i j h => hi_le_lo F h) _
      (fun i _ => by linarith [(facts F i).2.2.2.1, (facts F i).2.1, pi_pos, le_abs_self θ₀])
      (fun i hi' => (mem_filter.mp hi').2) (by linarith [pi_pos, abs_nonneg θ₀])
  calc ∑ i ∈ univ.filter (fun i => hi F i ≤ θ₀ - π / n), |sincInt F θ₀ i| ≤
        ∑ i ∈ univ.filter (fun i => hi F i ≤ θ₀ - π / n),
          ((lo F i - θ₀)⁻¹ - (hi F i - θ₀)⁻¹) / n :=
        sum_le_sum fun i hi' => abs_sincInt_le_of_far F i fun x _ hx =>
          (by linarith [(mem_filter.mp hi').2] : x < θ₀).ne
    _ = (∑ i ∈ univ.filter (fun i => hi F i ≤ θ₀ - π / n),
          ((lo F i - θ₀)⁻¹ - (hi F i - θ₀)⁻¹)) / n := (sum_div _ _ _).symm
    _ ≤ ((θ₀ - π / n - π - |θ₀| - θ₀)⁻¹ - (θ₀ - π / n - θ₀)⁻¹) / n :=
        div_le_div_of_nonneg_right htele hn'.le
    _ ≤ (1 * (π / n))⁻¹ / n := by
        apply div_le_div_of_nonneg_right _ hn'.le
        rw [show θ₀ - π / n - π - |θ₀| - θ₀ = -(π / n + π + |θ₀|) by ring,
          show θ₀ - π / n - θ₀ = -(1 * (π / n)) by ring, inv_neg, inv_neg]
        have : 0 ≤ (π / n + π + |θ₀|)⁻¹ := inv_nonneg.mpr (by positivity)
        linarith
    _ = 1 / π := by rw [inv_div_eq hnη, one_mul, one_div]

private theorem card_near_left_le (F : BadFamily n) (θ₀ : ℝ) :
    (univ.filter (fun i => lo F i ≤ θ₀ ∧ θ₀ - π / n < hi F i)).card ≤ 1 := by
  rw [card_le_one]
  intro i hi' j hj
  simp only [mem_filter, mem_univ, true_and] at hi' hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · linarith [hi_add_le_lo F h, hj.1, hi'.2]
  · linarith [hi_add_le_lo F h, hi'.1, hj.2]

private theorem card_near_right_le (F : BadFamily n) (θ₀ : ℝ) :
    (univ.filter (fun i => θ₀ < lo F i ∧ lo F i < θ₀ + π / n)).card ≤ 1 := by
  rw [card_le_one]
  intro i hi' j hj
  simp only [mem_filter, mem_univ, true_and] at hi' hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · linarith [hi_add_le_lo F h, hi'.1, hj.2, (facts F i).2.2.2.2.2.1, (facts F i).2.1]
  · linarith [hi_add_le_lo F h, hj.1, hi'.2, (facts F j).2.2.2.2.2.1, (facts F j).2.1]

private theorem sum_near_le (F : BadFamily n) (θ₀ : ℝ) (S : Finset (Fin F.N))
    (hS : S.card ≤ 1) : ∑ i ∈ S, |sincInt F θ₀ i| ≤ 12 * π := by
  have h := sum_le_card_nsmul S (fun i => |sincInt F θ₀ i|) (12 * π) fun i _ =>
    abs_sincInt_le F i θ₀
  rw [nsmul_eq_mul] at h
  have hc : (S.card : ℝ) ≤ 1 := by exact_mod_cast hS
  nlinarith [pi_pos]

private theorem ite_abs_nonneg (c : Prop) [Decidable c] (x : ℝ) :
    0 ≤ (if c then |x| else 0) := by
  split_ifs <;> positivity

private theorem sum_abs_sincInt_le (F : BadFamily n) {θ₀ : ℝ} :
    ∑ i, |sincInt F θ₀ i| ≤ 2 / π + 24 * π := by
  have hcov : ∀ i, |sincInt F θ₀ i| ≤
      ((if θ₀ + π / n ≤ lo F i then |sincInt F θ₀ i| else 0) +
        (if hi F i ≤ θ₀ - π / n then |sincInt F θ₀ i| else 0)) +
      ((if lo F i ≤ θ₀ ∧ θ₀ - π / n < hi F i then |sincInt F θ₀ i| else 0) +
        (if θ₀ < lo F i ∧ lo F i < θ₀ + π / n then |sincInt F θ₀ i| else 0)) := by
    intro i
    have e1 := ite_abs_nonneg (θ₀ + π / n ≤ lo F i) (sincInt F θ₀ i)
    have e2 := ite_abs_nonneg (hi F i ≤ θ₀ - π / n) (sincInt F θ₀ i)
    have e3 := ite_abs_nonneg (lo F i ≤ θ₀ ∧ θ₀ - π / n < hi F i) (sincInt F θ₀ i)
    have e4 := ite_abs_nonneg (θ₀ < lo F i ∧ lo F i < θ₀ + π / n) (sincInt F θ₀ i)
    by_cases c1 : θ₀ + π / n ≤ lo F i
    · rw [ite_eq_left_of_eq_true _ _ (eq_true c1)]; linarith
    by_cases c4 : θ₀ < lo F i
    · have c : θ₀ < lo F i ∧ lo F i < θ₀ + π / n := ⟨c4, not_le.mp c1⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true c)]; linarith
    by_cases c2 : hi F i ≤ θ₀ - π / n
    · rw [ite_eq_left_of_eq_true _ _ (eq_true c2)]; linarith
    · have c : lo F i ≤ θ₀ ∧ θ₀ - π / n < hi F i := ⟨not_lt.mp c4, not_le.mp c2⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true c)]; linarith
  calc ∑ i, |sincInt F θ₀ i| ≤ ∑ i,
        (((if θ₀ + π / n ≤ lo F i then |sincInt F θ₀ i| else 0) +
          (if hi F i ≤ θ₀ - π / n then |sincInt F θ₀ i| else 0)) +
        ((if lo F i ≤ θ₀ ∧ θ₀ - π / n < hi F i then |sincInt F θ₀ i| else 0) +
          (if θ₀ < lo F i ∧ lo F i < θ₀ + π / n then |sincInt F θ₀ i| else 0))) :=
        sum_le_sum fun i _ => hcov i
    _ = (∑ i ∈ univ.filter (fun i => θ₀ + π / n ≤ lo F i), |sincInt F θ₀ i| +
          ∑ i ∈ univ.filter (fun i => hi F i ≤ θ₀ - π / n), |sincInt F θ₀ i|) +
        (∑ i ∈ univ.filter (fun i => lo F i ≤ θ₀ ∧ θ₀ - π / n < hi F i), |sincInt F θ₀ i| +
          ∑ i ∈ univ.filter (fun i => θ₀ < lo F i ∧ lo F i < θ₀ + π / n), |sincInt F θ₀ i|) := by
        rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_filter, sum_filter,
          sum_filter, sum_filter]
    _ ≤ (1 / π + 1 / π) + (12 * π + 12 * π) :=
        add_le_add (add_le_add (sum_far_right_le F (θ₀ := θ₀)) (sum_far_left_le F (θ₀ := θ₀)))
          (add_le_add (sum_near_le F θ₀ _ (card_near_left_le F θ₀))
            (sum_near_le F θ₀ _ (card_near_right_le F θ₀)))
    _ = 2 / π + 24 * π := by ring

private theorem sum_abs_kernelInt_sub_sincInt_le (F : BadFamily n) (hN : (F.N : ℝ) ≤ n / 1000)
    {θ₀ : ℝ} (h0 : 0 ≤ θ₀) (h1 : θ₀ ≤ π / 2) :
    ∑ i, |kernelInt F θ₀ i - sincInt F θ₀ i| ≤ 12 * π / 1000 + 2 / (100 * π) := by
  calc ∑ i, |kernelInt F θ₀ i - sincInt F θ₀ i| ≤
        ∑ i, (2 * (hi F i - lo F i) + |poleInt F θ₀ i| + |reflInt F θ₀ i|) :=
        sum_le_sum fun i _ => abs_kernelInt_sub_sincInt_le F i h0 h1
    _ = 2 * ∑ i, (hi F i - lo F i) + ∑ i, |poleInt F θ₀ i| + ∑ i, |reflInt F θ₀ i| := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
    _ ≤ 2 * (6 * π / 1000) + 1 / (100 * π) + 1 / (100 * π) := by
        have := sum_len_le F hN
        have := sum_abs_poleInt_le F h0
        have := sum_abs_reflInt_le F h1
        linarith
    _ = 12 * π / 1000 + 2 / (100 * π) := by ring

private theorem oddKernel_add_pi (x : ℝ) : oddKernel n (x + π) = -oddKernel n x := by
  rw [oddKernel, oddKernel, ← sum_neg_distrib]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨r, hr⟩ := (mem_filter.mp hk).2
  have : (k : ℝ) * (x + π) = (k * x + π) + ((r : ℤ) : ℝ) * (2 * π) := by
    rw [hr]; push_cast; ring
  rw [this, cos_add_int_mul_two_pi, cos_add_pi]
  ring

private theorem oddKernel_sub_pi (x : ℝ) : oddKernel n (x - π) = -oddKernel n x := by
  have := oddKernel_add_pi (n := n) (x - π)
  rw [sub_add_cancel] at this
  linarith

private theorem oddKernel_add_int_mul_two_pi (x : ℝ) (z : ℤ) :
    oddKernel n (x + z * (2 * π)) = oddKernel n x := by
  rw [oddKernel, oddKernel]
  refine sum_congr rfl fun k _ => ?_
  rw [show (k : ℝ) * (x + z * (2 * π)) = k * x + ((k * z : ℤ) : ℝ) * (2 * π) by push_cast; ring,
    cos_add_int_mul_two_pi]

private theorem kernelSum_neg (F : BadFamily n) (α : Fin F.N → ℝ) (x : ℝ) :
    kernelSum F α (-x) = -kernelSum F α x := by
  simp only [kernelSum]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_neg, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  change oddKernel n (θ - -x) - oddKernel n (θ + -x) =
    -(oddKernel n (θ - x) - oddKernel n (θ + x))
  rw [sub_neg_eq_add, ← sub_eq_add_neg]
  ring

private theorem kernelSum_pi_sub (F : BadFamily n) (α : Fin F.N → ℝ) (x : ℝ) :
    kernelSum F α (π - x) = kernelSum F α x := by
  simp only [kernelSum]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  show oddKernel n (θ - (π - x)) - oddKernel n (θ + (π - x)) =
    oddKernel n (θ - x) - oddKernel n (θ + x)
  rw [show θ - (π - x) = θ + x - π by ring, show θ + (π - x) = θ - x + π by ring,
    oddKernel_sub_pi, oddKernel_add_pi]
  ring

private theorem kernelSum_periodic (F : BadFamily n) (α : Fin F.N → ℝ) (x : ℝ) (z : ℤ) :
    kernelSum F α (x + z * (2 * π)) = kernelSum F α x := by
  simp only [kernelSum]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  show oddKernel n (θ - (x + z * (2 * π))) - oddKernel n (θ + (x + z * (2 * π))) =
    oddKernel n (θ - x) - oddKernel n (θ + x)
  rw [show θ - (x + z * (2 * π)) = θ - x + ((-z : ℤ) : ℝ) * (2 * π) by push_cast; ring,
    show θ + (x + z * (2 * π)) = θ + x + z * (2 * π) by ring,
    oddKernel_add_int_mul_two_pi, oddKernel_add_int_mul_two_pi]

/-- **Upper bound for the kernel sum (a weaker form of Balister et al., Lemma 5.6, second part; the
constant $80$ is derived here).** If a bad family (intervals $[a_i\pi/n, b_i\pi/n]$, $i < N$, with
natural numbers $100 \le a_i < b_i \le a_i + 6$, $2b_i + 200 \le n$ and $b_i + 1 \le a_j$ for
$i < j$) has $N \le n/1000$ intervals and the real weights satisfy $|\alpha_i| \le 1$, then
$|G(\theta_0)| \le 80$ for every real $\theta_0$, where

$$G(\theta_0) = \sum_i \alpha_i \int_{a_i\pi/n}^{b_i\pi/n}
(D_n(\theta - \theta_0) - D_n(\theta + \theta_0))\,d\theta,$$

and $D_n(\varphi) = 2\sum_{j < n} \cos((2j+1)\varphi)$. The bound for
$\theta_0 \in [0, \pi/2]$ is the special case; the bound on that range
extends to every $\theta_0$ because $G$ is odd, satisfies $G(\pi - \theta_0) = G(\theta_0)$ and
has period $2\pi$. -/
theorem abs_kernelSum_le (F : BadFamily n) (hN : (F.N : ℝ) ≤ n / 1000) (α : Fin F.N → ℝ)
    (hα : ∀ i, |α i| ≤ 1) {θ₀ : ℝ} :
    |kernelSum F α θ₀| ≤ 80 := by
  have hIcc : ∀ φ : ℝ, 0 ≤ φ → φ ≤ π / 2 → |kernelSum F α φ| ≤ 80 := by
    intro θ₀ h0 h1
    change |∑ i, α i * kernelInt F θ₀ i| ≤ 80
    have hM := sum_abs_sincInt_le F (θ₀ := θ₀)
    have hR := sum_abs_kernelInt_sub_sincInt_le F hN h0 h1
    have hp1 := pi_gt_d2
    have hp2 := pi_lt_d2
    have ha : 2 / π ≤ 1 := by rw [div_le_one pi_pos]; linarith
    have hb : 2 / (100 * π) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    calc |∑ i, α i * kernelInt F θ₀ i| ≤ ∑ i, |α i * kernelInt F θ₀ i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (|sincInt F θ₀ i| + |kernelInt F θ₀ i - sincInt F θ₀ i|) := sum_le_sum fun i _ => by
          rw [abs_mul]
          have h := abs_sub_abs_le_abs_sub (kernelInt F θ₀ i) (sincInt F θ₀ i)
          calc |α i| * |kernelInt F θ₀ i| ≤ 1 * |kernelInt F θ₀ i| :=
                mul_le_mul_of_nonneg_right (hα i) (abs_nonneg _)
            _ ≤ |sincInt F θ₀ i| + |kernelInt F θ₀ i - sincInt F θ₀ i| := by linarith
      _ = ∑ i, |sincInt F θ₀ i| + ∑ i, |kernelInt F θ₀ i - sincInt F θ₀ i| := sum_add_distrib
      _ ≤ 80 := by linarith
  have h0pi : ∀ φ, 0 ≤ φ → φ ≤ π → |kernelSum F α φ| ≤ 80 := fun φ h0 h1 => by
    rcases le_or_gt φ (π / 2) with h2 | h2
    · exact hIcc φ h0 h2
    · rw [← kernelSum_pi_sub F α φ]; exact hIcc (π - φ) (by linarith) (by linarith)
  have hmem := toIcoMod_mem_Ico two_pi_pos (-π) θ₀
  have hθ : kernelSum F α θ₀ = kernelSum F α (toIcoMod two_pi_pos (-π) θ₀) := by
    conv_lhs => rw [← toIcoMod_add_toIcoDiv_zsmul two_pi_pos (-π) θ₀, zsmul_eq_mul]
    exact kernelSum_periodic F α _ _
  rw [hθ]
  rcases le_or_gt 0 (toIcoMod two_pi_pos (-π) θ₀) with h1 | h1
  · exact h0pi _ h1 (by linarith [hmem.2])
  · rw [show toIcoMod two_pi_pos (-π) θ₀ = -(-toIcoMod two_pi_pos (-π) θ₀) by ring, kernelSum_neg,
      abs_neg]
    exact h0pi _ (by linarith) (by linarith [hmem.1])

/-- **Lower bound for the kernel sum on the family (a weaker form of Balister et al., Lemma 5.6,
first part; the constant $1/20$ is derived here).** If a bad family (intervals
$[a_i\pi/n, b_i\pi/n]$, $i < N$, with natural numbers $100 \le a_i < b_i \le a_i + 6$,
$2b_i + 200 \le n$ and $b_i + 1 \le a_j$ for $i < j$) has $N \le n/1000$ intervals,
$\alpha_i = \pm 1$ and the real number $\theta_0$ lies in one of its intervals, then
$|G(\theta_0)| \ge 1/20$, where

$$G(\theta_0) = \sum_i \alpha_i \int_{a_i\pi/n}^{b_i\pi/n}
(D_n(\theta - \theta_0) - D_n(\theta + \theta_0))\,d\theta,$$

and $D_n(\varphi) = 2\sum_{j < n} \cos((2j+1)\varphi)$. -/
theorem le_abs_kernelSum (F : BadFamily n) (hN : (F.N : ℝ) ≤ n / 1000) (α : Fin F.N → ℝ)
    (hα : ∀ i, α i = 1 ∨ α i = -1) {θ₀ : ℝ} (hmem : F.Mem θ₀) :
    1 / 20 ≤ |kernelSum F α θ₀| := by
  obtain ⟨i₀, hlo, hhi⟩ := hmem
  change lo F i₀ ≤ θ₀ at hlo
  change θ₀ ≤ hi F i₀ at hhi
  obtain ⟨hn, hη, hnη, hlo₀, hhi₀, -, -⟩ := facts F i₀
  have h0 : 0 ≤ θ₀ := by linarith
  have h1 : θ₀ ≤ π / 2 := by linarith
  have hα1 : ∀ i, |α i| ≤ 1 := fun i => by rcases hα i with h | h <;> simp [h]
  have hsplit : kernelSum F α θ₀ = α i₀ * sincInt F θ₀ i₀ +
      ∑ i ∈ univ.erase i₀, α i * sincInt F θ₀ i +
        ∑ i, α i * (kernelInt F θ₀ i - sincInt F θ₀ i) := by
    change ∑ i, α i * kernelInt F θ₀ i = _
    rw [add_sum_erase univ (fun i => α i * sincInt F θ₀ i) (mem_univ i₀), ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hR : |∑ i, α i * (kernelInt F θ₀ i - sincInt F θ₀ i)| ≤
      12 * π / 1000 + 2 / (100 * π) := by
    calc |∑ i, α i * (kernelInt F θ₀ i - sincInt F θ₀ i)| ≤
          ∑ i, |α i * (kernelInt F θ₀ i - sincInt F θ₀ i)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |kernelInt F θ₀ i - sincInt F θ₀ i| := sum_le_sum fun i _ => by
          rw [abs_mul]
          calc |α i| * |kernelInt F θ₀ i - sincInt F θ₀ i| ≤
                1 * |kernelInt F θ₀ i - sincInt F θ₀ i| :=
                mul_le_mul_of_nonneg_right (hα1 i) (abs_nonneg _)
            _ = |kernelInt F θ₀ i - sincInt F θ₀ i| := one_mul _
      _ ≤ _ := sum_abs_kernelInt_sub_sincInt_le F hN h0 h1
  have hfar : |∑ i ∈ univ.erase i₀, α i * sincInt F θ₀ i| ≤ 2 / π := by
    calc |∑ i ∈ univ.erase i₀, α i * sincInt F θ₀ i| ≤
          ∑ i ∈ univ.erase i₀, |α i * sincInt F θ₀ i| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ univ.erase i₀, ((if θ₀ + π / n ≤ lo F i then |sincInt F θ₀ i| else 0) +
            (if hi F i ≤ θ₀ - π / n then |sincInt F θ₀ i| else 0)) := sum_le_sum fun i hi' => by
          have e1 := ite_abs_nonneg (θ₀ + π / n ≤ lo F i) (sincInt F θ₀ i)
          have e2 := ite_abs_nonneg (hi F i ≤ θ₀ - π / n) (sincInt F θ₀ i)
          have hm : |α i * sincInt F θ₀ i| ≤ |sincInt F θ₀ i| := by
            rw [abs_mul]
            nlinarith [hα1 i, abs_nonneg (α i), abs_nonneg (sincInt F θ₀ i)]
          rcases lt_or_gt_of_ne (ne_of_mem_erase hi') with h | h
          · have c : hi F i ≤ θ₀ - π / n := by linarith [hi_add_le_lo F h]
            rw [ite_eq_left_of_eq_true _ _ (eq_true c)]; linarith
          · have c : θ₀ + π / n ≤ lo F i := by linarith [hi_add_le_lo F h]
            rw [ite_eq_left_of_eq_true _ _ (eq_true c)]; linarith
      _ ≤ ∑ i, ((if θ₀ + π / n ≤ lo F i then |sincInt F θ₀ i| else 0) +
            (if hi F i ≤ θ₀ - π / n then |sincInt F θ₀ i| else 0)) :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun i _ _ =>
            add_nonneg (ite_abs_nonneg _ _) (ite_abs_nonneg _ _)
      _ = ∑ i ∈ univ.filter (fun i => θ₀ + π / n ≤ lo F i), |sincInt F θ₀ i| +
            ∑ i ∈ univ.filter (fun i => hi F i ≤ θ₀ - π / n), |sincInt F θ₀ i| := by
          rw [sum_add_distrib, sum_filter, sum_filter]
      _ ≤ 1 / π + 1 / π := add_le_add (sum_far_right_le F (θ₀ := θ₀)) (sum_far_left_le F (θ₀ := θ₀))
      _ = 2 / π := by ring
  have hMge := sincInt_ge F i₀ hlo hhi
  have hp1 := pi_gt_d2
  have hp2 := pi_lt_d2
  have ha : 2 / π ≤ 0.637 := by rw [div_le_iff₀ pi_pos]; linarith
  have hb : 2 / (100 * π) ≤ 0.0064 := by rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨f1, f2⟩ := abs_le.mp hfar
  obtain ⟨r1, r2⟩ := abs_le.mp hR
  rw [hsplit]
  rcases hα i₀ with h | h
  · rw [h]
    exact le_trans (by linarith) (le_abs_self _)
  · rw [h]
    exact le_trans (by linarith) (neg_le_abs _)

end MathlibExt.Analysis.FlatLittlewood
