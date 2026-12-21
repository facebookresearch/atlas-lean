/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import MathlibExt.Analysis.Fourier.AddCircle.CesaroMean

/-!
# Channel identification and time decoding

For a trigonometric input, the output of an integrable filter supported on one period
agrees with that of its Dirichlet projection, also with the signal and filter exchanged.
The ideal integrate-and-fire measurements are inner products with this projection.
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace ChannelIdentification

/-- **Normalised channel mode.** For a positive period $T$, integer $l$ and real time $t$,
$e_l(t)=\exp(2\pi i l t/T)/\sqrt T$. For $T\le 0$ the value is zero.

Source: ATLAS, *Conditional duality between channel identification and time decoding*,
crediting [A. A. Lazar and Y. B. Slutskiy, *Channel identification machines*
(Definitions 1, 5, 6 and Eqs. (1)–(8)) (not read; unverified)][lazarSlutskiy2012channel]. -/
@[expose] public def mode (T : ℝ) (l : ℤ) (t : ℝ) : ℂ :=
  fourier l (t : AddCircle T) / (Real.sqrt T : ℂ)

/-- **Trigonometric input to a channel.** For real $T$, natural order $L$ and complex
coefficients $c_l$ indexed by the integers, the value at real time $t$ is
$\sum_{l=-L}^L c_l e_l(t)$ with the normalised channel modes of period $T$.
Only the constant mode occurs for $L=0$; the input vanishes for $T\le 0$.

Source: ATLAS, *Conditional duality between channel identification and time decoding*,
crediting [A. A. Lazar and Y. B. Slutskiy, *Channel identification machines*
(Definitions 1, 5, 6 and Eqs. (1)–(8)) (not read; unverified)][lazarSlutskiy2012channel]. -/
@[expose] public def signal (T : ℝ) (L : ℕ) (c : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑ l ∈ Finset.Icc (-(L : ℤ)) L, c l * mode T l t

/-- **Dirichlet projection of a filter.** For real $T$, natural order $L$ and a complex
function $h$ on the line, the projected value at time $t$ is
$\int_0^T h(s)\overline{K(s,t)}\,ds$, with
$K(s,t)=\sum_{l=-L}^L e_l(s)\overline{e_l(t)}$ for the normalised channel modes.
The value is zero for $T\le 0$ or a nonintegrable integrand.

Source: ATLAS, *Conditional duality between channel identification and time decoding*,
crediting [A. A. Lazar and Y. B. Slutskiy, *Channel identification machines*
(Definitions 1, 5, 6 and Eqs. (1)–(8)) (not read; unverified)][lazarSlutskiy2012channel]. -/
@[expose] public def project (T : ℝ) (L : ℕ) (h : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s in 0..T, h s * conj (∑ l ∈ Finset.Icc (-(L : ℤ)) L, mode T l s * conj (mode T l t))

variable {T : ℝ} {L : ℕ}

private lemma continuous_mode (T : ℝ) (l : ℤ) : Continuous (mode T l) :=
  ((fourier l).continuous.comp (AddCircle.continuous_mk' T)).div_const _

private lemma continuous_signal (T : ℝ) (L : ℕ) (c : ℤ → ℂ) : Continuous (signal T L c) :=
  continuous_finsetSum _ fun l _ ↦ continuous_const.mul (continuous_mode T l)

private def coeff (T : ℝ) (h : ℝ → ℂ) (l : ℤ) : ℂ :=
  ∫ s in 0..T, h s * conj (mode T l s)

-- The Haar coefficient has factor 1/T, while each mode contributes 1/√T.
private lemma coeff_mode (hT : 0 < T) (i j : ℤ) :
    coeff T (mode T i) j = if j = i then 1 else 0 := by
  let : Fact (0 < T) := ⟨hT⟩
  have h := congrFun (fourierCoeff_fourier (T := T) i) j
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, Pi.single_apply,
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [mode, fourier_neg, smul_eq_mul, map_div₀, Complex.conj_ofReal]
  rw [div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt hT.le]
  ring

private lemma coeff_signal (hT : 0 < T) (c : ℤ → ℂ) {j : ℤ}
    (hj : j ∈ Finset.Icc (-(L : ℤ)) L) : coeff T (signal T L c) j = c j := by
  unfold coeff signal
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum]
  · have orth := coeff_mode hT
    unfold coeff at orth
    simp_rw [intervalIntegral.integral_const_mul, orth]
    simp [hj]
  · intro i _
    exact (continuous_const.mul ((continuous_mode T i).mul
      (continuous_mode T j).star)).intervalIntegrable _ _

-- One calculation for the kernel projection, the convolution and the measurement.
private lemma integrate_modes {h : ℝ → ℂ} (hh : IntervalIntegrable h volume 0 T)
    (L : ℕ) (d : ℤ → ℂ) :
    (∫ s in 0..T, h s * ∑ l ∈ Finset.Icc (-(L : ℤ)) L, conj (mode T l s) * d l) =
      ∑ l ∈ Finset.Icc (-(L : ℤ)) L, coeff T h l * d l := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_mul_const, coeff]
  · intro l _
    exact (hh.mul_continuousOn (continuous_mode T l).star.continuousOn).mul_const _

private lemma filter_signal (hT : 0 < T) {h : ℝ → ℂ} (hh : IntervalIntegrable h volume 0 T)
    (L : ℕ) (c : ℤ → ℂ) (t : ℝ) :
    (∫ s in 0..T, h s * signal T L c (t - s)) =
      ∑ l ∈ Finset.Icc (-(L : ℤ)) L, coeff T h l * (Real.sqrt T * c l * mode T l t) := by
  let : Fact (0 < T) := ⟨hT⟩
  rw [← integrate_modes hh L (fun l ↦ Real.sqrt T * c l * mode T l t)]
  apply intervalIntegral.integral_congr
  intro s _
  apply congrArg (h s * ·)
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mode, AddCircle.coe_sub, AddCircle.fourier_sub_eq, fourier_neg, mode, mode,
    map_div₀, Complex.conj_ofReal]
  have hs : (Real.sqrt T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hT).ne'
  field_simp

private lemma pairing_signal {h : ℝ → ℂ} (hh : IntervalIntegrable h volume 0 T)
    (L : ℕ) (d : ℤ → ℂ) :
    (∫ s in 0..T, h s * conj (signal T L d s)) =
      ∑ l ∈ Finset.Icc (-(L : ℤ)) L, coeff T h l * conj (d l) := by
  rw [← integrate_modes hh L (fun l ↦ conj (d l))]
  simp only [signal, map_sum, map_mul, mul_comm (conj (d _))]

private lemma measurement (hT : 0 < T) (L : ℕ) (c d : ℤ → ℂ) {a z : ℝ} (haz : a ≤ z) :
    (∫ t in a..z, ∫ s in 0..T, signal T L d s * signal T L c (t - s)) =
      ∫ s in 0..T, signal T L d s * conj (signal T L (fun l ↦
        Real.sqrt T * ∫ t in a..z, conj (c l) * conj (mode T l t)) s) := by
  have hd := (continuous_signal T L d).intervalIntegrable 0 T (μ := volume)
  rw [pairing_signal hd]
  simp_rw [filter_signal hT hd]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, map_mul, map_mul, Complex.conj_ofReal,
      intervalIntegral.integral_of_le haz, intervalIntegral.integral_of_le haz, integral_conj]
    simp only [starRingEnd_apply, star_star, mul_assoc]
  · intro l _
    exact (continuous_const.mul (continuous_const.mul (continuous_mode T l))).intervalIntegrable _ _

private lemma project_eq_signal {h : ℝ → ℂ} (hh : IntervalIntegrable h volume 0 T) (L : ℕ) :
    project T L h = signal T L (coeff T h) := by
  funext t
  unfold project signal
  rw [← integrate_modes hh L (fun l ↦ mode T l t)]
  simp only [map_sum, map_mul, starRingEnd_apply, star_star]

/-- **Conditional duality between channel identification and time decoding.** Take a
positive order $L$, bandwidth $\Omega>0$ and period $T=2\pi L/\Omega$. Let $u$ have complex
mode coefficients $c_l$ for $-L\le l\le L$ and let the integrable complex filter $h$ vanish
outside $[0,T]$. Dirichlet projection fixes $u$ and maps $h$ to a signal of order $L$.
On $[0,T]$ the full convolution with $h$ equals the one-period convolution with its
projection, in either argument order.

For positive bias $b$, capacitance $C$ and threshold $\delta$, consider strictly increasing
spike times in $[0,T]$. On each adjacent interval $[a,z]$ the original and exchanged drives
satisfy the same integral constraint with $q=C\delta-b(z-a)$. When it holds, $q$ is the
inner product of the projection with the signal of coefficients
$\sqrt T\int_a^z\overline{c_l}\,\overline{e_l(t)}\,dt$, linear in the first argument.
There is no interval constraint for fewer than two spikes. No uniqueness is asserted.

Source: ATLAS, *Conditional duality between channel identification and time decoding*,
crediting [A. A. Lazar and Y. B. Slutskiy, *Channel identification machines*
(Proposition 7 and Lemma 8) (not read; unverified)][lazarSlutskiy2012channel]. -/
public theorem conditionalDuality (L : ℕ) (Ω T : ℝ) (hL : 0 < L) (hΩ : 0 < Ω)
    (hperiod : T = 2 * Real.pi * L / Ω) (c : ℤ → ℂ) (h : ℝ → ℂ) (hh : Integrable h)
    (hsupp : Function.support h ⊆ Set.Icc 0 T) :
    let u := signal T L c
    let p := project T L h
    let v := fun t ↦ ∫ s, h s * u (t - s)
    let conv := fun (f g : ℝ → ℂ) (t : ℝ) ↦ ∫ s in 0..T, g s * f (t - s)
    project T L u = u ∧ (∃ d, p = signal T L d) ∧
      Set.EqOn v (conv u p) (Set.Icc 0 T) ∧ Set.EqOn v (conv p u) (Set.Icc 0 T) ∧
      ∀ (b C δ : Set.Ioi (0 : ℝ)) (n : ℕ) (t : Fin n → Set.Icc (0 : ℝ) T), StrictMono t →
        ∀ i j : Fin n, j.val = i.val + 1 →
          let a := (t i).val
          let z := (t j).val
          let q : ℂ := ↑(C.val * δ.val - b.val * (z - a))
          let φ := signal T L (fun l ↦ Real.sqrt T * ∫ r in a..z, conj (c l) * conj (mode T l r))
          ((∫ r in a..z, v r) = q ↔ (∫ r in a..z, conv p u r) = q) ∧
          ((∫ r in a..z, v r) = q → q = ∫ s in 0..T, p s * conj (φ s)) := by
  intro u p v conv
  have hT : 0 < T := by rw [hperiod]; positivity
  have hu := (continuous_signal T L c).intervalIntegrable 0 T (μ := volume)
  have hp : p = signal T L (coeff T h) := project_eq_signal hh.intervalIntegrable L
  have hpi := (continuous_signal T L (coeff T h)).intervalIntegrable 0 T (μ := volume)
  have hv (t : ℝ) : v t = conv u h t := by
    dsimp only [v, conv]
    rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hs
    rw [show h s = 0 from by_contra fun hn ↦ hs (hsupp hn), zero_mul]
  have hproj : Set.EqOn v (conv u p) (Set.Icc 0 T) := by
    intro t _
    rw [hv, hp]
    dsimp only [conv, u]
    rw [filter_signal hT hh.intervalIntegrable, filter_signal hT hpi]
    exact Finset.sum_congr rfl fun l hl ↦ by rw [coeff_signal hT _ hl]
  have hswap : Set.EqOn v (conv p u) (Set.Icc 0 T) := by
    intro t _
    rw [hv, hp]
    dsimp only [conv, u]
    rw [filter_signal hT hh.intervalIntegrable, filter_signal hT hu]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [coeff_signal hT _ hl]
    ring
  refine ⟨?_, ⟨_, hp⟩, hproj, hswap, ?_⟩
  · rw [project_eq_signal hu]
    funext t
    exact Finset.sum_congr rfl fun l hl ↦ by rw [coeff_signal hT _ hl]
  intro b C δ n t ht i j hij a z q φ
  have haz : a ≤ z := le_of_lt (ht (show i < j from Fin.mk_lt_mk.mpr (by omega)))
  have hsub : Set.uIcc a z ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le haz]
    exact Set.Icc_subset_Icc (t i).property.1 (t j).property.2
  constructor
  · rw [intervalIntegral.integral_congr (hswap.mono hsub)]
  · intro hq
    rw [← hq, intervalIntegral.integral_congr (hproj.mono hsub), hp]
    exact measurement hT L c (coeff T h) haz

end ChannelIdentification
