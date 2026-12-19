/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floor rescaling of polynomial-exponential sequences

Let $0 < a < b < 1$, $c, d > 0$ and $\mu \in \mathbb{R}$, put $s = \log a / \log b$, and let
$f, g : \mathbb{N} \to \mathbb{R}$ satisfy $f(n) \sim c\, n^{-\mu} a^{-n}$ and
$g(m) \sim d\, m^{-\mu} b^{-m}$. Put $m = \lfloor s n \rfloor$. The exponential
factors match at the *real* index `s n`, not in general at `m`. Thus the quotient
`f n / g m` must be multiplied by `b ^ (s n - m)` to have limit `(c/d) s^μ`.
The exponent is the fractional part, not its negative. The uncorrected quotient
is bounded above and away from zero, and both sequences have the same root limit
when the roots are taken with respect to the original index `n`.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784 (2009),
Proposition 1 and equation (7.4) in its proof, with the leading constants and the fractional-part
factor restored.
-/

open Asymptotics Filter
open scoped Topology

namespace MathlibExt.Asymptotics.FloorRescaling

/-- The comparison sequence `c n^(-μ) a^(-n)`, written using a natural power in the
denominator. Only its positive-index tail matters for asymptotic equivalence. -/
@[expose] public noncomputable def profile (c μ a : ℝ) (n : ℕ) : ℝ :=
  c * (n : ℝ) ^ (-μ) / a ^ n

variable {a b c d μ s : ℝ} {f g : ℕ → ℝ}

private theorem profile_pos (hc : 0 < c) (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    0 < profile c μ a n := by
  unfold profile
  exact div_pos (mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)) (pow_pos ha _)

private theorem quotient_one (hc : 0 < c) (ha : 0 < a) (hf : f ~[atTop] profile c μ a) :
    Tendsto (fun n => f n / profile c μ a n) atTop (𝓝 1) := by
  have hne : ∀ᶠ n in atTop, profile c μ a n ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (profile_pos hc ha hn).ne'
  exact (isEquivalent_iff_tendsto_one hne).mp hf

private theorem eventually_pos (hc : 0 < c) (ha : 0 < a) (hf : f ~[atTop] profile c μ a) :
    ∀ᶠ n in atTop, 0 < f n :=
  hf.eventually_pos ((eventually_gt_atTop 0).mono fun _ hn => profile_pos hc ha hn)

private theorem scale_facts (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hs : s = Real.log a / Real.log b) : 1 < s ∧ Real.log b * s = Real.log a := by
  have hlog := Real.log_neg (ha.trans hab) hb
  constructor
  · rw [hs, lt_div_iff_of_neg hlog, one_mul]
    exact Real.log_lt_log ha hab
  · rw [hs]
    field_simp [hlog.ne]

private theorem floor_div_index (hs : 0 < s) :
    Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) atTop (𝓝 s) :=
  (tendsto_nat_floor_mul_div_atTop hs.le).comp tendsto_natCast_atTop_atTop

private theorem model_cancellation (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hlog : Real.log b * s = Real.log a) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (profile c μ a n / profile d μ b m) * b ^ (s * n - m) =
      c / d * ((m : ℝ) / n) ^ μ := by
  have hbase : b ^ s = a := by rw [Real.rpow_def_of_pos hb, hlog, Real.exp_log ha]
  have hexp : a ^ n = b ^ m * b ^ (s * n - m) := by
    calc
      a ^ n = (b ^ s) ^ (n : ℝ) := by rw [hbase, Real.rpow_natCast]
      _ = b ^ (s * n) := (Real.rpow_mul hb.le _ _).symm
      _ = b ^ (m : ℝ) * b ^ (s * n - m) := by
        rw [← Real.rpow_add hb]; congr 1; ring
      _ = _ := by rw [Real.rpow_natCast]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  simp only [profile, hexp, Real.div_rpow hm'.le hn'.le, Real.rpow_neg hn'.le,
    Real.rpow_neg hm'.le]
  field_simp [hd.ne', (pow_pos hb m).ne', (Real.rpow_pos_of_pos hb (s * n - m)).ne',
    (Real.rpow_pos_of_pos hn' μ).ne', (Real.rpow_pos_of_pos hm' μ).ne']

/-- **Fractional-part correction.**
Let $0 < a < b < 1$, $c, d > 0$ and $\mu \in \mathbb{R}$, put $s = \log a / \log b$, and let
$f, g : \mathbb{N} \to \mathbb{R}$ satisfy $f(n) \sim c\, n^{-\mu} a^{-n}$ and
$g(m) \sim d\, m^{-\mu} b^{-m}$. Then
$\frac{f(n)}{g(\lfloor s n \rfloor)}\, b^{\,s n - \lfloor s n \rfloor} \to \frac{c}{d}\, s^{\mu}$
as $n \to \infty$. No convergence of the fractional parts is required.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784 (2009),
Proposition 1 and equation (7.4) in its proof, with the leading constants and the fractional-part
factor restored. -/
public theorem tendsto_corrected_ratio (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hc : 0 < c) (hd : 0 < d) (hs : s = Real.log a / Real.log b)
    (hf : f ~[atTop] profile c μ a) (hg : g ~[atTop] profile d μ b) :
    Tendsto (fun n : ℕ => f n / g ⌊s * n⌋₊ * b ^ (s * n - (⌊s * n⌋₊ : ℝ)))
      atTop (𝓝 (c / d * s ^ μ)) := by
  obtain ⟨hs1, hlog⟩ := scale_facts ha hab hb hs
  have hs0 := zero_lt_one.trans hs1
  let m (n : ℕ) := ⌊s * n⌋₊
  have hm : Tendsto m atTop atTop := tendsto_nat_floor_mul_atTop s hs0
  have he : (fun n => f n / g (m n)) ~[atTop]
      (fun n => profile c μ a n / profile d μ b (m n)) := hf.div (hg.comp_tendsto hm)
  have hne : ∀ᶠ n in atTop, profile c μ a n / profile d μ b (m n) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hm.eventually_gt_atTop 0] with n hn hmn
    exact (div_pos (profile_pos hc ha hn) (profile_pos hd (ha.trans hab) hmn)).ne'
  have herr : Tendsto (fun n => (f n / g (m n)) / (profile c μ a n / profile d μ b (m n)))
      atTop (𝓝 1) := (isEquivalent_iff_tendsto_one hne).mp he
  have hcont : ContinuousAt (fun x : ℝ => x ^ μ) s := by
    apply Real.continuousAt_rpow_const
    exact Or.inl hs0.ne'
  have hpow : Tendsto (fun n => ((m n : ℝ) / n) ^ μ) atTop (𝓝 (s ^ μ)) :=
    hcont.tendsto.comp (floor_div_index hs0)
  have hlim := herr.mul (hpow.const_mul (c / d))
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), hm.eventually_gt_atTop 0, hne] with n hn hmn hQ
  rw [← model_cancellation ha (ha.trans hab) hd hlog hn hmn, ← mul_assoc, div_mul_cancel₀ _ hQ]

/-- **Uncorrected comparison.**
Let $0 < a < b < 1$, $c, d > 0$ and $\mu \in \mathbb{R}$, put $s = \log a / \log b$, and let
$f, g : \mathbb{N} \to \mathbb{R}$ satisfy $f(n) \sim c\, n^{-\mu} a^{-n}$ and
$g(m) \sim d\, m^{-\mu} b^{-m}$. Put $K = \frac{c}{d}\, s^{\mu}$. Then
eventually $g(\lfloor s n \rfloor) > 0$ and
$K/2 < f(n) / g(\lfloor s n \rfloor) < 2K/b$. -/
public theorem eventually_ratio_bounds (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hc : 0 < c) (hd : 0 < d) (hs : s = Real.log a / Real.log b)
    (hf : f ~[atTop] profile c μ a) (hg : g ~[atTop] profile d μ b) :
    ∀ᶠ n : ℕ in atTop, 0 < g ⌊s * n⌋₊ ∧
      (c / d * s ^ μ) / 2 < f n / g ⌊s * n⌋₊ ∧
      f n / g ⌊s * n⌋₊ < 2 * (c / d * s ^ μ) / b := by
  let K := c / d * s ^ μ
  have hs0 := zero_lt_one.trans (scale_facts ha hab hb hs).1
  have hb0 := ha.trans hab
  have hK : 0 < K := mul_pos (div_pos hc hd) (Real.rpow_pos_of_pos hs0 _)
  let u (n : ℕ) : ℝ := f n / g ⌊s * n⌋₊ * b ^ (s * n - (⌊s * n⌋₊ : ℝ))
  have hlim : Tendsto u atTop (𝓝 K) := tendsto_corrected_ratio ha hab hb hc hd hs hf hg
  have hlowTail : ∀ᶠ n in atTop, K / 2 < u n :=
    hlim (Ioi_mem_nhds (show K / 2 < K by linarith))
  have huppTail : ∀ᶠ n in atTop, u n < 2 * K :=
    hlim (Iio_mem_nhds (show K < 2 * K by linarith))
  filter_upwards [hlowTail, huppTail, eventually_pos hc ha hf,
    (tendsto_nat_floor_mul_atTop s hs0).eventually (eventually_pos hd hb0 hg)]
    with n hlo hhi hfn hgn
  let r := s * n - (⌊s * n⌋₊ : ℝ)
  change K / 2 < f n / g ⌊s * n⌋₊ * b ^ r at hlo
  change f n / g ⌊s * n⌋₊ * b ^ r < 2 * K at hhi
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hs0.le (Nat.cast_nonneg n)))
  have hr1 : r ≤ 1 := by dsimp [r]; linarith [Nat.lt_floor_add_one (s * n)]
  have hlog := Real.log_neg hb0 hb
  have hlow : b ≤ b ^ r := by
    calc
      b = Real.exp (Real.log b) := (Real.exp_log hb0).symm
      _ ≤ Real.exp (Real.log b * r) := Real.exp_le_exp.mpr (by
        simpa only [mul_one] using mul_le_mul_of_nonpos_left hr1 hlog.le)
      _ = b ^ r := (Real.rpow_def_of_pos hb0 r).symm
  have hupp : b ^ r ≤ 1 := by
    rw [Real.rpow_def_of_pos hb0, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg hlog.le hr0)
  have hq := (div_pos hfn hgn).le
  refine ⟨hgn, hlo.trans_le ?_, (lt_div_iff₀ hb0).mpr ?_⟩
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hupp hq
  · exact (mul_le_mul_of_nonneg_left hlow hq).trans_lt hhi

/-- **Integer logarithmic scale.** Let $0 < a < b < 1$, $c, d > 0$ and $\mu \in \mathbb{R}$, and
let $f, g : \mathbb{N} \to \mathbb{R}$ satisfy $f(n) \sim c\, n^{-\mu} a^{-n}$ and
$g(m) \sim d\, m^{-\mu} b^{-m}$. If $k = \log a / \log b$ is a natural number, then
$f(n) / g(k n) \to \frac{c}{d}\, k^{\mu}$. -/
public theorem tendsto_integer_ratio (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hc : 0 < c) (hd : 0 < d) {k : ℕ} (hk : (k : ℝ) = Real.log a / Real.log b)
    (hf : f ~[atTop] profile c μ a) (hg : g ~[atTop] profile d μ b) :
    Tendsto (fun n : ℕ => f n / g (k * n)) atTop (𝓝 (c / d * (k : ℝ) ^ μ)) := by
  simpa only [← Nat.cast_mul, Nat.floor_natCast, sub_self, Real.rpow_zero, mul_one] using
    tendsto_corrected_ratio ha hab hb hc hd hk hf hg

private theorem log_rate (hc : 0 < c) (ha : 0 < a) (hf : f ~[atTop] profile c μ a) :
    Tendsto (fun n : ℕ => Real.log (f n) / n) atTop (𝓝 (-Real.log a)) := by
  have he : Tendsto (fun n => Real.log (f n / profile c μ a n)) atTop (𝓝 0) := by
    simpa only [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp (quotient_one hc ha hf)
  have hlog : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) := by
    have H : Tendsto (fun x : ℝ => Real.log x / x ^ (1 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, Real.rpow_one] using H.comp hcast
  have hconst : Tendsto (fun n : ℕ => Real.log c / n) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have H := (((he.mul tendsto_one_div_atTop_nhds_zero_nat).add hconst).add
    (hlog.const_mul (-μ))).sub (tendsto_const_nhds (x := Real.log a))
  simp only [mul_zero, zero_add, zero_sub] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_pos hc ha hf] with n hn hfn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp := Real.rpow_pos_of_pos hn' (-μ)
  have hval : Real.log (profile c μ a n) = Real.log c + (-μ) * Real.log n - n * Real.log a := by
    rw [profile, Real.log_div (mul_pos hc hp).ne' (pow_pos ha n).ne',
      Real.log_mul hc.ne' hp.ne', Real.log_rpow hn', Real.log_pow]
  change Real.log (f n / profile c μ a n) * (1 / (n : ℝ)) + Real.log c / n +
    (-μ) * (Real.log n / n) - Real.log a = Real.log (f n) / n
  rw [Real.log_div hfn.ne' (profile_pos hc ha hn).ne', hval]
  field_simp [hn'.ne']
  ring

private theorem root_of_log_rate {u : ℕ → ℝ} (ha : 0 < a) (hu : ∀ᶠ n in atTop, 0 < u n)
    (h : Tendsto (fun n : ℕ => Real.log (u n) / n) atTop (𝓝 (-Real.log a))) :
    Tendsto (fun n : ℕ => (u n) ^ ((1 : ℝ) / n)) atTop (𝓝 a⁻¹) := by
  have H := Real.continuous_exp.continuousAt.tendsto.comp h
  rw [Real.exp_neg, Real.exp_log ha] at H
  refine H.congr' ?_
  filter_upwards [hu] with n hn
  simp only [Function.comp_apply, Real.rpow_def_of_pos hn, div_eq_mul_inv, one_mul]

/-- **Common root growth at the original index.**
Let $0 < a < b < 1$, $c, d > 0$ and $\mu \in \mathbb{R}$, put $s = \log a / \log b$, and let
$f, g : \mathbb{N} \to \mathbb{R}$ satisfy $f(n) \sim c\, n^{-\mu} a^{-n}$ and
$g(m) \sim d\, m^{-\mu} b^{-m}$. Then
$f(n)^{1/n} \to 1/a$ and $g(\lfloor s n \rfloor)^{1/n} \to 1/a$; the second root is taken
with respect to $n$, not $\lfloor s n \rfloor$. -/
public theorem tendsto_roots (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hc : 0 < c) (hd : 0 < d) (hs : s = Real.log a / Real.log b)
    (hf : f ~[atTop] profile c μ a) (hg : g ~[atTop] profile d μ b) :
    Tendsto (fun n : ℕ => (f n) ^ ((1 : ℝ) / n)) atTop (𝓝 a⁻¹) ∧
      Tendsto (fun n : ℕ => (g ⌊s * n⌋₊) ^ ((1 : ℝ) / n)) atTop (𝓝 a⁻¹) := by
  obtain ⟨hs1, hlog⟩ := scale_facts ha hab hb hs
  have hs0 := zero_lt_one.trans hs1
  have hm := tendsto_nat_floor_mul_atTop s hs0
  refine ⟨root_of_log_rate ha (eventually_pos hc ha hf) (log_rate hc ha hf),
    root_of_log_rate ha (hm.eventually (eventually_pos hd (ha.trans hab) hg)) ?_⟩
  have H := ((log_rate hd (ha.trans hab) hg).comp hm).mul (floor_div_index hs0)
  rw [neg_mul, hlog] at H
  refine H.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0] with n hn
  change Real.log (g ⌊s * n⌋₊) / (⌊s * n⌋₊ : ℝ) * ((⌊s * n⌋₊ : ℝ) / n) = _
  have hne := (Nat.cast_pos.mpr hn : (0 : ℝ) < ⌊s * n⌋₊).ne'
  rw [← mul_div_assoc, div_mul_cancel₀ _ hne]

end MathlibExt.Asymptotics.FloorRescaling
