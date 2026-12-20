/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DiophantineApproximation.WeylCriterion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Fejér's criterion for uniform distribution modulo one

## References

* V. Bergelson and J. Moreira, [*Van der Corput's Difference Theorem: some modern developments*](https://arxiv.org/pdf/1510.07332v1#page=4),
  Theorem 2.5 and Corollary 2.7, p. 4.
-/

open Filter Topology Finset

namespace Real.Fejer

private noncomputable def avg (f : ℕ → ℂ) (N : ℕ) := (N : ℂ)⁻¹ * ∑ n ∈ range N, f n

private theorem avg_zero {f : ℕ → ℂ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (avg f) atTop (𝓝 0) := by
  unfold avg
  simpa only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast] using hf.cesaro_smul

private theorem prod_zero {f g : ℕ → ℂ} (hf : Tendsto f atTop (𝓝 0)) (hg : ∀ n, ‖g n‖ = 1) :
    Tendsto (fun n ↦ f n * g n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_mul, hg, mul_one] using tendsto_zero_iff_norm_tendsto_zero.mp hf

-- The total variation of an eventually increasing sublinear weight is sublinear.
private theorem variation {w : ℕ → ℝ} (hmono : ∀ᶠ n in atTop, w n ≤ w (n + 1))
    (hw : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * w n) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ range N, |w (n + 1) - w n|) atTop (𝓝 0) := by
  have herr : Tendsto (fun n ↦ |w (n + 1) - w n| - (w (n + 1) - w n)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hmono] with n h using (by simp [abs_of_nonneg (sub_nonneg.mpr h)])
  have hi := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (w 0)
  convert herr.cesaro.add (hw.sub hi) using 1
  · funext N; rw [sum_sub_distrib, sum_range_sub]; simp only [Function.comp_apply]; ring
  · simp

private theorem weighted_increment {w : ℕ → ℝ} {e : ℕ → ℂ} (he : ∀ n, ‖e n‖ = 1)
    (hmono : ∀ᶠ n in atTop, w n ≤ w (n + 1))
    (hw : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * w n) atTop (𝓝 0)) :
    Tendsto (avg fun n ↦ (w n : ℂ) * (e (n + 1) - e n)) atTop (𝓝 0) := by
  let F (n : ℕ) : ℂ := (w n : ℂ) * e n
  have hc : Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ * (w n : ℂ)) atTop (𝓝 0) := by simpa using hw.ofReal
  have hi : Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).ofReal
  have hF : Tendsto (avg fun n ↦ F (n + 1) - F n) atTop (𝓝 0) := by
    convert (prod_zero hc he).sub (hi.mul_const (F 0)) using 1
    · funext N; rw [avg, sum_range_sub]; dsimp [F]; ring
    · simp
  have hsmall : Tendsto (avg fun n ↦ ((w (n + 1) - w n : ℝ) : ℂ) * e (n + 1)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (variation hmono hw)
      (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    rw [avg, norm_mul, norm_inv, Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [norm_mul, he, mul_one, Complex.norm_real, norm_eq_abs] using
      norm_sum_le (range N) (fun n ↦ ((w (n + 1) - w n : ℝ) : ℂ) * e (n + 1))
  convert hF.sub hsmall using 1
  · funext N; dsimp only [avg]; rw [← mul_sub, ← sum_sub_distrib]; congr 1
    apply sum_congr rfl; intro n _; dsimp only [F]; push_cast; ring
  · simp

/-- **Fejér's equidistribution criterion.** Suppose that the forward increments
$\delta_n=u_{n+1}-u_n$ are eventually nonincreasing, $\delta_n\to0$, and $n\delta_n\to+\infty$.
Then the fractional parts of $u_n$ are uniformly distributed on $[0,1)$.

Source: V. Bergelson and J. Moreira, [*Van der Corput's Difference Theorem: some modern developments*](https://arxiv.org/pdf/1510.07332v1#page=4),
Theorem 2.5, p. 4. -/
public theorem _root_.Real.fejer_uniform_distribution {u : ℕ → ℝ}
    (hmono : ∀ᶠ n in atTop, u (n + 2) - u (n + 1) ≤ u (n + 1) - u n)
    (hd : Tendsto (fun n ↦ u (n + 1) - u n) atTop (𝓝 0))
    (hbig : Tendsto (fun n : ℕ ↦ n * (u (n + 1) - u n)) atTop atTop) :
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → Tendsto (fun N : ℕ ↦
      ((range N).filter (fun n ↦ a ≤ Int.fract (u n) ∧ Int.fract (u n) < b)).card / (N : ℝ))
      atTop (𝓝 (b - a)) := by
  apply (MetaMathlibExt.weyl_criterion _).mpr
  intro h hh
  let δ (n : ℕ) := u (n + 1) - u n
  let w (n : ℕ) := (δ n)⁻¹
  let c : ℝ := 2 * π * h
  let z : ℂ := c * Complex.I
  let e (n : ℕ) := Complex.exp ((u n : ℂ) * z)
  have hc : c ≠ 0 := mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hh)
  have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) Complex.I_ne_zero
  have hen (n : ℕ) : ‖e n‖ = 1 := by
    simp [e, z, ← mul_assoc, ← Complex.ofReal_mul]
  have hw : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * w n) atTop (𝓝 0) := by
    simpa [w, δ, Function.comp_def, mul_comm] using tendsto_inv_atTop_zero.comp hbig
  have hp : ∀ᶠ n in atTop, 0 < δ n := (hbig.eventually_gt_atTop 0).mono
    fun i hi ↦ pos_of_mul_pos_right hi (Nat.cast_nonneg _)
  have hm : ∀ᶠ n in atTop, w n ≤ w (n + 1) := by
    filter_upwards [hp, (tendsto_add_atTop_nat 1).eventually hp, hmono] with n hn hs H
    exact (inv_le_inv₀ hn hs).mpr H
  have derr : HasDerivAt (fun x : ℂ ↦ Complex.exp (x * z)) z 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const z).cexp
  have dlim : Tendsto (fun n ↦ (δ n : ℂ)) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [δ] using hd.ofReal, hp.mono fun i hi ↦ by simpa using hi.ne'⟩
  have hdif : Tendsto (fun n ↦ (Complex.exp ((δ n : ℂ) * z) - 1) / (δ n : ℂ)) atTop (𝓝 z) := by
    simpa [Function.comp_def, slope_def_field] using derr.tendsto_slope.comp dlim
  have hphase (n : ℕ) : e (n + 1) = Complex.exp ((δ n : ℂ) * z) * e n := by
    dsimp only [e, δ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have herror : Tendsto (fun n ↦ (w n : ℂ) * (e (n + 1) - e n) - z * e n) atTop (𝓝 0) := by
    convert prod_zero (tendsto_sub_nhds_zero_iff.mpr hdif) hen using 1
    funext n; rw [hphase]; dsimp only [w]; push_cast; ring
  have H := ((weighted_increment hen hm hw).sub (avg_zero herror)).const_mul z⁻¹
  convert H using 1
  · funext N
    have hterm (n : ℕ) : Complex.exp (((2 * π * (h : ℝ) * u n : ℝ) : ℂ) * Complex.I) = e n := by
      dsimp only [e, z, c]; push_cast; congr 1; ring
    simp only [hterm, avg, sum_sub_distrib, ← mul_sum]
    rw [one_div, eq_comm, inv_mul_eq_iff_eq_mul₀ hz]; ring
  · simp


/-- **Equidistribution of fractional powers.** For every real exponent $0<\sigma<1$, the
fractional parts of $n^\sigma$ are uniformly distributed on $[0,1)$.

Source: V. Bergelson and J. Moreira, [*Van der Corput's Difference Theorem: some modern developments*](https://arxiv.org/pdf/1510.07332v1#page=4),
Theorem 2.5 and Corollary 2.7, p. 4, specialized to a single fractional power. -/
public theorem _root_.Real.uniform_distribution_rpow {σ : ℝ} (h₀ : 0 < σ) (h₁ : σ < 1) :
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → Tendsto (fun N : ℕ ↦
      ((range N).filter fun n : ℕ ↦ a ≤ Int.fract ((n : ℝ) ^ σ) ∧
        Int.fract ((n : ℝ) ^ σ) < b).card /
        (N : ℝ)) atTop (𝓝 (b - a)) := by
  let δ (n : ℕ) := ((n + 1 : ℕ) : ℝ) ^ σ - (n : ℝ) ^ σ
  -- The discrete slope is squeezed between the derivatives at the two endpoints.
  have bounds (n : ℕ) (hn : 0 < n) : σ * ((n : ℝ) + 1) ^ (σ - 1) ≤ δ n ∧
      δ n ≤ σ * (n : ℝ) ^ (σ - 1) := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ σ)
      (fun x ↦ σ * x ^ (σ - 1)) (show (n : ℝ) < n + 1 by linarith)
      (Real.continuous_rpow_const h₀.le).continuousOn
      (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (hn'.trans hx.1).ne'))
    have e : δ n = σ * c ^ (σ - 1) := by simpa [δ] using he.symm
    rw [e]; constructor <;> apply mul_le_mul_of_nonneg_left _ h₀.le
    · exact Real.rpow_le_rpow_of_nonpos (hn'.trans hc.1) hc.2.le (by linarith)
    · exact Real.rpow_le_rpow_of_nonpos hn' hc.1.le (by linarith)
  apply Real.fejer_uniform_distribution (u := fun n : ℕ ↦ (n : ℝ) ^ σ)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (bounds (n + 1) n.succ_pos).2.trans (by simpa [δ] using (bounds n hn).1)
  · change Tendsto δ atTop (𝓝 0)
    have H := ((tendsto_rpow_neg_atTop (show 0 < 1 - σ by linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul σ
    apply squeeze_zero' _ _ (show Tendsto (fun n : ℕ ↦ σ * (n : ℝ) ^ (σ - 1)) atTop (𝓝 0) by
      simpa [Function.comp_def] using H)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact (by positivity : 0 ≤ σ * ((n : ℝ) + 1) ^ (σ - 1)).trans (bounds n hn).1
    · filter_upwards [eventually_gt_atTop 0] with n hn using (bounds n hn).2
  · let C := σ * (2 : ℝ) ^ (σ - 1)
    apply tendsto_atTop_mono' atTop (f₁ := fun n : ℕ ↦ C * (n : ℝ) ^ σ) _
      (((tendsto_rpow_atTop h₀).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by dsimp [C]; positivity))
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < n := by linarith
    have H := Real.rpow_le_rpow_of_nonpos (show 0 < (n : ℝ) + 1 by linarith)
      (show (n : ℝ) + 1 ≤ 2 * n by linarith) (show σ - 1 ≤ 0 by linarith)
    calc C * (n : ℝ) ^ σ = (n : ℝ) * (σ * (2 * n : ℝ) ^ (σ - 1)) := by
            rw [Real.mul_rpow (by norm_num) hpos.le]
            nth_rw 1 [show σ = (σ - 1) + 1 from by ring, Real.rpow_add_one hpos.ne']
            dsimp [C]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left H h₀.le).trans (bounds n hn).1)
        hpos.le

end Real.Fejer
