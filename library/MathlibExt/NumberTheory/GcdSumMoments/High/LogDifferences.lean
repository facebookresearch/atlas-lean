/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GcdSumMoments.High.PhaseBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Two finite differences of a logarithmic phase

Take natural numbers `M ≥ 1`, `B ≤ 2M`, `1 ≤ h ≤ M` and real `t > 0`. The first correlation
estimate on `[M,B)` uses `th/M ≤ M`. For the second, take another integer `1 ≤ j ≤ M`
with `thj/M² ≤ M²`. The mean value theorem relates the derivatives of the differences to
derivatives of the original phase at intermediate points.
-/

namespace MetaMathlibExt

open Finset Real Filter
open scoped Topology
open scoped ComplexConjugate
open Complex (I)

noncomputable section

private def diff (f : ℝ → ℝ) (h x : ℝ) : ℝ := f x - f (x + h)

private lemma smooth_diff {f : ℝ → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (h : ℝ) :
    ContDiff ℝ n (diff f h) := by
  unfold diff
  fun_prop

private lemma deriv_diff {f : ℝ → ℝ} (hf : Differentiable ℝ f) (h : ℝ) :
    deriv (diff f h) = diff (deriv f) h := by
  ext x
  unfold diff
  rw [deriv_fun_sub (hf x) (by fun_prop), deriv_comp_add_const]

private lemma diff_value {f : ℝ → ℝ} (hf : Differentiable ℝ f) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ∃ y ∈ Set.Ioo x (x + h), diff f h x = -h * deriv f y := by
  obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope f (lt_add_of_pos_right x hh)
    hf.continuous.continuousOn hf.differentiableOn
  refine ⟨y, hy, ?_⟩
  rw [he, diff, add_sub_cancel_left]
  field_simp
  ring

private lemma diff_twice_value {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {h j : ℝ}
    (hh : 0 < h) (hj : 0 < j) (x : ℝ) :
    ∃ y ∈ Set.Ioo x (x + j + h), diff (diff f h) j x = j * h * deriv (deriv f) y := by
  have hd := hf.differentiable (by decide)
  have hd' : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' hf
  obtain ⟨u, hu, he⟩ := diff_value ((smooth_diff hf h).differentiable (by decide)) hj x
  obtain ⟨y, hy, he'⟩ := diff_value (hd'.differentiable (by decide)) hh u
  refine ⟨y, ⟨hu.1.trans hy.1, hy.2.trans (by linarith [hu.2])⟩, ?_⟩
  rw [he, deriv_diff hd, he']
  ring

private lemma exists_phase {M : ℝ} (hM : 0 < M) (t : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 4 f ∧
      (∀ x ≥ M, f x = x / 2 - t / (2 * π) * log x) ∧
      ∀ x ≥ M, deriv (deriv f) x = t / (2 * π * x ^ 2) ∧
        deriv (deriv (deriv f)) x = -t / (π * x ^ 3) ∧
        deriv (deriv (deriv (deriv f))) x = 3 * t / (π * x ^ 4) := by
  let b : ContDiffBump (0 : ℝ) := ⟨M / 4, M / 2, by positivity, by linarith⟩
  let f (x : ℝ) := x / 2 - t / (2 * π) * (log (x ^ 2 + b x) / 2)
  have hs : ContDiff ℝ 4 f := by
    have h (x : ℝ) : x ^ 2 + b x ≠ 0 := by
      by_cases he : x = 0
      · subst x
        simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
      exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero he) b.nonneg).ne'
    exact (contDiff_id.div_const _).sub (contDiff_const.mul
      ((((contDiff_id.pow 2).add b.contDiff).log h).div_const 2))
  have hf (x : ℝ) (hx : M / 2 < x) : f x = x / 2 - t / (2 * π) * log x := by
    have hx' : 0 < x := by linarith
    unfold f
    rw [b.zero_of_le_dist (x := x) (by rw [Real.dist_eq, sub_zero, abs_of_pos hx']; exact hx.le),
      add_zero, Real.log_pow]
    push_cast
    ring
  have d₁ (x : ℝ) (hx : M / 2 < x) : deriv f x = 1 / 2 - t / (2 * π) * x⁻¹ := by
    have hp : 0 < x := by linarith
    have he : f =ᶠ[𝓝 x] (fun y => y / 2 - t / (2 * π) * log y) := by
      filter_upwards [lt_mem_nhds hx] with y hy using hf y hy
    exact he.deriv_eq.trans (((hasDerivAt_id' x).div_const 2).sub
      ((Real.hasDerivAt_log hp.ne').const_mul (t / (2 * π)))).deriv
  have d₂ (x : ℝ) (hx : M / 2 < x) : deriv (deriv f) x = t / (2 * π * x ^ 2) := by
    have hp : 0 < x := by linarith
    have he : deriv f =ᶠ[𝓝 x] (fun y => 1 / 2 - t / (2 * π) * y⁻¹) := by
      filter_upwards [lt_mem_nhds hx] with y hy using d₁ y hy
    rw [he.deriv_eq, (((hasDerivAt_inv hp.ne').const_mul (t / (2 * π))).const_sub (1 / 2)).deriv]
    field_simp
  have d₃ (x : ℝ) (hx : M / 2 < x) : deriv (deriv (deriv f)) x = -t / (π * x ^ 3) := by
    have hp : 0 < x := by linarith
    have he : deriv (deriv f) =ᶠ[𝓝 x] (fun y => t / (2 * π * y ^ 2)) := by
      filter_upwards [lt_mem_nhds hx] with y hy using d₂ y hy
    rw [he.deriv_eq, ((hasDerivAt_const x t).fun_div
      ((hasDerivAt_pow 2 x).const_mul (2 * π)) (by positivity)).deriv]
    norm_num
    field_simp
  refine ⟨f, hs, fun x hx => hf x (by linarith), fun x hx =>
    ⟨d₂ x (by linarith), d₃ x (by linarith), ?_⟩⟩
  have hp := hM.trans_le hx
  have he : deriv (deriv (deriv f)) =ᶠ[𝓝 x] (fun y => -t / (π * y ^ 3)) := by
    filter_upwards [lt_mem_nhds (show M / 2 < x by linarith)] with y hy using d₃ y hy
  rw [he.deriv_eq, ((hasDerivAt_const x (-t)).fun_div
    ((hasDerivAt_pow 3 x).const_mul π) (by positivity)).deriv]
  norm_num
  field_simp

private lemma first_bounds {M t h y z : ℝ} (hm : 0 < M) (ht : 0 < t) (hh : 0 < h)
    (hy : M ≤ y) (hy' : y ≤ 4 * M) (hz : M ≤ z) (hz' : z ≤ 4 * M) :
    t * h / M / (1024 * M) ≤ -(-h * (t / (2 * π * y ^ 2))) ∧
    -(-h * (t / (2 * π * y ^ 2))) ≤ t * h / M / (2 * M) ∧
    t * h / M / (1024 * M ^ 2) ≤ -h * (-t / (π * z ^ 3)) := by
  have hy₀ := hm.trans_le hy
  have hz₀ := hm.trans_le hz
  have hp : 1 ≤ π := by linarith [Real.pi_gt_three]
  have ha : π * y ^ 2 ≤ 4 * (4 * M) ^ 2 := by gcongr; exact Real.pi_lt_four.le
  have hb : 1 * M ^ 2 ≤ π * y ^ 2 := by gcongr
  have hc : π * z ^ 3 ≤ 4 * (4 * M) ^ 3 := by gcongr; exact Real.pi_lt_four.le
  constructor
  · field_simp
    linarith [sq_nonneg M]
  constructor
  · field_simp
    linarith
  · field_simp
    linarith [show 0 ≤ M ^ 3 by positivity]

private lemma second_bounds {M t h j y z : ℝ} (hm : 0 < M) (ht : 0 < t) (hh : 0 < h)
    (hj : 0 < j) (hy : M ≤ y) (hy' : y ≤ 4 * M) (hz : M ≤ z) (hz' : z ≤ 4 * M) :
    t * h * j / M ^ 2 / (1024 * M) ≤ -(j * h * (-t / (π * y ^ 3))) ∧
    -(j * h * (-t / (π * y ^ 3))) ≤ t * h * j / M ^ 2 / (2 * M) ∧
    t * h * j / M ^ 2 / (1024 * M ^ 2) ≤ j * h * (3 * t / (π * z ^ 4)) := by
  have hy₀ := hm.trans_le hy
  have hz₀ := hm.trans_le hz
  have hp : 2 ≤ π := by linarith [Real.pi_gt_three]
  have ha : π * y ^ 3 ≤ 4 * (4 * M) ^ 3 := by gcongr; exact Real.pi_lt_four.le
  have hb : 2 * M ^ 3 ≤ π * y ^ 3 := by gcongr
  have hc : π * z ^ 4 ≤ 4 * (4 * M) ^ 4 := by gcongr; exact Real.pi_lt_four.le
  constructor
  · field_simp
    linarith [show 0 ≤ M ^ 3 by positivity]
  constructor
  · field_simp
    linarith
  · field_simp
    linarith [show 0 ≤ M ^ 4 by positivity]

private lemma phase_identity {M t : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ≥ M, f x = x / 2 - t / (2 * π) * log x)
    {n : ℕ} (hn : M ≤ n) :
    Complex.exp (2 * π * I * (f n : ℂ)) =
      (-1 : ℂ) ^ n * Complex.exp (-(log n : ℂ) * I * t) := by
  rw [hf n hn, ← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul, ← Complex.exp_add]
  push_cast
  congr 1
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp
  ring

private lemma diff_exp (f : ℝ → ℝ) (h n : ℕ) :
    Complex.exp (2 * π * I * (diff f h n : ℂ)) =
      Complex.exp (2 * π * I * (f n : ℂ)) *
      conj (Complex.exp (2 * π * I * (f (n + h : ℕ) : ℂ))) := by
  rw [diff, ← Complex.exp_conj, ← Complex.exp_add]
  push_cast
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  congr 1
  ring

/-- **Correlations of the alternating logarithmic phase.** Take natural numbers $M≥1$,
$B≤2M$, $1≤h≤M$ and real $t>0$. Write $u_n=(-1)^n n^{-it}$ and $d_n=u_n\overline{u_{n+h}}$.
For $F=th/M≤M$, the sum of $d_n$ on $[M,B)$ has modulus at most $2050M/F$.
For integers $1≤j≤M$ and $G=thj/M^2≤M^2$, the sum of $d_n\overline{d_{n+j}}$ on $[M,B)$
has modulus at most $2050M/G$ when $G≤M$ and $400\sqrt G$ otherwise. -/
public theorem norm_sum_log_differences {M B h : ℕ} (hM : 1 ≤ M) (hB : B ≤ 2 * M)
    (hh : 1 ≤ h) (hhM : h ≤ M) {t : ℝ} (ht : 0 < t) :
    let u (n : ℕ) := (-1 : ℂ) ^ n * Complex.exp (-(log n : ℂ) * I * t)
    let d (n : ℕ) := u n * conj (u (n + h))
    let F := t * h / M
    (F ≤ M → ‖∑ n ∈ Ico M B, d n‖ * F ≤ 2050 * M) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ M →
      let G := t * h * j / (M : ℝ) ^ 2
      let S := ∑ n ∈ Ico M B, d n * conj (d (n + j))
      G ≤ (M : ℝ) ^ 2 → if G ≤ M then ‖S‖ * G ≤ 2050 * M else ‖S‖ ≤ 400 * √G := by
  intro u d F
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hh₁ : (h : ℝ) ≤ M := by exact_mod_cast hhM
  obtain ⟨f, hf, hf₀, hf'⟩ := exists_phase hm t
  have hd : ContDiff ℝ 3 (deriv f) := ContDiff.deriv' hf
  have hdd : ContDiff ℝ 2 (deriv (deriv f)) := ContDiff.deriv' hd
  have h₁ := hf.differentiable (by decide)
  have h₂ := hd.differentiable (by decide)
  have h₃ := hdd.differentiable (by decide)
  have hs : ContDiff ℝ 2 (diff f h) := (smooth_diff hf _).of_le (by decide)
  have he (n : ℕ) (hn : M ≤ n) :
      Complex.exp (2 * π * I * (diff f h n : ℂ)) = d n := by
    rw [diff_exp, phase_identity hf₀ (Nat.cast_le.mpr hn),
      phase_identity hf₀ (Nat.cast_le.mpr (hn.trans (Nat.le_add_right n h)))]
  constructor
  · intro hF
    have hfm : F ≤ (M : ℝ) ^ 2 := hF.trans (le_self_pow₀ (by exact_mod_cast hM) (by decide))
    have H := norm_sum_phase_two_ranges hM hB (by unfold F; positivity : 0 < F) hfm hs (by
      intro x hx
      obtain ⟨y, hy, hy'⟩ := diff_value h₂ hh' x
      obtain ⟨z, hz, hz'⟩ := diff_value h₃ hh' x
      have hym := hx.1.trans hy.1.le
      have hzm := hx.1.trans hz.1.le
      rw [deriv_diff h₁, deriv_diff h₂, hy', hz', (hf' y hym).1, (hf' z hzm).2.1]
      exact first_bounds hm ht hh' hym (by linarith [hx.2, hy.2]) hzm (by linarith [hx.2, hz.2]))
    rw [ite_eq_left hF, sum_congr rfl (fun n hn => he n (mem_Ico.mp hn).1)] at H
    exact H
  intro j hj hjM G S hG
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hj₁ : (j : ℝ) ≤ M := by exact_mod_cast hjM
  have H := norm_sum_phase_two_ranges hM hB (by unfold G; positivity : 0 < G) hG
    (smooth_diff hs j) (by
      intro x hx
      obtain ⟨y, hy, hy'⟩ := diff_twice_value (hd.of_le (by decide)) hh' hj' x
      obtain ⟨z, hz, hz'⟩ := diff_twice_value hdd hh' hj' x
      have hym := hx.1.trans hy.1.le
      have hzm := hx.1.trans hz.1.le
      rw [deriv_diff (hs.differentiable (by decide)), deriv_diff h₁,
        deriv_diff ((smooth_diff hd h).differentiable (by decide)), deriv_diff h₂,
        hy', hz', (hf' y hym).2.1, (hf' z hzm).2.2]
      exact second_bounds hm ht hh' hj' hym (by linarith [hx.2, hy.2]) hzm
        (by linarith [hx.2, hz.2]))
  have hS : ∑ n ∈ Ico M B, Complex.exp (2 * π * I * (diff (diff f h) j n : ℂ)) = S := by
    refine sum_congr rfl fun n hn => ?_
    have hmn := (mem_Ico.mp hn).1
    rw [diff_exp, he n hmn, he (n + j) (by omega)]
  rwa [hS] at H

end

end MetaMathlibExt
