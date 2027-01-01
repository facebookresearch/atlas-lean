/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.XiGrowth
public import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.PSeries
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.PartialFractions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The logarithmic derivative of xi on vertical strips

To the right of one the Gamma factor contributes a series of differences.
Interpolating two bounds for each difference gives a summable majorant times
the square root of the height. Under RH a disk estimate extends the bound to
any closed strip between the critical line and the line of real part three.
-/

open Complex ArithmeticFunction Filter Metric Topology

namespace RiemannXi

variable {s : ℂ}

/-- The paired term of the digamma series arising from the Gamma factor of xi.
The index starts at zero. -/
@[expose] public noncomputable def gammaTerm (j : ℕ) (s : ℂ) : ℂ :=
  1 / (2 * (j + 1 : ℂ)) - 1 / (2 * (j + 1 : ℂ) + s)

private theorem hasSum_gammaTerm (hs : 0 < s.re) :
    HasSum (fun j => gammaTerm j s)
      ((digamma (s / 2 + 1) + Real.eulerMascheroniConstant) / 2) := by
  have h := (hasSum_digamma_series (s / 2 + 1) (by
    rw [add_re, div_ofNat_re, one_re]; linarith)).div_const 2
  apply h.congr_fun
  intro j
  unfold gammaTerm digammaSeriesTerm
  rw [sub_div, div_div, div_div]
  congr 2 <;> ring

/-- For real part greater than one, the logarithmic derivative of xi is the sum of a pole
term, a constant, the paired digamma series and the negative of the von Mangoldt Dirichlet
series. This follows from `MetaMathlibExt.logDeriv_riemannXi_eq` by expanding the digamma
function and the logarithmic derivative of zeta. -/
public theorem logDeriv_riemannXi_eq_series (hs : 1 < s.re) :
    logDeriv riemannXi s =
      1 / (s - 1) - ((Real.log Real.pi : ℂ) + Real.eulerMascheroniConstant) / 2 +
        (∑' j, gammaTerm j s) - LSeries (fun n => (Λ n : ℂ)) s := by
  have hpos : 0 < s.re := by linarith
  rw [MetaMathlibExt.logDeriv_riemannXi_eq hs, (hasSum_gammaTerm hpos).tsum_eq,
    LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  ring

private theorem norm_diff_le {a : ℝ} (ha : 0 < a) (hs : 0 < s.re) :
    ‖1 / (a : ℂ) - 1 / (a + s)‖ ≤ 1 / a ∧
      ‖1 / (a : ℂ) - 1 / (a + s)‖ ≤ ‖s‖ / a ^ 2 := by
  have hu : a ≤ ‖(a : ℂ) + s‖ := by
    apply le_trans _ (re_le_norm _)
    rw [add_re, ofReal_re]
    linarith
  have hv : ‖s‖ ≤ ‖(a : ℂ) + s‖ := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), Complex.sq_norm, Complex.sq_norm,
      normSq_apply, normSq_apply, add_re, ofReal_re, add_im, ofReal_im, zero_add]
    nlinarith
  have hp := ha.trans_le hu
  rw [div_sub_div _ _ (ofReal_ne_zero.mpr ha.ne') (norm_pos_iff.mp hp),
    one_mul, mul_one, add_sub_cancel_left, norm_div, norm_mul, norm_real,
    Real.norm_eq_abs, abs_of_pos ha]
  constructor
  · rw [div_le_div_iff₀ (by positivity) ha, one_mul, mul_comm]
    gcongr
  · rw [sq]
    gcongr

/-- There exists a nonnegative summable sequence `b` such that for every natural number `j`
and every `s` with `re s = 3`, `‖gammaTerm j s‖ ≤ b j √(3 + |im s|)`. -/
public theorem exists_summable_gammaTerm_bound :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ j : ℕ, 0 ≤ b j ∧
      ∀ s : ℂ, s.re = 3 → ‖gammaTerm j s‖ ≤ b j * Real.sqrt (3 + |s.im|) := by
  let b (j : ℕ) := 1 / ((j : ℝ) + 1) ^ (3 / 2 : ℝ)
  have hb : Summable b := by
    have h := Real.summable_one_div_nat_rpow.mpr (show 1 < (3 / 2 : ℝ) by norm_num)
    simpa [b] using (summable_nat_add_iff 1).mpr h
  refine ⟨b, hb, fun j => ⟨by unfold b; positivity, fun s hs => ?_⟩⟩
  let a := (j : ℝ) + 1
  have ha : 0 < a := by unfold a; positivity
  have hterm : gammaTerm j s = 1 / (↑(2 * a : ℝ) : ℂ) - 1 / (↑(2 * a : ℝ) + s) := by
    simp [gammaTerm, a]
  rw [hterm]
  obtain ⟨h1, h2⟩ := norm_diff_le (a := 2 * a) (by positivity) (s := s) (by linarith)
  have hle : ‖s‖ ≤ 3 + |s.im| := by simpa [hs] using norm_le_abs_re_add_abs_im s
  have hb2 : (b j) ^ 2 = 1 / a ^ 3 := by
    change (1 / a ^ (3 / 2 : ℝ)) ^ 2 = _
    rw [div_pow, one_pow, ← Real.rpow_mul_natCast ha.le]
    norm_num
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by unfold b; positivity) (by positivity))).mp
  rw [mul_pow, hb2, Real.sq_sqrt (by positivity), sq]
  apply (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans
  calc
    _ ≤ 1 / a * ((3 + |s.im|) / a ^ 2) := by gcongr <;> linarith
    _ = _ := by field_simp

private theorem logDeriv_le_three :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re = 3 →
      ‖logDeriv riemannXi s‖ ≤ C * Real.sqrt (3 + |s.im|) := by
  obtain ⟨b, hb, he⟩ := exists_summable_gammaTerm_bound
  let A := ((Real.log Real.pi : ℂ) + Real.eulerMascheroniConstant) / 2
  let v := fun n : ℕ => (Λ n : ℂ)
  let B := ∑' n, ‖LSeries.term v 3 n‖
  have hb0 : 0 ≤ ∑' j, b j := tsum_nonneg (fun j => (he j).1)
  have hB : 0 ≤ B := tsum_nonneg (fun _ => norm_nonneg _)
  refine ⟨1 + ‖A‖ + (∑' j, b j) + B, by positivity, ?_⟩
  intro s hs
  have hs' : 1 < s.re := by linarith
  have hv : Summable (LSeries.term v s) := LSeriesSummable_vonMangoldt hs'
  have hL : ‖LSeries v s‖ ≤ B := by
    apply (norm_tsum_le_tsum_norm hv.norm).trans
    apply le_of_eq
    exact tsum_congr fun n => by simp [LSeries.norm_term_eq, hs]
  have hsum := (hasSum_gammaTerm (s := s) (by linarith)).summable.norm
  have hterm : ‖∑' j, gammaTerm j s‖ ≤ (∑' j, b j) * Real.sqrt (3 + |s.im|) := by
    rw [← hb.tsum_mul_right]
    exact (norm_tsum_le_tsum_norm hsum).trans
      (hsum.tsum_le_tsum (fun j => (he j).2 s hs) (hb.mul_right _))
  have hpole : ‖1 / (s - 1)‖ ≤ 1 := by
    have hu : 1 ≤ ‖s - 1‖ := by
      apply le_trans _ (re_le_norm _)
      rw [sub_re, one_re, hs]
      norm_num
    rw [norm_div, norm_one, div_le_iff₀ (by linarith), one_mul]
    exact hu
  have hsqrt : 1 ≤ Real.sqrt (3 + |s.im|) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [abs_nonneg s.im])
  rw [logDeriv_riemannXi_eq_series hs', add_mul, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      ((add_le_add_left hpole ‖A‖).trans (le_mul_of_one_le_right (by positivity) hsqrt))) hterm))
    (hL.trans (le_mul_of_one_le_right hB hsqrt)))

/-- Under RH the logarithmic derivative of xi is holomorphic at each point to
the right of the critical line. -/
public theorem differentiableAt_logDeriv_riemannXi (hRH : RiemannHypothesis)
    (hs : 1 / 2 < s.re) : DifferentiableAt ℂ (logDeriv riemannXi) s :=
  (differentiable_riemannXi.deriv s).div (differentiable_riemannXi s)
    (riemannXi_ne_zero_of_half_lt_re hRH hs)

/-- Under RH, for every `σ > 1/2` there exists `C > 0` such that
`‖logDeriv riemannXi s‖ ≤ C √(3 + |im s|)` whenever `σ ≤ re s ≤ 3`. -/
public theorem logDeriv_riemannXi_bound (hRH : RiemannHypothesis) {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, σ ≤ s.re → s.re ≤ 3 →
      ‖logDeriv riemannXi s‖ ≤ C * Real.sqrt (3 + |s.im|) := by
  obtain ⟨C, hC, hb⟩ := logDeriv_le_three
  have hp : 0 < σ - 1 / 2 := by linarith
  refine ⟨(5 + C * 5) / (σ - 1 / 2), by positivity, ?_⟩
  intro s hs h3
  let a : ℂ := 3 + s.im * I
  let z : ℂ := s - a
  have ha : a.re = 3 := by simp [a]
  have hi : a.im = s.im := by simp [a]
  have hz : ‖z‖ = 3 - s.re := by
    have he : z = (↑(s.re - 3) : ℂ) := by apply Complex.ext <;> simp [z, ha, hi]
    rw [he, norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hball (u : ℂ) (hu : u ∈ ball 0 (5 / 2 : ℝ)) : 1 / 2 < (a + u).re := by
    rw [mem_ball, dist_zero_right] at hu
    rw [add_re, ha]
    linarith [(abs_le.mp (abs_re_le_norm u)).1]
  let g := fun u : ℂ => -logDeriv riemannXi (a + u)
  have hd : DifferentiableOn ℂ g (ball 0 (5 / 2)) := by
    intro u hu
    exact ((differentiableAt_logDeriv_riemannXi hRH (hball u hu)).neg.comp u
      ((hasDerivAt_id' u).const_add a).differentiableAt).differentiableWithinAt
  have hmap : Set.MapsTo g (ball 0 (5 / 2)) {u | u.re ≤ 1} := by
    intro u hu
    change (-logDeriv riemannXi (a + u)).re ≤ 1
    rw [neg_re]
    linarith [logDeriv_riemannXi_re_nonneg hRH (hball u hu)]
  have hgz : ‖g z‖ = ‖logDeriv riemannXi s‖ := by simp [g, z]
  have hg0 : ‖g 0‖ ≤ C * Real.sqrt (3 + |s.im|) := by simpa [g, hi] using hb a ha
  have hsqrt : 1 ≤ Real.sqrt (3 + |s.im|) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [abs_nonneg s.im])
  rw [← hgz]
  apply (borelCaratheodory (by norm_num : (0 : ℝ) < 1) hd hmap (by norm_num)
    (show z ∈ ball 0 (5 / 2 : ℝ) by rw [mem_ball, dist_zero_right]; linarith)).trans
  rw [← add_div, div_mul_eq_mul_div]
  have hden : σ - 1 / 2 ≤ 5 / 2 - ‖z‖ := by linarith
  refine div_le_div₀ (by positivity) ?_ hp hden
  rw [add_mul, mul_right_comm C]
  exact add_le_add (by linarith) (mul_le_mul hg0 (by linarith) (by positivity) (by positivity))

end RiemannXi
