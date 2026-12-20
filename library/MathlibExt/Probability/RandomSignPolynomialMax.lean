/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Probability.RandomSignSequenceShared
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.AbsMax
import MathlibExt.Analysis.CoveringNumbers
import MathlibExt.Probability.PairwiseIndepSLLN
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Maximum of a random `±1` polynomial on the circle (Erdős Problem 523)

Source: T. F. Bloom, Erdős Problems, Problem #523, https://www.erdosproblems.com/523 (status
PROVED). UnsolvedMath record UM-30006916 (`EP-523`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Random signs are any sequence of measurable, independent, almost surely `±1` random variables, each
equal to `1` with probability `1/2`, on an arbitrary probability space. The maximum over the circle
is a supremum over `Metric.sphere 0 1`; `(C + o(1)) √(n log n)` is convergence of the ratio to `C`.
The target asks for some `C`; Halász proved `C = 1`.

For the lower bound, the real Fourier projections at the roots of unity have orthogonal coefficient
vectors. Their truncated exponential moments give a summable second-moment bound for missing all
large projections. For the upper bound, Cauchy's derivative estimate reduces the circle to a net.
The geometric sum for the variance is small away from `±1`; the two exceptional arcs need only a
bounded number of net points. Both estimates are summable on geometric progressions. Applying the
upper-tail estimate to shifted signs controls the intervening partial sums.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomSignPolynomialMaxErdosProblem523Wanted

open MathlibExt.Probability.RandomSignSequenceShared

/-- `max_{|z| = 1} |∑_{k ≤ n} ε k ω z ^ k|`. -/
noncomputable def signPolynomialMax {Ω : Type*} (ε : ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) : ℝ :=
  ⨆ z : Metric.sphere (0 : ℂ) 1, ‖∑ k ∈ Finset.range (n + 1), (ε k ω : ℂ) * (z : ℂ) ^ k‖

open MeasureTheory in
/-- Erdős Problem 523: there is `C > 0` such that for independent uniform random signs `εₖ`,
almost surely `max_{|z| = 1} |∑_{k ≤ n} εₖ z ^ k| = (C + o(1)) √(n log n)`. -/
def randomSignPolynomialMaxAsymptotic : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type) [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (ε : ℕ → Ω → ℝ), IsRandomSignSequence ε →
      ∀ᵐ ω, Filter.Tendsto (fun n : ℕ => signPolynomialMax ε ω n / Real.sqrt (n * Real.log n))
        Filter.atTop (nhds C)

open MeasureTheory ProbabilityTheory Real Finset

private lemma exp_quadratic_sub_quartic_le_cosh (x : ℝ) :
    exp (x ^ 2 / 2 - x ^ 4 / 4) ≤ cosh x := by
  let y := x ^ 2 / 2
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hpos : 0 < 1 + y := by linarith
  have hlog : y - y ^ 2 ≤ log (1 + y) := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos hpos)
    rw [inv_eq_one_div, le_sub_comm, div_le_iff₀ hpos]
    nlinarith [pow_nonneg hy 3]
  have hcosh : 1 + y ≤ cosh x := by
    let u := |x| / 2
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have h1 := pow_le_pow_left₀ hu (self_le_sinh_iff.mpr hu) 2
    have hx : u + u = |x| := by dsimp [u]; ring
    have h2 := Real.cosh_add u u
    rw [hx, cosh_abs] at h2
    have hu2 : 4 * u ^ 2 = x ^ 2 := by dsimp [u]; rw [div_pow, sq_abs]; ring
    dsimp [y]
    nlinarith [cosh_sq_sub_sinh_sq u]
  calc
    exp (x ^ 2 / 2 - x ^ 4 / 4) = exp (y - y ^ 2) := by dsimp [y]; congr 1; ring
    _ ≤ exp (log (1 + y)) := exp_le_exp.mpr hlog
    _ = 1 + y := exp_log hpos
    _ ≤ cosh x := hcosh

private noncomputable def weighted {Ω : Type*} (ε : ℕ → Ω → ℝ) (s : Finset ℕ)
    (a : ℕ → ℝ) (ω : Ω) : ℝ := ∑ k ∈ s, a k * ε k ω

private noncomputable def tilt (t x : ℝ) := exp (t * x - t ^ 2 / 2)

private lemma tilt_eq (t x : ℝ) : tilt t x = exp (-(t ^ 2) / 2) * exp (t * x) := by
  rw [← exp_add, tilt]; congr 1; ring

private lemma tilt_pos (t x : ℝ) : 0 < tilt t x := exp_pos _

private noncomputable def window {Ω : Type*} (t K : ℝ) (X : Ω → ℝ) (ω : Ω) :=
  ({ω | t - K ≤ X ω ∧ X ω ≤ t + K} : Set Ω).indicator (fun ω => tilt t (X ω)) ω

private lemma window_bounds {Ω : Type*} {X : Ω → ℝ} (t K : ℝ) (ω : Ω) :
    0 ≤ window t K X ω ∧ window t K X ω ≤ tilt t (X ω) := by
  classical
  unfold window Set.indicator
  split <;> simp [(tilt_pos _ _).le]

private lemma window_meas {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    (hm : Measurable X) (t K : ℝ) : Measurable (window t K X) :=
  ((Real.continuous_exp.measurable.comp ((measurable_const.mul hm).sub_const _))).indicator
    ((measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const))

private lemma window_cap {Ω : Type*} {X : Ω → ℝ} {t : ℝ} (ht : 0 ≤ t) (K : ℝ) (ω : Ω) :
    window t K X ω ≤ tilt t (t + K) := by
  classical
  unfold window Set.indicator
  split
  next h =>
    exact exp_le_exp.mpr (sub_le_sub_right (mul_le_mul_of_nonneg_left h.2 ht) _)
  next => exact (tilt_pos _ _).le

-- Removing the two tails of the tilted moment costs at most two Gaussian tails.
private lemma window_loss {Ω : Type*} {t K : ℝ} (hK : 0 ≤ K) (X : Ω → ℝ) (ω : Ω) :
    tilt t (X ω) ≤ window t K X ω + exp (-(K ^ 2) / 2) *
      (tilt (t + K) (X ω) + tilt (t - K) (X ω)) := by
  classical
  have h1 := tilt_pos (t + K) (X ω)
  have h2 := tilt_pos (t - K) (X ω)
  have h3 := exp_pos (-(K ^ 2) / 2)
  unfold window Set.indicator
  split
  next => linarith [mul_pos h3 (add_pos h1 h2)]
  next hw =>
    simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hw
    rw [zero_add, mul_add]
    rcases hw with lo | hi
    · apply le_add_of_nonneg_of_le (mul_nonneg h3.le h1.le)
      rw [tilt, tilt, ← exp_add, exp_le_exp]
      nlinarith [mul_nonneg hK (sub_nonneg.mpr lo.le)]
    · apply le_add_of_le_of_nonneg _ (mul_nonneg h3.le h2.le)
      rw [tilt, tilt, ← exp_add, exp_le_exp]
      nlinarith [mul_nonneg hK (sub_nonneg.mpr hi.le)]

private noncomputable def angle (N q : ℕ) : ℝ := (2 * π / N) * q

private noncomputable def tone (N q k : ℕ) : ℝ := cos (angle N q * k)

private lemma tone_as_re (N q k : ℕ) : tone N q k =
    ((Complex.exp ((angle N q : ℂ) * Complex.I)) ^ k).re := by
  rw [← Complex.exp_nat_mul, tone, ← Complex.exp_ofReal_mul_I_re]
  congr 2; push_cast; ring

private lemma tone_sum_zero {N q : ℕ} (hq : 0 < q) (hlt : q < N) :
    ∑ k ∈ range N, tone N q k = 0 := by
  let ζ := Complex.exp (2 * (π : ℂ) * Complex.I / N)
  have hz : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N (by omega)
  have he : Complex.exp ((angle N q : ℂ) * Complex.I) = ζ ^ q := by
    rw [← Complex.exp_nat_mul]; congr 1; unfold angle; push_cast; ring
  have hne : ζ ^ q ≠ 1 := fun h => hlt.not_ge (Nat.le_of_dvd hq ((hz.pow_eq_one_iff_dvd q).mp h))
  have hone : (ζ ^ q) ^ N = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  simp_rw [tone_as_re, he]
  rw [← Complex.re_sum, geom_sum_eq hne, hone]; simp

private lemma tone_covariance {N p q : ℕ} (hpos : 0 < p) (hpq : p ≤ q) (hs : p + q < N) :
    ∑ k ∈ range N, tone N p k * tone N q k = (if p = q then N / 2 else 0 : ℝ) := by
  have ht k : 2 * (tone N p k * tone N q k) = tone N (q - p) k + tone N (q + p) k := by
    have h := Real.two_mul_cos_mul_cos (angle N q * (k : ℝ)) (angle N p * (k : ℝ))
    have hadd : angle N (q + p) * k = angle N q * k + angle N p * k := by
      unfold angle; push_cast; ring
    have hsub : angle N (q - p) * k = angle N q * k - angle N p * k := by
      unfold angle; rw [Nat.cast_sub hpq]; ring
    unfold tone; rw [hadd, hsub]; linarith only [h]
  have H := congrArg (fun f : ℕ → ℝ => ∑ k ∈ range N, f k) (funext ht)
  change (∑ k ∈ range N, 2 * (tone N p k * tone N q k)) = _ at H
  simp only [← mul_sum, sum_add_distrib] at H
  rw [tone_sum_zero (q := q + p) (by omega) (by omega), add_zero] at H
  by_cases h : p = q
  · subst q
    have he k : tone N 0 k = 1 := by simp [tone, angle]
    simp only [Nat.sub_self, he, sum_const, card_range, nsmul_eq_mul, mul_one] at H
    rw [ite_eq_left rfl]; linarith
  · rw [ite_eq_right h]
    rw [tone_sum_zero (q := q - p) (by omega) (by omega)] at H
    linarith

private noncomputable def row (N j k : ℕ) : ℝ := √(2 / N) * tone N j k

private lemma row_norm {N j : ℕ} (hj : 0 < j) (hn : j + j < N) :
    ∑ k ∈ range N, row N j k ^ 2 = 1 := by
  have h0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have h := tone_covariance hj (le_refl j) hn
  simp only [ite_true, ← sq] at h
  simp_rw [row, mul_pow, ← mul_sum, h, sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / N)]
  field_simp

private lemma row_orthogonal {N i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hne : i ≠ j)
    (hs : i + j < N) : ∑ k ∈ range N, row N i k * row N j k = 0 := by
  have H : ∑ k ∈ range N, tone N i k * tone N j k = 0 := by
    rcases le_total i j with h | h
    · simpa [hne] using tone_covariance hi h hs
    · simpa only [ite_eq_right (Ne.symm hne), mul_comm (tone N j _) (tone N i _)] using
        tone_covariance hj h (show j + i < N by omega)
  have he k : row N i k * row N j k = (√(2 / N) : ℝ) ^ 2 * (tone N i k * tone N j k) := by
    unfold row; ring
  simp only [he, ← mul_sum, H, mul_zero]

private lemma row_fourth {N j : ℕ} (hj : 0 < j) (hn : j + j < N) :
    ∑ k ∈ range N, row N j k ^ 4 ≤ 2 / (N : ℝ) := by
  have he k : row N j k ^ 2 ≤ 2 / (N : ℝ) := by
    rw [row, mul_pow, sq_sqrt (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (by
      have ht := abs_cos_le_one (angle N j * (k : ℝ))
      simpa [tone] using pow_le_pow_left₀ (abs_nonneg _) ht 2)
  calc
    _ ≤ ∑ k ∈ range N, (2 / (N : ℝ)) * row N j k ^ 2 := sum_le_sum fun k _ => by
      convert mul_le_mul_of_nonneg_right (he k) (sq_nonneg (row N j k)) using 1; ring
    _ = _ := by rw [← mul_sum, row_norm hj hn, mul_one]

private lemma tone_le_max {Ω : Type*} (ε : ℕ → Ω → ℝ) (ω : Ω) (n j : ℕ) :
    weighted ε (range (n + 1)) (tone (n + 1) j) ω ≤ signPolynomialMax ε ω n := by
  let z := Complex.exp ((angle (n + 1) j : ℂ) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let z' : Metric.sphere (0 : ℂ) 1 :=
    ⟨z, by simpa only [Metric.mem_sphere, dist_zero_right] using hz⟩
  let v (w : Metric.sphere (0 : ℂ) 1) :=
    ∑ k ∈ range (n + 1), (ε k ω : ℂ) * (w : ℂ) ^ k
  have hbound : BddAbove (Set.range (fun w => ‖v w‖)) := by
    refine ⟨∑ k ∈ range (n + 1), |ε k ω|, ?_⟩
    rintro _ ⟨w, rfl⟩
    have hw : ‖(w : ℂ)‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using w.property
    refine (norm_sum_le ..).trans (sum_le_sum fun k _ => ?_)
    simp [norm_pow, hw, Real.norm_eq_abs]
  calc
    _ = (v z').re := by
      simp only [v, Complex.re_sum, Complex.re_ofReal_mul, weighted, tone_as_re, z', z, mul_comm]
    _ ≤ ‖v z'‖ := Complex.re_le_norm _
    _ ≤ _ := le_ciSup hbound z'

private noncomputable def evalPoly (n : ℕ) (a : ℕ → ℂ) (z : ℂ) :=
  ∑ k ∈ range (n + 1), a k * z ^ k

private lemma ball_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) {M : ℝ}
    (hb : ∀ z, ‖z‖ = 1 → ‖f z‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖f z‖ ≤ M := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball (x := (0 : ℂ))
    (r := 1)) hf.diffContOnCl
  · intro w hw; apply hb; simpa [frontier_ball (0 : ℂ) one_ne_zero] using hw
  · simpa [closure_ball (0 : ℂ) one_ne_zero] using hz

private lemma reverse_eval (n : ℕ) (a : ℕ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    z ^ n * (∑ k ∈ range (n + 1), a k * (z⁻¹) ^ (n - k)) = evalPoly n a z := by
  rw [mul_sum]; apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  calc
    _ = a k * (z ^ (n - k) * z ^ k * (z ^ (n - k))⁻¹) := by
      rw [← pow_add, Nat.sub_add_cancel hk', inv_pow]; ring
    _ = a k * z ^ k := by field_simp

private lemma outer_bound {n : ℕ} {a : ℕ → ℂ} {M : ℝ}
    (hb : ∀ z, ‖z‖ = 1 → ‖evalPoly n a z‖ ≤ M) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖evalPoly n a z‖ ≤ ‖z‖ ^ n * M := by
  let Q := fun w : ℂ => ∑ k ∈ range (n + 1), a k * w ^ (n - k)
  have hQ : Differentiable ℂ Q := by dsimp [Q]; fun_prop
  have hQB (w : ℂ) (hw : ‖w‖ = 1) : ‖Q w‖ ≤ M := by
    have hw' : ‖w⁻¹‖ = 1 := by simp [hw]
    have hne : w⁻¹ ≠ 0 := norm_pos_iff.mp (hw' ▸ one_pos)
    have h := hb _ hw'
    rw [← reverse_eval n a hne, norm_mul, norm_pow, hw', one_pow, one_mul, inv_inv] at h
    exact h
  have hne : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz)
  rw [← reverse_eval n a hne, norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left (ball_bound hQ hQB ?_) (by positivity)
  rw [norm_inv]; exact inv_le_one_of_one_le₀ hz

-- Cauchy's one-derivative estimate on disks of radius 1/n, applied also inside the circle.
private lemma eval_lipschitz {n : ℕ} (hn : 0 < n) (a : ℕ → ℂ) {M : ℝ}
    (hb : ∀ z, ‖z‖ = 1 → ‖evalPoly n a z‖ ≤ M) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖evalPoly n a z - evalPoly n a w‖ ≤ (exp 1 * n * M) * ‖z - w‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 1 (by simp))
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hF : Differentiable ℂ (evalPoly n a) := by unfold evalPoly; fun_prop
  have hpow : (1 + (n : ℝ)⁻¹) ^ n ≤ exp 1 := by
    have H := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ)⁻¹ + 1) (add_one_le_exp (n : ℝ)⁻¹) n
    rwa [add_comm, ← exp_nat_mul, mul_inv_cancel₀ hn'.ne'] at H
  have hB (u : ℂ) (hu : ‖u‖ ≤ 1 + (n : ℝ)⁻¹) : ‖evalPoly n a u‖ ≤ exp 1 * M := by
    rcases le_total ‖u‖ 1 with h | h
    · exact (ball_bound hF hb h).trans (le_mul_of_one_le_left hM (one_le_exp (by norm_num)))
    · exact (outer_bound hb h).trans (mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (norm_nonneg _) hu n).trans hpow) hM)
  have hder (v : ℂ) (hv : v ∈ Metric.closedBall 0 1) : ‖deriv (evalPoly n a) v‖ ≤ exp 1*n*M := by
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := v) (inv_pos.mpr hn')
      hF.diffContOnCl (fun u hu => hB u (by
        have H : ‖u - v‖ = (n : ℝ)⁻¹ := by simpa only [Metric.mem_sphere, dist_eq_norm] using hu
        have Hv : ‖v‖ ≤ 1 := by simpa using hv
        linarith [norm_sub_norm_le u v]))
    calc _ ≤ _ := h
         _ = _ := by rw [div_inv_eq_mul]; ring
  exact Convex.norm_image_sub_le_of_norm_deriv_le (fun v _ => hF v)
    hder (convex_closedBall (0 : ℂ) 1) (by simpa using hw) (by simpa using hz)

-- For a projection in direction v, the entire loss relative to variance N/2 is a geometric sum.
private lemma projection_energy {z v : ℂ} (hz : ‖z‖ = 1) (hv : ‖v‖ ≤ 1) (N : ℕ)
    (hne : z ^ 2 ≠ 1) :
    ∑ k ∈ range N, (v * z ^ k).re ^ 2 ≤ N / 2 + 1 / ‖z ^ 2 - 1‖ := by
  have hpt (w : ℂ) : 2 * w.re ^ 2 = ‖w‖ ^ 2 + (w ^ 2).re := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq w, Complex.mul_re]; ring
  have he k : 2 * (v * z ^ k).re ^ 2 = ‖v‖ ^ 2 + ((v ^ 2) * (z ^ 2) ^ k).re := by
    rw [hpt, norm_mul, norm_pow, hz, one_pow, mul_one, mul_pow, ← pow_mul, ← pow_mul,
      Nat.mul_comm k]
  have hsum := congrArg (fun f : ℕ → ℝ => ∑ k ∈ range N, f k) (funext he)
  change (∑ k ∈ range N, 2 * (v * z ^ k).re ^ 2) = _ at hsum
  simp only [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hsum
  rw [← Complex.re_sum, ← mul_sum] at hsum
  have hden : 0 < ‖z ^ 2 - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hgeo : ‖∑ k ∈ range N, (z ^ 2) ^ k‖ ≤ 2 / ‖z ^ 2 - 1‖ := by
    rw [geom_sum_eq hne, norm_div]
    refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) hden.le
    norm_num [norm_pow, hz]
  have hv2 : ‖v‖ ^ 2 ≤ 1 := (pow_le_one₀ (norm_nonneg v) hv)
  have he' := (Complex.re_le_norm ((v ^ 2) * ∑ k ∈ range N, (z ^ 2) ^ k)).trans_eq (norm_mul ..)
  rw [norm_pow] at he'
  have hb := he'.trans ((mul_le_of_le_one_left (norm_nonneg _) hv2).trans hgeo)
  rw [div_eq_mul_inv 2] at hb
  rw [one_div]
  linarith [mul_le_mul_of_nonneg_left hv2 (Nat.cast_nonneg (α := ℝ) N)]

private lemma unit_poly_bound {Ω : Type*} (ε : ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) {z : ℂ}
    (hz : ‖z‖ = 1) : ‖evalPoly n (fun k => ε k ω) z‖ ≤ signPolynomialMax ε ω n := by
  let f (w : Metric.sphere (0 : ℂ) 1) := ‖evalPoly n (fun k => ε k ω) w‖
  have hb : BddAbove (Set.range f) := by
    refine ⟨∑ k ∈ range (n + 1), |ε k ω|, ?_⟩
    rintro _ ⟨w, rfl⟩
    have hw : ‖(w : ℂ)‖ = 1 := by simp
    refine (norm_sum_le ..).trans (sum_le_sum fun k _ => ?_)
    simp [norm_pow, hw, Real.norm_eq_abs]
  exact le_ciSup hb (⟨z, by simpa using hz⟩ : Metric.sphere (0 : ℂ) 1)

private lemma projected_eval {Ω : Type*} (ε : ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) (v z : ℂ) :
    (v * evalPoly n (fun k => ε k ω) z).re =
      weighted ε (range (n + 1)) (fun k => (v * z ^ k).re) ω := by
  simp only [evalPoly, mul_sum, Complex.re_sum, weighted]
  apply sum_congr rfl
  intro k _
  rw [mul_left_comm, Complex.re_ofReal_mul, mul_comm]

private lemma disk_net {r : ℝ} (hr : 0 < r) : ∃ C : Finset ℂ,
    (∀ w ∈ C, ‖w‖ ≤ 1) ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → ∃ w ∈ C, ‖z - w‖ ≤ r) ∧
      (C.card : ℝ) ≤ (1 + 2 / r) ^ 2 := by
  classical
  let e := Complex.orthonormalBasisOneI.repr
  obtain ⟨D, hD, hnet, hcard⟩ := euclidean_ball_net (m := 2) zero_le_one hr
  refine ⟨D.map e.symm.toEquiv.toEmbedding, ?_, ?_, ?_⟩
  · intro w hw; obtain ⟨x, hx, rfl⟩ := mem_map.mp hw
    change ‖e.symm x‖ ≤ 1; rw [e.symm.norm_map]; exact hD x hx
  · intro z hz
    obtain ⟨x, hx, h⟩ := hnet (e z) (by rwa [e.norm_map])
    refine ⟨e.symm x, mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
    rwa [← dist_eq_norm, ← e.dist_map, e.apply_symm_apply]
  · simpa using hcard

private lemma grid_control {Ω : Type*} (ε : ℕ → Ω → ℝ) (ω : Ω) {n : ℕ} (hn : 0 < n)
    {U V : Finset ℂ} {r d B : ℝ} (hd : d < 1)
    (hu : ∀ z, ‖z‖ = 1 → ∃ w ∈ U, ‖w‖ ≤ 1 ∧ ‖z - w‖ ≤ r)
    (hv : ∀ y : ℂ, ‖y‖ ≤ 1 → ∃ v ∈ V, ‖y - v‖ ≤ d)
    (hgrid : ∀ w ∈ U, ∀ v ∈ V, weighted ε (range (n + 1)) (fun k => (v * w ^ k).re) ω ≤ B) :
    (1 - exp 1 * n * r) * signPolynomialMax ε ω n ≤ B / (1 - d) := by
  let F := evalPoly n (fun k => (ε k ω : ℂ))
  let M := signPolynomialMax ε ω n
  have hM : 0 ≤ M := (norm_nonneg _).trans (unit_poly_bound ε ω n (z := 1) (by simp))
  have HB (z) (hz : ‖z‖ = 1) : ‖F z‖ ≤ M := unit_poly_bound ε ω n hz
  have hproj (w) (hw : w ∈ U) : ‖F w‖ ≤ B / (1-d) := by
    let u := Complex.exp (-((F w).arg : ℂ) * Complex.I)
    have hu' : ‖u‖ = 1 := by
      change ‖Complex.exp (-((F w).arg : ℂ) * Complex.I)‖ = 1
      simpa only [Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-(F w).arg)
    obtain ⟨v, hvv, hvd⟩ := hv u hu'.le
    have he : u * F w = (‖F w‖ : ℂ) := by
      calc
        _ = u * ((‖F w‖ : ℂ) * Complex.exp (((F w).arg : ℂ) * Complex.I)) :=
          congrArg (u * ·) (Complex.norm_mul_exp_arg_mul_I _).symm
        _ = (‖F w‖ : ℂ) := by
          dsimp only [u]; rw [mul_left_comm, ← Complex.exp_add]; simp [neg_mul]
    have h := Complex.re_le_norm ((u-v) * F w)
    rw [norm_mul, sub_mul, Complex.sub_re, he, Complex.ofReal_re] at h
    have hb := hgrid w hw v hvv
    rw [← projected_eval] at hb
    change (v * F w).re ≤ B at hb
    rw [le_div_iff₀ (sub_pos.mpr hd)]
    nlinarith [mul_le_mul_of_nonneg_right hvd (norm_nonneg (F w))]
  have hmax : M ≤ B / (1-d) + (exp 1 * n * M) * r := by
    apply ciSup_le
    intro z
    have hz : ‖(z : ℂ)‖ = 1 := by simp
    obtain ⟨w, hw, hw1, hdw⟩ := hu _ hz
    have hdiff := eval_lipschitz hn _ HB hz.le hw1
    have hsub := norm_sub_norm_le (F z) (F w)
    change ‖F z - F w‖ ≤ _ at hdiff
    change ‖F z‖ ≤ _
    linarith [hproj w hw, hdiff.trans (mul_le_mul_of_nonneg_left hdw (by positivity))]
  change (1 - exp 1 * n * r) * M ≤ _
  linarith

private lemma unit_circle_net {r : ℝ} (hr : 0 < r) : ∃ U : Finset ℂ,
    (∀ z : ℂ, ‖z‖ = 1 → ∃ w ∈ U, ‖z - w‖ ≤ r) ∧ (U.card : ℝ) ≤ 4 * π / r + 1 := by
  classical
  let phase := fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)
  have lip (s t : ℝ) : ‖phase s - phase t‖ ≤ 2 * |s-t| := by
    have hc : |cos s-cos t| ≤ |s-t| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul s t
    have hs : |sin s-sin t| ≤ |s-t| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul s t
    calc
      _ ≤ |(phase s - phase t).re| + |(phase s - phase t).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ _ := by simp only [phase, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
                    Complex.exp_ofReal_mul_I_im]; linarith
  let q := r / 2
  have hq : 0 < q := by dsimp [q]; positivity
  let L := ⌊(2*π) / q⌋₊
  let w := fun j : ℕ => phase (-π+j*q)
  refine ⟨(range (L+1)).image w, ?_, ?_⟩
  · intro z hz
    let s := z.arg
    have hs0 : 0 ≤ s + π := by dsimp [s]; linarith [Complex.neg_pi_lt_arg z]
    let j := ⌊(s + π)/q⌋₊
    have hj : j ≤ L := Nat.floor_mono <| div_le_div_of_nonneg_right
      (by dsimp [s]; linarith [Complex.arg_le_pi z]) hq.le
    refine ⟨w j, mem_image.mpr ⟨j, mem_range.mpr (by omega), rfl⟩, ?_⟩
    have hl := (le_div_iff₀ hq).mp (Nat.floor_le (div_nonneg hs0 hq.le))
    have hu := (div_lt_iff₀ hq).mp (Nat.lt_floor_add_one ((s+π)/q))
    change (j : ℝ)*q ≤ _ at hl
    change _ < ((j : ℝ)+1)*q at hu
    have he : phase s = z := by simpa [phase,s,hz] using Complex.norm_mul_exp_arg_mul_I z
    rw [← he]; refine (lip _ _).trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ s - (-π+j*q))]
    change _ ≤ r
    dsimp only [q] at hu ⊢; linarith
  · have H := Nat.floor_le (by positivity : 0 ≤ 2*π/q)
    have hc : (((range (L+1)).image w).card : ℝ) ≤ L+1 := by
      exact_mod_cast (card_image_le.trans_eq (card_range (L+1)))
    refine hc.trans ?_; change (⌊2*π / q⌋₊ : ℝ) + 1 ≤ _
    dsimp [q] at H ⊢; linarith [show 2*π/(r/2) = 4*π/r by ring]

-- Replace covering centers by representatives in the set, doubling the covering radius.
private lemma centered_net (A : Set ℂ) (C : Finset ℂ) (r : ℝ)
    (hc : ∀ z ∈ A, ∃ w ∈ C, ‖z - w‖ ≤ r) : ∃ U : Finset ℂ,
    (∀ u ∈ U, u ∈ A) ∧ (∀ z ∈ A, ∃ w ∈ U, ‖z - w‖ ≤ 2 * r) ∧ U.card ≤ C.card := by
  classical
  let B := C.filter (fun w => ∃ z ∈ A, ‖z - w‖ ≤ r)
  have hw (w : ↥B) : ∃ z ∈ A, ‖z - (w : ℂ)‖ ≤ r := (mem_filter.mp w.property).2
  choose f hf hd using hw
  refine ⟨univ.image f, ?_, ?_, ?_⟩
  · intro u hu; obtain ⟨w, _, rfl⟩ := mem_image.mp hu; exact hf w
  · intro z hz; obtain ⟨w, hw, hr⟩ := hc z hz
    let i : ↥B := ⟨w, mem_filter.mpr ⟨hw, z, hz, hr⟩⟩
    refine ⟨f i, mem_image_of_mem _ (mem_univ _), ?_⟩
    have H := norm_sub_le_norm_sub_add_norm_sub z w (f i)
    have H' := hd i
    change ‖f i - w‖ ≤ r at H'
    rw [norm_sub_rev] at H'; linarith
  · refine card_image_le.trans ?_; simpa [B] using (card_filter_le C (fun w => ∃ z ∈ A, ‖z-w‖ ≤ r))

private lemma frequency_nets {N : ℕ} (hN : 0 < N) {d : ℝ} (hd : 0 < d) :
    let r := d / (exp 1 * N)
    let R := 1 / (d * N)
    ∃ U W : Finset ℂ,
      (∀ w ∈ U, ‖w‖ = 1 ∧ R ≤ ‖w ^ 2 - 1‖) ∧ (∀ w ∈ W, ‖w‖ = 1) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ∃ w ∈ U ∪ W, ‖w‖ ≤ 1 ∧ ‖z - w‖ ≤ r) ∧
      (U.card : ℝ) ≤ 8 * π / r + 1 ∧ (W.card : ℝ) ≤ 2 * (1 + 4 * exp 1 / d ^ 2) ^ 2 := by
  classical
  intro r R
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr : 0 < r := by dsimp [r]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  let A := {z : ℂ | ‖z‖ = 1 ∧ R ≤ ‖z^2-1‖}
  let E := {z : ℂ | ‖z‖ = 1 ∧ ‖z^2-1‖ < R}
  obtain ⟨C, hC, hCc⟩ := unit_circle_net (half_pos hr)
  obtain ⟨U, hU, hu, huc⟩ := centered_net A C (r/2) (fun z hz => hC z hz.1)
  obtain ⟨D, _, hD, hDc⟩ := disk_net (div_pos (half_pos hr) hR)
  let centers := fun a : ℂ => D.image (fun w => a + (R : ℂ)*w)
  have near (a z : ℂ) (h : ‖z-a‖ ≤ R) : ∃ w ∈ centers a, ‖z-w‖ ≤ r/2 := by
    have h1 : ‖(z-a)/(R : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_le_one hR]
      exact h
    obtain ⟨w, hw, hdist⟩ := hD _ h1
    refine ⟨_, mem_image_of_mem _ hw, ?_⟩
    have he : z - (a + (R : ℂ)*w) = (R : ℂ) * ((z-a)/(R : ℂ)-w) := by
      field_simp [Complex.ofReal_ne_zero.mpr hR.ne']; ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    linarith [(le_div_iff₀ hR).mp hdist]
  have hcover (z : ℂ) (hz : z ∈ E) : ∃ w ∈ centers 1 ∪ centers (-1), ‖z-w‖ ≤ r/2 := by
    have he : ‖z-1‖ * ‖z-(-1)‖ < R := by
      rw [← norm_mul, show (z-1)*(z-(-1)) = z^2-1 by ring]; exact hz.2
    have hmax : 2 ≤ ‖z-1‖ + ‖z-(-1)‖ := by
      have hh := norm_sub_le_norm_sub_add_norm_sub (1:ℂ) z (-1)
      rw [norm_sub_rev 1 z] at hh
      norm_num at hh
      rw [sub_neg_eq_add]
      exact hh
    by_cases H : 1 ≤ ‖z-(-1)‖
    · obtain ⟨w,hw,hdw⟩ := near 1 z ((le_mul_of_one_le_right (norm_nonneg _) H).trans he.le)
      exact ⟨w, mem_union_left _ hw, hdw⟩
    · have h' : 1 ≤ ‖z-1‖ := by linarith
      obtain ⟨w,hw,hdw⟩ := near (-1) z ((le_mul_of_one_le_left (norm_nonneg _) h').trans he.le)
      exact ⟨w, mem_union_right _ hw, hdw⟩
  obtain ⟨W, hW, hw, hwc⟩ := centered_net E _ (r/2) hcover
  refine ⟨U, W, hU, fun w h => (hW w h).1, ?_, ?_, ?_⟩
  · intro z hz
    rcases le_or_gt R ‖z^2-1‖ with h | h
    · obtain ⟨w, h, hdw⟩ := hu z ⟨hz,h⟩
      exact ⟨w, mem_union_left _ h, (hU w h).1.le, by linarith⟩
    · obtain ⟨w, h, hdw⟩ := hw z ⟨hz,h⟩
      exact ⟨w, mem_union_right _ h, (hW w h).1.le, by linarith⟩
  · refine (Nat.cast_le.mpr huc).trans (hCc.trans_eq ?_); ring
  · have hcent (a : ℂ) : (centers a).card ≤ D.card := card_image_le
    have H : W.card ≤ D.card + D.card := hwc.trans
      ((card_union_le _ _).trans (add_le_add (hcent 1) (hcent (-1))))
    have H' : (W.card : ℝ) ≤ D.card + D.card := by exact_mod_cast H
    have he : 2 / (r/2/R) = 4*exp 1/d^2 := by dsimp [r,R]; field_simp; ring
    rw [he] at hDc; linarith

section Moments

variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {ε : ℕ → Ω → ℝ}

private lemma sign_integral (h : IsRandomSignSequence ε) (k : ℕ) (f : ℝ → ℝ) :
    ∫ ω, f (ε k ω) = (f 1 + f (-1)) / 2 := by
  classical
  let A := {ω | ε k ω = 1}
  have hA : MeasurableSet A := measurableSet_eq_fun (h.1 k) measurable_const
  have hm : volume.real A = 1 / 2 := by
    rw [measureReal_def, h.2.2.2 k]
    norm_num
  calc
    ∫ ω, f (ε k ω) = ∫ ω, A.piecewise (fun _ => f 1) (fun _ => f (-1)) ω := by
      apply integral_congr_ae
      filter_upwards [h.2.2.1 k] with ω hω
      rcases hω with hp | hn <;> norm_num [Set.piecewise, A, *]
    _ = (f 1 + f (-1)) / 2 := by
      rw [integral_piecewise hA (integrable_const _) (integrable_const _),
        setIntegral_const, setIntegral_const, measureReal_compl hA, probReal_univ, hm]
      simp only [smul_eq_mul]; ring

private lemma weighted_mgf (h : IsRandomSignSequence ε) (s : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :
    mgf (weighted ε s a) volume t = ∏ k ∈ s, cosh (t * a k) := by
  let X := fun (k : ℕ) (ω : Ω) => a k * ε k ω
  have hI : iIndepFun X := h.2.1.comp (fun k (x : ℝ) => a k * x)
    (fun _ => measurable_const.mul measurable_id)
  have hM (k : ℕ) : Measurable (X k) := measurable_const.mul (h.1 k)
  have he : weighted ε s a = ∑ k ∈ s, X k := by funext ω; simp [weighted, X]
  rw [he, hI.mgf_sum hM]
  apply prod_congr rfl
  intro k _
  rw [mgf, show (fun ω => exp (t * X k ω)) = (fun ω => (fun x => exp (t * (a k * x))) (ε k ω))
    from rfl, sign_integral h k (fun x => exp (t * (a k * x))), cosh_eq]
  simp

private lemma weighted_mgf_le (h : IsRandomSignSequence ε) (s : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :
    mgf (weighted ε s a) volume t ≤ exp (t ^ 2 * (∑ k ∈ s, a k ^ 2) / 2) := by
  rw [weighted_mgf h]
  calc
    _ ≤ ∏ k ∈ s, exp ((t * a k) ^ 2 / 2) :=
      prod_le_prod₀ (fun _ _ => (cosh_pos _).le) (fun _ _ => cosh_le_exp_half_sq _)
    _ = _ := by
      rw [← exp_sum, mul_sum, sum_div]
      congr 1
      apply sum_congr rfl
      intro k _
      ring

private lemma weighted_mgf_ge (h : IsRandomSignSequence ε) (s : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :
    exp (t ^ 2 * (∑ k ∈ s, a k ^ 2) / 2 - t ^ 4 * (∑ k ∈ s, a k ^ 4) / 4) ≤
      mgf (weighted ε s a) volume t := by
  rw [weighted_mgf h]
  calc
    _ = ∏ k ∈ s, exp ((t * a k) ^ 2 / 2 - (t * a k) ^ 4 / 4) := by
      rw [← exp_sum, mul_sum, mul_sum, sum_div, sum_div, ← sum_sub_distrib]
      congr 1
      apply sum_congr rfl
      intro k _
      ring
    _ ≤ _ := prod_le_prod₀ (fun _ _ => (exp_pos _).le)
      (fun _ _ => exp_quadratic_sub_quartic_le_cosh _)

omit [IsProbabilityMeasure (volume : Measure Ω)] in
private lemma weighted_measurable (h : IsRandomSignSequence ε) (s : Finset ℕ) (a : ℕ → ℝ) :
    Measurable (weighted ε s a) := by
  unfold weighted
  exact Finset.measurable_fun_sum _ fun k _ => measurable_const.mul (h.1 k)

private lemma weighted_exp_integrable (h : IsRandomSignSequence ε) (s : Finset ℕ) (a : ℕ → ℝ)
    (t : ℝ) : Integrable (fun ω => exp (t * weighted ε s a ω)) := by
  apply integrable_exp_mul_of_mem_Icc (weighted_measurable h s a).aemeasurable
    (a := -(∑ k ∈ s, |a k|)) (b := ∑ k ∈ s, |a k|)
  filter_upwards [ae_all_iff.mpr h.2.2.1] with ω hω
  apply abs_le.mp
  refine (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ => ?_)
  rcases hω k with hp | hn <;> simp [*]

private lemma weighted_tail (h : IsRandomSignSequence ε) (s : Finset ℕ) (a : ℕ → ℝ)
    {u t : ℝ} (ht : 0 ≤ t) :
    volume.real {ω | u ≤ weighted ε s a ω} ≤
      exp (-t * u + t ^ 2 * (∑ k ∈ s, a k ^ 2) / 2) := by
  calc
    _ ≤ exp (-t * u) * mgf (weighted ε s a) volume t :=
      measure_ge_le_exp_mul_mgf u ht (weighted_exp_integrable h s a t)
    _ ≤ exp (-t * u) * exp (t ^ 2 * (∑ k ∈ s, a k ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left (weighted_mgf_le h s a t) (exp_pos _).le
    _ = _ := (exp_add _ _).symm

private lemma tilt_integrable (h : IsRandomSignSequence ε) (s : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :
    Integrable (fun ω => tilt t (weighted ε s a ω)) := by
  simp_rw [tilt_eq]
  exact (weighted_exp_integrable h s a t).const_mul _

private lemma tilt_mean (h : IsRandomSignSequence ε) (s : Finset ℕ) (a : ℕ → ℝ) (t : ℝ)
    (ha : ∑ k ∈ s, a k ^ 2 = 1) :
    let E := ∫ ω, tilt t (weighted ε s a ω)
    1 - t ^ 4 * (∑ k ∈ s, a k ^ 4) / 4 ≤ E ∧ E ≤ 1 := by
  dsimp only
  simp_rw [tilt_eq]
  rw [integral_const_mul]
  change _ ≤ _ * mgf _ _ _ ∧ _
  have hup := weighted_mgf_le h s a t
  have hlo := weighted_mgf_ge h s a t
  rw [ha, mul_one] at hup hlo
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo (exp_pos _).le)
    rw [← exp_add]
    convert add_one_le_exp (-(t ^ 4 * (∑ k ∈ s, a k ^ 4) / 4)) using 1 <;> ring_nf
  · refine (mul_le_mul_of_nonneg_left hup (exp_pos _).le).trans_eq ?_
    rw [← exp_add, show -(t ^ 2) / 2 + t ^ 2 / 2 = 0 by ring, exp_zero]

private lemma window_mean (h : IsRandomSignSequence ε) (s : Finset ℕ) (a : ℕ → ℝ)
    (t K : ℝ) (hK : 0 ≤ K) (ha : ∑ k ∈ s, a k ^ 2 = 1) :
    let X := weighted ε s a
    let E := ∫ ω, window t K X ω
    1 - (t ^ 4 * (∑ k ∈ s, a k ^ 4) / 4 + 2 * exp (-(K ^ 2) / 2)) ≤ E ∧ E ≤ 1 := by
  dsimp only
  let X := weighted ε s a
  have hti (u : ℝ) : Integrable (fun ω => tilt u (X ω)) := tilt_integrable h s a u
  have hwi : Integrable (window t K X) := (hti t).mono'
    (window_meas (weighted_measurable h s a) t K).aestronglyMeasurable <| ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (window_bounds t K ω).1]
      exact (window_bounds t K ω).2
  constructor
  · have hi := integral_mono (hti t) (hwi.add (((hti (t + K)).add (hti (t - K))).const_mul _))
        (window_loss hK X)
    change (∫ ω, tilt t (X ω)) ≤ ∫ ω, window t K X ω + exp (-(K ^ 2) / 2) *
      (tilt (t + K) (X ω) + tilt (t - K) (X ω)) at hi
    have hj : Integrable (fun ω => exp (-(K ^ 2) / 2) *
        (tilt (t + K) (X ω) + tilt (t - K) (X ω))) := ((hti _).add (hti _)).const_mul _
    rw [integral_add hwi hj, integral_const_mul,
      integral_add (hti (t + K)) (hti (t - K))] at hi
    have hb := mul_le_mul_of_nonneg_left (add_le_add (tilt_mean h s a (t + K) ha).2
      (tilt_mean h s a (t - K) ha).2) (exp_pos (-(K ^ 2) / 2)).le
    dsimp only [X] at hi
    linarith [(tilt_mean h s a t ha).1]
  · exact (integral_mono hwi (hti t) fun ω => (window_bounds t K ω).2).trans
      (tilt_mean h s a t ha).2

private lemma orthogonal_product (h : IsRandomSignSequence ε) (s : Finset ℕ) (a b : ℕ → ℝ)
    (t : ℝ) (hab : ∑ k ∈ s, a k * b k = 0)
    (ha : ∑ k ∈ s, a k ^ 2 = 1) (hb : ∑ k ∈ s, b k ^ 2 = 1) :
    ∫ ω, tilt t (weighted ε s a ω) * tilt t (weighted ε s b ω) ≤ 1 := by
  let c := fun k => a k + b k
  have hcov : ∑ k ∈ s, c k ^ 2 = 2 := by
    have he k : c k ^ 2 = a k ^ 2 + 2 * (a k * b k) + b k ^ 2 := by dsimp [c]; ring
    norm_num [he, sum_add_distrib, ← mul_sum, hab, ha, hb]
  have hadd (ω : Ω) : weighted ε s c ω = weighted ε s a ω + weighted ε s b ω := by
    simp [weighted, c, add_mul, sum_add_distrib]
  have he (ω : Ω) : tilt t (weighted ε s a ω) * tilt t (weighted ε s b ω) =
      exp (-(t ^ 2)) * exp (t * weighted ε s c ω) := by
    rw [tilt, tilt, ← exp_add, ← exp_add, hadd]; congr 1; ring
  simp_rw [he]
  rw [integral_const_mul]
  have hu := weighted_mgf_le h s c t
  rw [hcov, mul_div_cancel_right₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at hu
  refine (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans_eq ?_
  rw [← exp_add, neg_add_cancel, exp_zero]

-- On the event that all the windows vanish, the squared deficit of their sum is exactly m².
private lemma window_failure {m : ℕ} (Y : Fin m → Ω → ℝ) (hm : ∀ i, Measurable (Y i))
    {D q : ℝ} (hb : ∀ i ω, 0 ≤ Y i ω ∧ Y i ω ≤ D)
    (hmean : ∀ i, 1 - q ≤ ∫ ω, Y i ω)
    (hmix : ∀ i j, (∫ ω, Y i ω * Y j ω) ≤ 1 + if i = j then D else 0) :
    (m : ℝ) ^ 2 * volume.real {ω | ∀ i, Y i ω = 0} ≤ 2 * m ^ 2 * q + m * D := by
  classical
  let A := {ω | ∀ i, Y i ω = 0}
  have ha : MeasurableSet A := by
    change MeasurableSet {ω | ∀ i, Y i ω = 0}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun (hm i) measurable_const
  let Z := fun ω => ∑ i, Y i ω
  have hyi (i) : Integrable (Y i) := Integrable.of_bound (hm i).aestronglyMeasurable D <|
    ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hb i ω).1]; exact (hb i ω).2
  have hii (i j) : Integrable (fun ω => Y i ω * Y j ω) :=
    Integrable.of_bound ((hm i).mul (hm j)).aestronglyMeasurable (D * D) <| ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hb i ω).1 (hb j ω).1)]
      exact mul_le_mul (hb i ω).2 (hb j ω).2 (hb j ω).1 ((hb i ω).1.trans (hb i ω).2)
  have hz : Integrable Z := integrable_finsetSum _ fun i _ => hyi i
  have hsq (ω : Ω) : Z ω ^ 2 = ∑ i, ∑ j, Y i ω * Y j ω := by
    simp only [Z, sq, sum_mul, mul_sum]
    exact sum_comm
  have hz2 : Integrable (fun ω => Z ω ^ 2) := by
    simp_rw [hsq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hii i j
  have h1 : (m : ℝ) * (1 - q) ≤ ∫ ω, Z ω := by
    dsimp only [Z]; rw [integral_finsetSum _ (fun i _ => hyi i)]
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => hmean i)
  have h2 : ∫ ω, Z ω ^ 2 ≤ (m : ℝ) ^ 2 + m * D := by
    simp_rw [hsq, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hii i j),
      integral_finsetSum _ (fun j _ => hii _ j)]
    calc
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, (1 + if i = j then D else 0) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hmix i j
      _ = _ := by simp [sum_add_distrib]; ring
  have hdef (ω : Ω) : ((m : ℝ) - Z ω) ^ 2 = (m : ℝ) ^ 2 - (2 * m) * Z ω + Z ω ^ 2 := by ring
  have hdi : Integrable (fun ω => ((m : ℝ) - Z ω) ^ 2) := by
    simp_rw [hdef]; exact ((integrable_const _).sub (hz.const_mul _)).add hz2
  have h3 : (m : ℝ) ^ 2 * volume.real A ≤ ∫ ω, ((m : ℝ) - Z ω) ^ 2 := by
    calc
      _ = ∫ ω, A.indicator (fun _ => (m : ℝ) ^ 2) ω := by
        rw [integral_indicator ha, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := integral_mono ((integrable_const _).indicator ha) hdi fun ω => by
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω]
          have he : Z ω = 0 := by simp [Z, (show ∀ i, Y i ω = 0 from hω)]
          simp [he]
        · rw [Set.indicator_of_notMem hω]; exact sq_nonneg _
  simp_rw [hdef] at h3
  have hlin : Integrable (fun ω => (m : ℝ)^2 - (2*m)*Z ω) :=
    (integrable_const _).sub (hz.const_mul _)
  rw [integral_add hlin hz2, integral_sub (integrable_const ((m : ℝ) ^ 2))
    (hz.const_mul (2*m)), integral_const_mul, integral_const] at h3
  simp only [probReal_univ, one_smul] at h3
  nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) m)]

private lemma orthogonal_family_lower {m : ℕ} (h : IsRandomSignSequence ε)
    (s : Finset ℕ) (a : Fin m → ℕ → ℝ) {t K B : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hnorm : ∀ i, ∑ k ∈ s, a i k ^ 2 = 1) (hfour : ∀ i, ∑ k ∈ s, a i k ^ 4 ≤ B)
    (hort : ∀ i j, i ≠ j → ∑ k ∈ s, a i k * a j k = 0) :
    (m : ℝ) ^ 2 * volume.real {ω | ∀ i, weighted ε s (a i) ω < t - K} ≤
      2 * m ^ 2 * (t ^ 4 * B / 4 + 2 * exp (-(K ^ 2) / 2)) + m * tilt t (t + K) := by
  classical
  let X := fun i => weighted ε s (a i)
  let Y := fun i => window t K (X i)
  let D := tilt t (t + K)
  have hm i : Measurable (Y i) := window_meas (weighted_measurable h s (a i)) _ _
  have hb i ω : 0 ≤ Y i ω ∧ Y i ω ≤ D := ⟨(window_bounds _ _ ω).1, window_cap ht K ω⟩
  have hyi i : Integrable (Y i) := Integrable.of_bound (hm i).aestronglyMeasurable D <|
    ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hb i ω).1]; exact (hb i ω).2
  have hyy i j : Integrable (fun ω => Y i ω * Y j ω) := Integrable.of_bound
    ((hm i).mul (hm j)).aestronglyMeasurable (D * D) <| ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hb i ω).1 (hb j ω).1)]
      exact mul_le_mul (hb i ω).2 (hb j ω).2 (hb j ω).1 (tilt_pos _ _).le
  have hbytes i := window_mean h s (a i) t K hK (hnorm i)
  have hmean i : 1 - (t ^ 4 * B / 4 + 2 * exp (-(K ^ 2) / 2)) ≤ ∫ ω, Y i ω := by
    refine le_trans ?_ (hbytes i).1; gcongr; exact hfour i
  have hmix i j : (∫ ω, Y i ω * Y j ω) ≤ 1 + if i = j then D else 0 := by
    by_cases he : i = j
    · subst j; rw [ite_eq_left rfl]
      have hi := integral_mono (hyy i i) ((hyi i).const_mul D) fun ω =>
        mul_le_mul_of_nonneg_right (hb i ω).2 (hb i ω).1
      rw [integral_const_mul] at hi
      have hm' : ∫ ω, Y i ω ≤ 1 := (hbytes i).2
      linarith [mul_le_mul_of_nonneg_left hm' (show 0 ≤ D from (tilt_pos _ _).le)]
    · rw [ite_eq_right he, add_zero]
      let c := fun k => a i k + a j k
      have hprod (ω : Ω) : tilt t (X i ω) * tilt t (X j ω) =
          exp (-(t ^ 2)) * exp (t * weighted ε s c ω) := by
        have hadd : weighted ε s c ω = X i ω + X j ω := by
          simp [c, X, weighted, add_mul, sum_add_distrib]
        rw [tilt, tilt, ← exp_add, ← exp_add, hadd]; congr 1; ring
      have hti : Integrable (fun ω => tilt t (X i ω) * tilt t (X j ω)) := by
        simp_rw [hprod]; exact (weighted_exp_integrable h s c t).const_mul _
      refine (integral_mono (hyy i j) hti fun ω => ?_).trans
        (orthogonal_product h s (a i) (a j) t (hort _ _ he) (hnorm i) (hnorm j))
      exact mul_le_mul (window_bounds _ _ ω).2 (window_bounds _ _ ω).2 (hb j ω).1 (tilt_pos _ _).le
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg (m : ℝ)))
    (window_failure Y hm hb hmean hmix)
  intro ω hω i
  change window t K (X i) ω = 0
  unfold window; apply Set.indicator_of_notMem
  intro hx; exact (not_le.mpr (hω i)) hx.1

private lemma finite_lower (h : IsRandomSignSequence ε) (n m : ℕ) (hm : m + m < n + 1)
    {t K : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K) :
    (m : ℝ) ^ 2 * volume.real {ω | √(2 / (n + 1 : ℝ)) * signPolynomialMax ε ω n < t - K} ≤
      2 * m ^ 2 * (t ^ 4 * (2 / (n + 1 : ℝ)) / 4 + 2 * exp (-(K ^ 2) / 2)) +
        m * tilt t (t + K) := by
  let a (i : Fin m) := row (n + 1) (i.val + 1)
  have h1 i : ∑ k ∈ range (n + 1), a i k ^ 2 = 1 :=
    row_norm (Nat.succ_pos _) (by have := i.isLt; omega)
  have h2 i : ∑ k ∈ range (n + 1), a i k ^ 4 ≤ 2 / (n + 1 : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      row_fourth (j := i.val + 1) (Nat.succ_pos _) (show i.val + 1 + (i.val + 1) < n + 1 by
        have := i.isLt; omega)
  have h3 i j (hne : i ≠ j) : ∑ k ∈ range (n + 1), a i k * a j k = 0 := by
    apply row_orthogonal (Nat.succ_pos _) (Nat.succ_pos _)
    · exact fun h => hne (Fin.ext (Nat.succ.inj h))
    · have hi := i.isLt; have hj := j.isLt; omega
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg (m : ℝ)))
    (orthogonal_family_lower h _ a ht hK h1 h2 h3)
  intro ω hω i
  have he : weighted ε (range (n + 1)) (a i) ω =
      √(2 / (n + 1 : ℝ)) * weighted ε (range (n + 1)) (tone (n + 1) (i.val + 1)) ω := by
    simp [weighted, a, row, mul_assoc, mul_sum]
  rw [he]; exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (tone_le_max ε ω n (i.val + 1)) (sqrt_nonneg _)) hω

private lemma lower_tail (h : IsRandomSignSequence ε) {m : ℕ} (hm : 0 < m) {d : ℝ}
    (hd : 0 < d) (hd' : d < 1) :
    let N := (4 * m : ℝ)
    volume.real {ω | signPolynomialMax ε ω (4 * m - 1) < (1 - 2 * d) * √(N * log N)} ≤
      4 * (log N) ^ 2 / N + 8 * exp (-(d ^ 2) * log N) := by
  dsimp only
  let N := (4 * m : ℝ)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hN : 0 < N := by dsimp [N]; positivity
  have hN' : 1 ≤ N := by
    dsimp [N]
    have : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hlog := log_nonneg hN'
  let x := √(2 * log N)
  have hx : 0 ≤ x := sqrt_nonneg _
  have hx2 : x ^ 2 = 2 * log N := sq_sqrt (by positivity)
  have hL := finite_lower h (4*m - 1) m (by omega) (t := (1-d)*x) (K := d*x)
    (mul_nonneg (by linarith) hx) (mul_nonneg hd.le hx)
  have hn : ((4 * m - 1 : ℕ) : ℝ) + 1 = N := by
    have H : 4 * m - 1 + 1 = 4 * m := by omega
    dsimp [N]; exact_mod_cast H
  rw [hn] at hL
  let A := {ω | signPolynomialMax ε ω (4 * m - 1) < (1 - 2*d) * √(N * log N)}
  have hsub : A ⊆ {ω | √(2 / N) * signPolynomialMax ε ω (4*m - 1) < (1-d)*x - d*x} := by
    intro ω hω
    change signPolynomialMax ε ω (4*m-1) < (1-2*d)*√(N * log N) at hω
    change √(2/N) * _ < _
    have Hx : √(2 / N) * √(N * log N) = x := by
      rw [← sqrt_mul (by positivity)]; congr 1; field_simp
    calc _ < √(2/N) * ((1-2*d) * √(N * log N)) :=
          mul_lt_mul_of_pos_left hω (sqrt_pos.mpr (by positivity))
         _ = _ := by rw [mul_left_comm, Hx]; ring
  have hp := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := volume) hsub)
    (sq_nonneg (m : ℝ))).trans hL
  have e1 : -((d*x)^2) / 2 = -(d^2) * log N := by rw [mul_pow, hx2]; ring
  have e2 : tilt ((1-d)*x) ((1-d)*x+d*x) = N * exp (-(d^2) * log N) := by
    unfold tilt
    rw [show (1-d)*x*((1-d)*x+d*x) - ((1-d)*x)^2/2 = (1 - d^2)*(x^2/2) by ring,
      hx2, show (1-d^2)*(2*log N/2) = log N + -(d^2)*log N by ring, exp_add, exp_log hN]
  rw [e1, e2] at hp
  have ht : ((1-d)*x)^4 ≤ 4*(log N)^2 := by
    have he := pow_le_pow_left₀ (mul_nonneg (by linarith) hx)
      (mul_le_of_le_one_left hx (by linarith : 1-d ≤ 1)) 4
    refine he.trans_eq ?_; rw [show x^4 = (x^2)^2 by ring, hx2]; ring
  change volume.real A ≤ 4 * (log N)^2 / N + 8 * exp (-(d^2)*log N)
  apply le_of_mul_le_mul_left (a := (m : ℝ)^2) _ (by positivity)
  refine hp.trans ?_
  calc
    _ ≤ 2 * (m : ℝ)^2 * (4*(log N)^2 * (2/N) / 4 + 2*exp (-(d^2)*log N)) +
        m * (N*exp (-(d^2)*log N)) := by gcongr
    _ = _ := by dsimp [N]; field_simp; ring

private lemma lower_geometric (h : IsRandomSignSequence ε) {b : ℕ} (hb : 0 < b) {d : ℝ}
    (hd : 0 < d) (hd' : d < 1) :
    ∀ᵐ ω, ∀ᶠ r : ℕ in Filter.atTop, let N := 4 * (b * 2 ^ r)
      (1 - 2 * d) * √((N : ℝ) * log N) ≤ signPolynomialMax ε ω (N - 1) := by
  let C := (4 * b : ℝ)
  let N := fun r : ℕ => 4 * (b * 2 ^ r)
  let A := fun r => {ω | signPolynomialMax ε ω (N r - 1) <
    (1 - 2 * d) * √((N r : ℝ) * log (N r))}
  have hC : 0 < C := by dsimp [C]; positivity
  have hN (r : ℕ) : (N r : ℝ) = C * 2 ^ r := by dsimp [N,C]; push_cast; ring
  have hlog (r : ℕ) : log (N r) = log C + r * log 2 := by
    rw [hN, log_mul hC.ne', log_pow]; positivity
  let B := fun r : ℕ => 4 * (log (N r))^2 / (N r : ℝ) + 8 * exp (-(d^2)*log (N r))
  have htail r : volume.real (A r) ≤ B r := by
    simpa only [B, A, N, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      lower_tail h (m := b * 2^r) (by positivity) hd hd'
  have hg (p : ℕ) : Summable (fun r : ℕ => (r:ℝ)^p * (2⁻¹:ℝ)^r) :=
    summable_pow_mul_geometric_of_norm_lt_one p (by norm_num)
  have hpoly : Summable (fun r : ℕ => 4 * (log (N r))^2 / (N r : ℝ)) := by
    refine ((((hg 0).mul_left (4 * (log C)^2 / C)).add
      ((hg 1).mul_left (8 * log C * log 2 / C))).add ((hg 2).mul_left (4 * (log 2)^2 / C))).congr ?_
    intro r
    rw [hlog, hN]; simp only [inv_pow, pow_one, pow_zero]; ring
  have he : Summable (fun r : ℕ => 8 * exp (-(d^2)*log (N r))) := by
    have hpos : 0 < d^2 * log 2 := mul_pos (by positivity) (log_pos (by norm_num))
    refine ((Real.summable_pow_mul_exp_neg_nat_mul 0 hpos).mul_left
      (8 * exp (-(d^2) * log C))).congr ?_
    intro r
    simp only [pow_zero, one_mul, hlog]
    rw [mul_assoc, ← exp_add]; congr 2; ring
  have hsum : Summable B := hpoly.add he
  have hs : ∑' r, volume (A r) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hsum.tsum_ofReal_lt_top.ne (tsum_le_tsum fun r => ?_)
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.ofReal_le_ofReal (htail r)
  filter_upwards [ae_eventually_notMem hs] with ω hω
  exact hω.mono fun r hr => le_of_not_gt hr

private lemma chernoff (h : IsRandomSignSequence ε) (s : Finset ℕ) (a : ℕ → ℝ) {V t : ℝ}
    (hV : 0 < V) (ha : ∑ k ∈ s, a k ^ 2 ≤ V) (ht : 0 ≤ t) :
    volume.real {ω | t < weighted ε s a ω} ≤ exp (-(t ^ 2) / (2 * V)) := by
  refine (measureReal_mono (μ := volume) (show {ω | t < weighted ε s a ω} ⊆
    {ω | t ≤ weighted ε s a ω} from fun ω hw => (show t < weighted ε s a ω from hw).le)).trans ?_
  refine (weighted_tail h s a (t := t/V) (u := t) (div_nonneg ht hV.le)).trans ?_
  apply exp_le_exp.mpr
  calc _ ≤ -(t/V)*t + (t/V)^2 * V / 2 := by gcongr
       _ = _ := by field_simp; ring

private lemma grid_tail (h : IsRandomSignSequence ε) (s : Finset ℕ) (U V : Finset ℂ)
    (a : ℂ → ℂ → ℕ → ℝ) {v t : ℝ} (hv : 0 < v) (ht : 0 ≤ t)
    (hb : ∀ w ∈ U, ∀ u ∈ V, ∑ k ∈ s, a w u k ^ 2 ≤ v) :
    volume.real (⋃ w ∈ U, ⋃ u ∈ V, {ω | t < weighted ε s (a w u) ω}) ≤
      U.card * V.card * exp (-(t ^ 2) / (2 * v)) := by
  calc _ ≤ ∑ w ∈ U, volume.real (⋃ u ∈ V, {ω | t < weighted ε s (a w u) ω}) :=
          measureReal_biUnion_finset_le _ _
       _ ≤ ∑ _w ∈ U, ∑ _u ∈ V, exp (-(t^2) / (2*v)) := by
          refine sum_le_sum fun w hw => (measureReal_biUnion_finset_le _ _).trans ?_
          exact sum_le_sum fun u hu => chernoff h s _ hv (hb _ hw _ hu) ht
       _ = _ := by simp; ring

private lemma upper_tail {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℕ → Ω → ℝ), IsRandomSignSequence ε →
      ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 ≤ t → let N := (n + 1 : ℝ)
      volume.real {ω | t < (1 - d) ^ 2 * signPolynomialMax ε ω n} ≤
        C * (N * exp (-(t ^ 2) / ((1 + 2 * d) * N)) + exp (-(t ^ 2) / (2 * N))) := by
  classical
  let L := 8*π*exp 1/d + 1
  let J := 2 * (1+4*exp 1/d^2)^2
  let P := (1+2/d)^2
  let C := (L + J) * P
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hP : 0 ≤ P := sq_nonneg _
  refine ⟨C, mul_nonneg (add_nonneg hL hJ) hP, ?_⟩
  intro ε h n hn t ht N
  let s := range (n+1)
  let r := d / (exp 1 * N)
  let R := 1 / (d * N)
  let a := fun (w u : ℂ) (k : ℕ) => (u * w^k).re
  let E := fun (F V : Finset ℂ) => ⋃ w ∈ F, ⋃ u ∈ V, {ω | t < weighted ε s (a w u) ω}
  have hN1 : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hN := zero_lt_one.trans_le hN1
  obtain ⟨U,W,H⟩ := frequency_nets (N := n+1) (by omega) hd
  simp only [Nat.cast_add, Nat.cast_one] at H
  obtain ⟨hU,hW,hu,huc,hwc⟩ := H
  obtain ⟨V,hV,hv,hvc⟩ := disk_net hd
  have hu' : (U.card : ℝ) ≤ L*N := huc.trans (by
    dsimp [L]; rw [show 8*π/(d/(exp 1*(n+1:ℝ))) = (8*π*exp 1/d)*N by
      dsimp [N]; rw [div_div_eq_mul_div]; ring]
    linarith only [hN1])
  have hW' : (W.card : ℝ) ≤ J := hwc
  have hV' : (V.card : ℝ) ≤ P := hvc
  have hbu (w) (hw : w ∈ U) (u) (hu : u ∈ V) : ∑ k ∈ s, a w u k ^ 2 ≤ (1+2*d)*N/2 := by
    have hh : R ≤ ‖w^2-1‖ := (hU _ hw).2
    have hR : 0 < R := by dsimp [R]; positivity
    have hne : w^2 ≠ 1 := by intro he; simp [he] at hh; linarith
    have H := projection_energy (hU _ hw).1 (hV _ hu) (n+1) hne
    rw [Nat.cast_add, Nat.cast_one] at H
    have H' : 1/‖w^2-1‖ ≤ d*N := by
      rw [div_le_iff₀ (hR.trans_le hh)]
      exact ((div_le_iff₀ (mul_pos hd hN)).mp hh).trans_eq (mul_comm ..)
    change ∑ k ∈ range (n+1), (u*w^k).re^2 ≤ _
    change (∑ k ∈ range (n+1), (u*w^k).re^2) ≤ N/2 + _ at H
    linarith
  have hbw (w) (hw : w ∈ W) (u) (hu : u ∈ V) : ∑ k ∈ s, a w u k ^ 2 ≤ N := by
    calc _ ≤ ∑ _k ∈ s, (1:ℝ) := sum_le_sum fun k _ => by
              have H := Complex.abs_re_le_norm (u*w^k)
              rw [norm_mul, norm_pow, hW _ hw, one_pow, mul_one] at H
              simpa only [sq_abs, one_pow, a] using
                pow_le_pow_left₀ (abs_nonneg _) (H.trans (hV _ hu)) 2
         _ = N := by simp [s,N]
  have hsubset : {ω | t < (1-d)^2 * signPolynomialMax ε ω n} ⊆ E U V ∪ E W V := by
    intro ω hω
    by_contra hnot
    have hg w (hw : w ∈ U ∪ W) u (hu : u ∈ V) : weighted ε s (a w u) ω ≤ t := by
      by_contra! hh
      apply hnot
      rcases mem_union.mp hw with hw | hw
      · exact Or.inl (Set.mem_biUnion hw (Set.mem_biUnion hu hh))
      · exact Or.inr (Set.mem_biUnion hw (Set.mem_biUnion hu hh))
    have H := grid_control ε ω hn (r := r) hd' hu hv hg
    rw [le_div_iff₀ (sub_pos.mpr hd')] at H
    have hm : 0 ≤ signPolynomialMax ε ω n := (norm_nonneg _).trans
      (unit_poly_bound ε ω n (z := 1) (by simp))
    have he : exp 1 * n * r ≤ d := by
      dsimp [r]; rw [← mul_div_assoc, div_le_iff₀ (mul_pos (exp_pos _) hN)]
      dsimp [N]; nlinarith [mul_nonneg hd.le (exp_pos 1).le]
    change t < _ at hω
    nlinarith [mul_le_mul_of_nonneg_right (sub_le_sub_left he 1)
      (mul_nonneg hm (sub_nonneg.mpr hd'.le))]
  have H1 := grid_tail h s U V a (v := (1+2*d)*N/2) (by positivity) ht hbu
  rw [show 2*((1+2*d)*N/2) = (1+2*d)*N by ring] at H1
  have H2 := grid_tail h s W V a hN ht hbw
  calc
    _ ≤ volume.real (E U V) + volume.real (E W V) :=
      (measureReal_mono hsubset).trans (measureReal_union_le _ _)
    _ ≤ _ := add_le_add H1 H2
    _ ≤ (L*N*P)*exp (-(t^2)/((1+2*d)*N)) + (J*P)*exp (-(t^2)/(2*N)) := by gcongr
    _ ≤ _ := by
      dsimp only [C]
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hJ hN.le) hP) (exp_pos (-(t^2)/((1+2*d)*N))).le,
        mul_nonneg (mul_nonneg hL hP) (exp_pos (-(t^2)/(2*N))).le]

private lemma geometric_decay {b : ℕ} (hb : b ≠ 0) {c : ℝ} (hc : 0 < c) :
    Summable (fun r : ℕ => exp (-c * log ((b : ℝ) * 2 ^ r))) := by
  have h := Real.summable_pow_mul_exp_neg_nat_mul 0 (mul_pos hc (log_pos (by norm_num : (1:ℝ)<2)))
  refine (h.mul_left (exp (-c * log b))).congr fun r => ?_
  rw [log_mul (Nat.cast_ne_zero.mpr hb) (by positivity), log_pow]
  simp only [pow_zero, one_mul]; rw [← exp_add]; congr 1; ring

private lemma upper_geometric (h : IsRandomSignSequence ε) {b : ℕ} (hb : 0 < b) {d : ℝ}
    (hd : 0 < d) (hd' : d < 1) :
    ∀ᵐ ω, ∀ᶠ r : ℕ in Filter.atTop, let N := 4 * (b * 2 ^ r)
      (1 - d) ^ 2 * signPolynomialMax ε ω (N - 1) ≤ (1 + 2 * d) * √((N : ℝ) * log N) := by
  let N := fun r : ℕ => 4 * (b * 2^r)
  let B := fun r : ℕ => {ω | (1+2*d)*√((N r:ℝ)*log (N r)) <
    (1-d)^2 * signPolynomialMax ε ω (N r-1)}
  obtain ⟨C,_,H⟩ := upper_tail (Ω := Ω) hd hd'
  have hN r : (N r : ℝ) = ((4*b : ℕ):ℝ)*2^r := by dsimp [N]; push_cast; ring
  have hs (c : ℝ) (hc : 0 < c) : Summable (fun r => exp (-c * log (N r))) := by
    simp_rw [hN]; exact geometric_decay (by positivity) hc
  have hh (r : ℕ) : volume.real (B r) ≤ C * (exp (-(2*d)*log (N r)) +
      exp (-((1+2*d)^2/2)*log (N r))) := by
    have hpos : 1 < N r := by
      dsimp [N]
      have hh : 0 < b*2^r := by positivity
      omega
    have h₀ : 0 < (N r : ℝ) := by exact_mod_cast (show 0 < N r by omega)
    have hlog : 0 ≤ log (N r) := log_nonneg (by exact_mod_cast hpos.le)
    have hc : ((N r-1 : ℕ) : ℝ) + 1 = N r := by exact_mod_cast Nat.sub_add_cancel hpos.le
    have H' := H ε h (N r-1) (by omega) ((1+2*d)*√((N r:ℝ)*log (N r))) (by positivity)
    dsimp only at H'; rw [hc, mul_pow, sq_sqrt (mul_nonneg h₀.le hlog)] at H'
    have E : (N r : ℝ)*exp (-((1+2*d)^2*((N r:ℝ)*log (N r)))/((1+2*d)*N r)) =
        exp (-(2*d)*log (N r)) := by
      conv_lhs => lhs; rw [← exp_log h₀]
      rw [← exp_add]; congr 1; field_simp [show (1+2*d) ≠ 0 by positivity]; ring
    change volume.real (B r) ≤ _ at H'
    rw [E] at H'
    have E' : -((1+2*d)^2*((N r:ℝ)*log (N r)))/(2*(N r:ℝ)) = -((1+2*d)^2/2)*log (N r) := by
      field_simp
    rwa [E'] at H'
  have hsum := ((hs (2*d) (by positivity)).add (hs ((1+2*d)^2/2) (by positivity))).mul_left C
  have hs' : ∑' r, volume (B r) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hsum.tsum_ofReal_lt_top.ne (tsum_le_tsum fun r => ?_)
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.ofReal_le_ofReal (hh r)
  filter_upwards [ae_eventually_notMem hs'] with ω hω
  exact hω.mono fun r hr => le_of_not_gt hr

omit [IsProbabilityMeasure (volume : Measure Ω)] in
private lemma shifted_signs (h : IsRandomSignSequence ε) (a : ℕ) :
    IsRandomSignSequence (fun k => ε (a + k)) := by
  exact ⟨fun k => h.1 _, h.2.1.precomp (fun _ _ he => Nat.add_left_cancel he),
    fun k => h.2.2.1 _, fun k => h.2.2.2 _⟩

private lemma block_diff {Ω : Type*} (ε : ℕ → Ω → ℝ) (ω : Ω) {a : ℕ} (ha : 0 < a) (j : ℕ) :
    |signPolynomialMax ε ω (a + j) - signPolynomialMax ε ω (a - 1)| ≤
      signPolynomialMax (fun k => ε (a + k)) ω j := by
  let f := fun n => evalPoly n (fun k => (ε k ω : ℂ))
  let g := evalPoly j (fun k => (ε (a+k) ω : ℂ))
  have he z : f (a+j) z = f (a-1) z + z^a*g z := by
    dsimp only [f,g,evalPoly]; rw [Nat.sub_add_cancel ha, Nat.add_assoc, sum_range_add, mul_sum]
    congr 1; apply sum_congr rfl; intro k _; rw [pow_add]; ring
  have hi {z : ℂ} (hz : ‖z‖ = 1) : ‖z^a*g z‖ ≤ signPolynomialMax (fun k => ε (a+k)) ω j := by
    rw [norm_mul, norm_pow, hz, one_pow, one_mul]; exact unit_poly_bound _ _ _ hz
  apply abs_sub_le_iff.mpr
  constructor
  · rw [sub_le_iff_le_add]; apply ciSup_le; intro z
    have hz : ‖(z : ℂ)‖ = 1 := by simp
    change ‖f (a+j) z‖ ≤ _
    rw [he]; have H := norm_add_le (f (a-1) z) ((z:ℂ)^a*g z)
    have hb : ‖f (a-1) z‖ ≤ signPolynomialMax ε ω (a-1) := unit_poly_bound _ _ _ hz
    linarith [hi hz]
  · rw [sub_le_iff_le_add]; apply ciSup_le; intro z
    have hz : ‖(z : ℂ)‖ = 1 := by simp
    change ‖f (a-1) z‖ ≤ _
    have H : f (a-1) z = f (a+j) z - (z:ℂ)^a*g z := by rw [he]; ring
    rw [H]; have HH := norm_sub_le (f (a+j) z) ((z:ℂ)^a*g z)
    have hb : ‖f (a+j) z‖ ≤ signPolynomialMax ε ω (a+j) := unit_poly_bound _ _ _ hz
    linarith [hi hz]

private lemma block_geometric (h : IsRandomSignSequence ε) {b : ℕ} (hb : 0 < b) :
    ∀ᵐ ω, ∀ᶠ r : ℕ in Filter.atTop, let L := 4 * 2 ^ r
      let N := b * L
      ∀ j < L, |signPolynomialMax ε ω (N + j) - signPolynomialMax ε ω (N - 1)| ≤
        16 * √((L : ℝ) * log N) := by
  let L := fun r : ℕ => 4 * 2^r
  let N := fun r => b * L r
  let X := fun r k => ε (N r + k)
  let T := fun r => 16 * √((L r:ℝ)*log (N r))
  let B := fun r => ⋃ j ∈ Ico 1 (L r), {ω | T r < signPolynomialMax (X r) ω j}
  have hL (r : ℕ) : 4 ≤ L r := by
    dsimp [L]
    have H : 0 < (2 : ℕ) ^ r := by positivity
    omega
  have hLN r : L r ≤ N r := Nat.le_mul_of_pos_left _ hb
  have hN r : (0 : ℝ) < N r := by
    exact_mod_cast (show 0 < N r from (by omega : 0 < 4).trans_le ((hL r).trans (hLN r)))
  have hlog r : 1 ≤ log (N r) := by
    apply (le_log_iff_exp_le (hN r)).mpr
    have H : (4:ℝ) ≤ N r := by exact_mod_cast (hL r).trans (hLN r)
    linarith [Real.exp_one_lt_three]
  obtain ⟨C,hC,H⟩ := upper_tail (Ω := Ω) (d := 1/2) (by norm_num) (by norm_num)
  have tail (r j : ℕ) (hj : j ∈ Ico 1 (L r)) :
      volume.real {ω | T r < signPolynomialMax (X r) ω j} ≤
        C * (((N r:ℝ)+1)*exp (-8*log (N r))) := by
    obtain ⟨hj0,hj1⟩ := mem_Ico.mp hj
    let s := √((L r:ℝ)*log (N r))
    have hs : 0 ≤ log (N r) := zero_le_one.trans (hlog r)
    have hs2 : s^2 = (L r:ℝ)*log (N r) := sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hs)
    have H' := H (X r) (shifted_signs h _) j hj0 (4*s) (by dsimp [s]; positivity)
    dsimp only at H'; norm_num only [show (1-(1/2:ℝ))^2 = 1/4 by norm_num,
      show (1+2*(1/2:ℝ)) = 2 by norm_num] at H'
    have hsub : {ω | T r < signPolynomialMax (X r) ω j} ⊆
        {ω | 4*s < (1/4:ℝ)*signPolynomialMax (X r) ω j} := by
      intro ω hω; change 16*s < _ at hω; change 4*s < _; linarith
    refine ((measureReal_mono (μ := volume) hsub).trans H').trans ?_
    apply mul_le_mul_of_nonneg_left _ hC
    have hjL : (j : ℝ)+1 ≤ L r := by exact_mod_cast hj1
    have hjN : (j:ℝ)+1 ≤ N r := hjL.trans (Nat.cast_le.mpr (hLN r))
    have he : exp (-((4*s)^2)/(2*(j+1:ℝ))) ≤ exp (-8*log (N r)) := by
      apply exp_le_exp.mpr; rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hjL hs]
    calc _ ≤ (N r:ℝ)*exp (-8*log (N r)) + exp (-8*log (N r)) := by gcongr
         _ = _ := by ring
  have hsum (r : ℕ) : volume.real (B r) ≤ (2*C)*exp (-6*log (N r)) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum fun j hj => tail r j hj).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    have hcard : ((Ico 1 (L r)).card:ℝ) ≤ N r := by
      exact_mod_cast (show (Ico 1 (L r)).card ≤ N r by
        rw [Nat.card_Ico]; exact (Nat.sub_le (L r) 1).trans (hLN r))
    have h1 : (N r:ℝ)+1 ≤ 2*(N r:ℝ) := by have := hN r; exact_mod_cast (show N r+1 ≤ 2*N r by
      have := hLN r; have := hL r; omega)
    calc _ ≤ (N r:ℝ) * (C * ((2*(N r:ℝ))*exp (-8*log (N r)))) := by gcongr
         _ = 2*C*((N r:ℝ)^2*exp (-8*log (N r))) := by ring
         _ = _ := by
           congr 1
           have hsquare : (N r : ℝ) ^ 2 = exp (2 * log (N r)) := by
             rw [two_mul, exp_add, exp_log (hN r), sq]
           rw [hsquare, ← exp_add]; congr 1; ring
  have HN (r : ℕ) : (N r:ℝ) = ((b*4 : ℕ):ℝ)*2^r := by dsimp [N,L]; push_cast; ring
  have summ : Summable (fun r : ℕ => 2*C*exp (-6*log (N r))) := by
    simp_rw [HN]
    exact (geometric_decay (b := b*4) (by positivity) (c := 6) (by norm_num)).mul_left _
  have hs : ∑' r, volume (B r) ≠ ⊤ := by
    refine ne_top_of_le_ne_top summ.tsum_ofReal_lt_top.ne (tsum_le_tsum fun r => ?_)
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.ofReal_le_ofReal (hsum r)
  filter_upwards [ae_eventually_notMem hs, ae_all_iff.mpr h.2.2.1] with ω hω hsign
  filter_upwards [hω] with r hr
  change ∀ j < L r, |signPolynomialMax ε ω (N r + j) - signPolynomialMax ε ω (N r - 1)| ≤ T r
  intro j hj
  refine (block_diff ε ω (a := N r) (by have := hL r; have := hLN r; omega) j).trans ?_
  change signPolynomialMax (X r) ω j ≤ T r
  cases j with
  | zero =>
    have : Nonempty (Metric.sphere (0:ℂ) 1) := ⟨⟨1, by simp⟩⟩
    have H : signPolynomialMax (X r) ω 0 ≤ 1 := by
      apply ciSup_le; intro z
      rcases hsign (N r) with hh | hh <;> simp [X, hh]
    refine H.trans ?_
    have h4 : (4:ℝ) ≤ L r := by exact_mod_cast hL r
    have hs : 1 ≤ √((L r:ℝ)*log (N r)) := by
      apply (sq_le_sq₀ zero_le_one (sqrt_nonneg _)).mp
      rw [sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hlog r)))]
      nlinarith [mul_le_mul_of_nonneg_left (hlog r) (Nat.cast_nonneg (α := ℝ) (L r))]
    change 1 ≤ 16 * √((L r : ℝ) * log (N r))
    linarith only [hs]
  | succ j =>
    apply le_of_not_gt; intro hh
    exact hr (Set.mem_biUnion (x := j + 1) (mem_Ico.mpr ⟨Nat.succ_pos j, hj⟩) hh)

private lemma dyadic_cover {q n K : ℕ} (hq : 0 < q) (hn : q * (4 * 2 ^ K) ≤ n) :
    ∃ r ≥ K, ∃ b ∈ Ico q (2 * q), let L := 4 * 2 ^ r
      b * L ≤ n ∧ n < b * L + L := by
  let a := 4*q
  have ha : 0 < a := by dsimp [a]; positivity
  have hpow : 2^K ≤ n/a := (Nat.le_div_iff_mul_le ha).mpr (by dsimp [a]; nlinarith)
  have hpos : 0 < n/a := (pow_pos (by norm_num) _).trans_le hpow
  let r := Nat.log 2 (n/a)
  let L := 4*2^r
  have hL : 0 < L := by dsimp [L]; positivity
  have hlo : q*L ≤ n := calc
    _ = 2^r*a := by dsimp [a,L]; ring
    _ ≤ n/a*a := Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 hpos.ne')
    _ ≤ _ := Nat.div_mul_le_self _ _
  have hhi : n < 2*q*L := calc
    n < a*(n/a+1) := Nat.lt_mul_div_succ n ha
    _ ≤ a*2^(r+1) := Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self one_lt_two _)
    _ = _ := by dsimp [a,L]; rw [pow_succ]; ring
  refine ⟨r, Nat.le_log_of_pow_le one_lt_two hpow, n/L, mem_Ico.mpr
    ⟨(Nat.le_div_iff_mul_le hL).mpr hlo, (Nat.div_lt_iff_lt_mul hL).mpr hhi⟩,
    Nat.div_mul_le_self _ _, ?_⟩
  have hh := Nat.lt_mul_div_succ n hL
  change n < n/L*L+L; nlinarith only [hh]

private lemma block_assembly {d X Y L N n S M F : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 10)
    (hL : 0 < L) (hN : 4 ≤ N) (hn : N ≤ n) (hn' : n ≤ N + L)
    (hsmall : L ≤ d * N) (htiny : 256 * L ≤ d ^ 2 * N)
    (hX : X = √(N * log N)) (hY : Y = √(n * log n)) (hS : S = √(L * log N))
    (hl : (1 - 2 * d) * X ≤ M) (hu : (1 - d) ^ 2 * M ≤ (1 + 2 * d) * X) (hf : |F - M| ≤ 16 * S) :
    |F / Y - 1| ≤ 8 * d := by
  have hN0 : 0 < N := by linarith
  have hn0 : 0 < n := hN0.trans_le hn
  have hlog : 1 ≤ log N := (le_log_iff_exp_le hN0).mpr (by linarith [exp_one_lt_three])
  have hlog' : log N ≤ log n := log_le_log hN0 hn
  have hx0 : 0 ≤ X := hX ▸ sqrt_nonneg _
  have hy0 : 0 < Y := hY ▸ sqrt_pos.mpr (mul_pos hn0 (by linarith))
  have hs0 : 0 ≤ S := hS ▸ sqrt_nonneg _
  have hx2 : X^2 = N*log N := hX ▸ sq_sqrt (mul_nonneg hN0.le (by linarith))
  have hy2 : Y^2 = n*log n := hY ▸ sq_sqrt (mul_nonneg hn0.le (by linarith))
  have hs2 : S^2 = L*log N := hS ▸ sq_sqrt (mul_nonneg hL.le (by linarith))
  have hinc : 16*S ≤ d*X := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, hs2, hx2]
    nlinarith [mul_le_mul_of_nonneg_right htiny (by linarith : 0 ≤ log N)]
  have hxy : X ≤ Y := by
    rw [hX,hY]; exact sqrt_le_sqrt (mul_le_mul hn hlog' (by linarith) hn0.le)
  have hnR : n ≤ (1+d)*N := by linarith
  have hlogR : log n ≤ (1+d)*log N := by
    have HH := Real.log_le_log hn0 hnR
    rw [log_mul (by positivity) hN0.ne'] at HH
    linarith [log_le_sub_one_of_pos (show 0 < 1+d by positivity),
      mul_le_mul_of_nonneg_left hlog hd.le]
  have hyx : Y ≤ (1+d)*X := by
    apply (sq_le_sq₀ hy0.le (by positivity)).mp
    rw [mul_pow, hx2, hy2]
    nlinarith only [mul_le_mul hnR hlogR (by linarith : 0 ≤ log n) (by positivity)]
  have hcoef : 1+2*d ≤ (1-d)^2*(1+7*d) := by
    nlinarith [mul_nonneg hd.le (show 0 ≤ 3 - 13*d by linarith), pow_nonneg hd.le 3]
  have hM : M ≤ (1+7*d)*X := by
    apply le_of_mul_le_mul_left (a := (1-d)^2) _ (sq_pos_of_pos (by linarith))
    exact hu.trans (by nlinarith only [mul_le_mul_of_nonneg_right hcoef hx0])
  obtain ⟨hf1,hf2⟩ := abs_le.mp hf
  apply abs_le.mpr
  constructor
  · have hp : 0 ≤ 1-8*d := by linarith
    have hc : (1-8*d)*(1+d) ≤ 1-3*d := by nlinarith [sq_nonneg d]
    have HB : (1-8*d)*Y ≤ F := by
      nlinarith only [mul_le_mul_of_nonneg_left hyx hp, mul_le_mul_of_nonneg_right hc hx0,
        hl, hf1, hinc]
    linarith [(le_div_iff₀ hy0).mpr HB]
  · have HB : F ≤ (1+8*d)*Y := by
      nlinarith only [hf2,hinc,hM,mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ 1+8*d)]
    linarith [(div_le_iff₀ hy0).mpr HB]

private lemma bounds_all (h : IsRandomSignSequence ε) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 10) :
    ∀ᵐ ω, ∀ᶠ n : ℕ in Filter.atTop,
      |signPolynomialMax ε ω n / √((n : ℝ) * log n) - 1| ≤ 8 * d := by
  obtain ⟨q,hq⟩ := exists_nat_gt (1/d + 256/d^2)
  have hq0 : 0 < q := Nat.cast_pos.mp (lt_trans (by positivity) hq)
  let G := fun (b r : ℕ) (ω : Ω) => let L := 4*2^r; let N := b*L
    let S := √((N : ℝ)*log N)
    (1-2*d)*S ≤ signPolynomialMax ε ω (N-1) ∧
    (1-d)^2*signPolynomialMax ε ω (N-1) ≤ (1+2*d)*S ∧
    ∀ j < L, |signPolynomialMax ε ω (N+j) - signPolynomialMax ε ω (N-1)| ≤ 16*√((L:ℝ)*log N)
  have hall : ∀ᵐ ω, ∀ b ∈ Ico q (2*q), ∀ᶠ r : ℕ in Filter.atTop, G b r ω := by
    rw [ae_all_iff]; intro b; rw [ae_all_iff]; intro hb
    have hb' := hq0.trans_le (mem_Ico.mp hb).1
    filter_upwards [lower_geometric h hb' hd (by linarith), upper_geometric h hb' hd (by linarith),
      block_geometric h hb'] with ω hl hu hi
    filter_upwards [hl,hu,hi] with r hr hr' hr''
    have he : 4*(b*2^r) = b*(4*2^r) := by ring
    exact ⟨by simpa only [he] using hr, by simpa only [he] using hr', hr''⟩
  filter_upwards [hall] with ω hω
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp ((Finset.eventually_all (Ico q (2*q))).mpr hω)
  filter_upwards [Filter.eventually_ge_atTop (q*(4*2^K))] with n hn
  obtain ⟨r,hr,b,hb,hlo,hhi⟩ := dyadic_cover hq0 hn
  let L := 4*2^r
  let N := b*L
  have hb0 := hq0.trans_le (mem_Ico.mp hb).1
  have hLg : 4 ≤ L := by
    dsimp [L]
    have h : 0 < (2:ℕ)^r := by positivity
    omega
  have hNg : 4 ≤ N := hLg.trans (Nat.le_mul_of_pos_left _ hb0)
  change N ≤ n at hlo; change n < N+L at hhi
  obtain ⟨hl,hu,hi⟩ := hK r hr b hb
  have hij := hi (n-N) (by change n-N < L; omega)
  change |signPolynomialMax ε ω (N+(n-N)) - signPolynomialMax ε ω (N-1)| ≤ _ at hij
  rw [Nat.add_sub_of_le hlo] at hij
  have hbq : (q:ℝ) ≤ b := Nat.cast_le.mpr (mem_Ico.mp hb).1
  have hd1 : 1 ≤ d*b := by
    have H : 1/d ≤ b := by linarith [show 0 ≤ 256/d^2 by positivity]
    simpa [mul_comm] using (div_le_iff₀ hd).mp H
  have hd2 : 256 ≤ d^2*b := by
    have H : 256/d^2 ≤ b := by linarith [show 0 ≤ 1/d by positivity]
    simpa [mul_comm] using (div_le_iff₀ (sq_pos_of_pos hd)).mp H
  have hNr : (N : ℝ) = b*(L : ℝ) := Nat.cast_mul _ _
  apply block_assembly (L := (L:ℝ)) (N := (N:ℝ)) (n := (n:ℝ)) hd hd'
    (by exact_mod_cast (show 0 < L by omega)) (by exact_mod_cast hNg)
    (by exact_mod_cast hlo) (by exact_mod_cast (show n ≤ N+L by omega)) _ _ rfl rfl rfl hl hu hij
  · rw [hNr]; nlinarith [mul_le_mul_of_nonneg_right hd1 (Nat.cast_nonneg (α := ℝ) L)]
  · rw [hNr]; nlinarith [mul_le_mul_of_nonneg_right hd2 (Nat.cast_nonneg (α := ℝ) L)]

end Moments

/--
Resolved true: Halász proved the almost sure asymptotic with `C = 1`; Salem and Zygmund had the
order of magnitude `√(n log n)`. Source: T. F. Bloom, Erdős Problems, Problem #523,
https://www.erdosproblems.com/523 (status PROVED); resolution: G. Halász, On a result of Salem and
Zygmund concerning random polynomials, Studia Sci. Math. Hungar. (1973), 369-377,
erdosproblems.com/523: settled by Halász, true with C = 1, https://www.erdosproblems.com/523.
-/
public theorem randomSignPolynomialMaxAsymptotic_holds : randomSignPolynomialMaxAsymptotic := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro Ω _ _ ε h
  apply ProbabilityTheory.ae_tendsto_of_ae_eventually_abs_sub_lt
  intro m
  let d := 1 / (20*((m:ℝ)+1))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : d ≤ 1 / 10 := by
    dsimp [d]; rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have he : 8 * d < 1 / ((m : ℝ) + 1) := by
    dsimp [d]; rw [lt_div_iff₀ (by positivity)]; field_simp; linarith
  filter_upwards [bounds_all h hd hd'] with ω hω
  exact hω.mono fun n hn => hn.trans_lt he

end MathlibExt.Probability.RandomSignPolynomialMaxErdosProblem523Wanted
