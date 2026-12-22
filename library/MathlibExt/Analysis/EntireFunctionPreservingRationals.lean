/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.LinearCombination
import MathlibExt.Analysis.Calculus.GlobalRealInversion

/-!
# Entire functions preserving rationality (Erdős Problem 226)

Source: T. F. Bloom, Erdős Problems, Problem #226, https://www.erdosproblems.com/226 (status PROVED
(LEAN)). UnsolvedMath record UM-30006778 (`EP-226`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Non-linear means not of the form `z ↦ a z + b`; `f(x)` is rational when it is the image of a
rational number in `ℂ`. Compared with the formal-conjectures statement `ErdosProblems/226.lean`
(there `f` is also real on `ℝ` and non-affine as a real function, which the Barth-Schneider function
also satisfies; no code imported).

We interpolate in the coordinate `exp (-exp z)`. On the real axis this coordinate is injective,
lies in `[0,1]`, and has derivative of absolute value at most one. Thus *every* polynomial in the
coordinate has bounded real derivative, while still extending to an entire function. This lets
us preserve strict increase as we alternately fix a rational input and a rational output.
-/

@[expose] public section

namespace MathlibExt.Analysis.EntireFunctionPreservingRationalsErdosProblem226Wanted

/-- Erdős Problem 226: there is an entire function `f`, not of the form `z ↦ a z + b`, such that
for every real `x`, `x` is rational if and only if `f(x)` is rational. -/
def nonlinearEntireRationalIff : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (¬ ∃ a b : ℂ, ∀ z, f z = a * z + b) ∧
    ∀ x : ℝ, x ∈ Set.range ((↑) : ℚ → ℝ) ↔ f x ∈ Set.range ((↑) : ℚ → ℂ)

open Set Filter Metric Polynomial
open scoped Topology

noncomputable section

private def coord (x : ℝ) := Real.exp (-Real.exp x)

private def weight (p : ℝ[X]) (x : ℝ) := p.eval (coord x)

private def extension (p : ℝ[X]) (z : ℂ) :=
  (p.map Complex.ofRealHom).eval (Complex.exp (-Complex.exp z))

private theorem extension_real (p : ℝ[X]) (x : ℝ) : extension p x = (weight p x : ℂ) := by
  have h : Complex.exp (-Complex.exp (x : ℂ)) = (coord x : ℂ) := by
    simp [coord, Complex.ofReal_exp]
  unfold extension
  rw [h]
  exact (eval_map _ _).trans (eval₂_at_apply Complex.ofRealHom (coord x))

private theorem extension_entire (p : ℝ[X]) : Differentiable ℂ (extension p) :=
  (p.map Complex.ofRealHom).differentiable.comp (by fun_prop)

private theorem weight_derivative (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (weight p) (p.derivative.eval (coord x) * (coord x * -Real.exp x)) x :=
  (p.hasDerivAt _).comp x (Real.hasDerivAt_exp x).neg.exp

private theorem weight_bound (p : ℝ[X]) : ∃ D : ℝ, ∀ x, |deriv (weight p) x| ≤ D := by
  obtain ⟨D, hD⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := 1)).exists_bound_of_continuousOn
    p.derivative.continuous.continuousOn
  refine ⟨D, fun x => ?_⟩
  have hx : coord x ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos x).le)⟩
  have hc : coord x * Real.exp x ≤ 1 := by
    rw [coord, Real.exp_neg, inv_mul_eq_div]
    exact (div_le_one (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp (Real.exp x)])
  rw [(weight_derivative p x).deriv, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos x),
    abs_of_nonneg hx.1]
  exact (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans <| by simpa using hD _ hx

private def lockPoly (S : Finset ℚ) : ℝ[X] := ∏ q ∈ S, (X - C (coord q))

private theorem weight_zero (S : Finset ℚ) (x : ℝ) :
    weight (lockPoly S) x = 0 ↔ ∃ q ∈ S, x = (q : ℝ) := by
  classical
  simp [weight, lockPoly, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, coord]

-- The cubic gives three noncollinear rational points to keep fixed from the beginning.
private def curve (p : ℝ[X]) (x : ℝ) := x ^ 3 + 2 * x + weight p x

private def entireCurve (p : ℝ[X]) (z : ℂ) := z ^ 3 + 2 * z + extension p z

private theorem curve_diff (p : ℝ[X]) : Differentiable ℝ (curve p) := by
  have hw : Differentiable ℝ (weight p) := fun x => (weight_derivative p x).differentiableAt
  unfold curve
  fun_prop

private theorem entireCurve_diff (p : ℝ[X]) : Differentiable ℂ (entireCurve p) := by
  have hw := extension_entire p
  unfold entireCurve
  fun_prop

private theorem entireCurve_real (p : ℝ[X]) (x : ℝ) : entireCurve p x = (curve p x : ℂ) := by
  simp [entireCurve, curve, extension_real]

private def radius (n : ℕ) : ℝ := (1 / 2) ^ n

private theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

private theorem radius_step (n : ℕ) : radius n = radius (n + 1) + radius (n + 1) := by
  simp [radius, pow_succ]; ring

private structure Stage (n : ℕ) where
  p : ℝ[X]
  pins : Finset ℚ
  rational : ∀ q ∈ pins, ∃ b : ℚ, curve p q = b
  slope : ∀ x, 1 + radius n ≤ deriv (curve p) x

private theorem Stage.secant {n : ℕ} (s : Stage n) {x y : ℝ} (hxy : x ≤ y) :
    y - x ≤ curve s.p y - curve s.p x := by
  simpa using mul_sub_le_image_sub_of_le_deriv (curve_diff s.p)
    (fun x => (show (1 : ℝ) ≤ deriv (curve s.p) x by linarith [s.slope x, radius_pos n])) hxy

private def start : Stage 0 where
  p := 0
  pins := {0, 1, 2}
  rational q _ := ⟨q ^ 3 + 2 * q, by simp [curve, weight]⟩
  slope x := by
    have hd := (((hasDerivAt_id' x).pow 3).add ((hasDerivAt_id' x).const_mul 2)).deriv
    have hcurve : curve 0 = ((fun y : ℝ => y) ^ 3 + fun y => 2 * y) := by
      funext y
      simp [curve, weight]
    rw [hcurve, hd]
    norm_num [radius]
    nlinarith [sq_nonneg x]

private structure Refines {n : ℕ} (s : Stage n) (t : Stage (n + 1)) : Prop where
  pins : s.pins ⊆ t.pins
  fixed : ∀ q ∈ s.pins, curve t.p q = curve s.p q
  close : ∀ z : ℂ, ‖z‖ ≤ n → dist (entireCurve t.p z) (entireCurve s.p z) ≤ radius (n + 1)

private def Meets {n : ℕ} (s : Stage n) (r : ℚ ⊕ ℚ) : Prop :=
  ∃ a ∈ s.pins, ∃ b : ℚ, curve s.p a = b ∧ (r = .inl a ∨ r = .inr b)

private theorem rational_near {x δ : ℝ} {u : ℝ → ℝ} (hu : ContinuousAt u x) (h₀ : u x = 0)
    (hδ : 0 < δ) : ∃ a : ℚ, |u a| < δ := by
  have hsmall := hu.abs.eventually_lt_const (show |u x| < δ by simpa [h₀] using hδ)
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := ((mem_closure_iff_frequently.mp
    ((Rat.denseRange_cast (𝕜 := ℝ)) x)).and_eventually hsmall).exists
  exact ⟨a, ha⟩

-- At a new point the coefficient of the interpolating polynomial varies continuously.
-- This works in either direction: perturb the output, or perturb a real preimage.
private theorem choose_pair {f w : ℝ → ℝ} (hf : Continuous f) (hw : Continuous w)
    (hs : Function.Surjective f) (hz : ∀ x, w x = 0 → ∃ a b : ℚ, x = a ∧ f x = b)
    {δ : ℝ} (hδ : 0 < δ) (r : ℚ ⊕ ℚ) :
    ∃ (a b : ℚ) (c : ℝ), |c| < δ ∧ f a + c * w a = b ∧ (r = .inl a ∨ r = .inr b) := by
  cases r with
  | inl a =>
    by_cases h : w a = 0
    · obtain ⟨_, b, _, hb⟩ := hz a h
      exact ⟨a, b, 0, by simpa using hδ, by simpa using hb, Or.inl rfl⟩
    let u (y : ℝ) := (y - f a) / w a
    obtain ⟨b, hb⟩ := rational_near (u := u) (x := f a) (by fun_prop) (by simp [u]) hδ
    exact ⟨a, b, u b, hb, by dsimp [u]; rw [div_mul_cancel₀ _ h]; ring, Or.inl rfl⟩
  | inr b =>
    obtain ⟨x, hx⟩ := hs b
    by_cases h : w x = 0
    · obtain ⟨a, _, ha, _⟩ := hz x h
      exact ⟨a, b, 0, by simpa using hδ, by simpa [← ha] using hx, Or.inr rfl⟩
    let u (t : ℝ) := ((b : ℝ) - f t) / w t
    have hu : ContinuousAt u x := (continuousAt_const.sub hf.continuousAt).div hw.continuousAt h
    have hsmall := hu.abs.eventually_lt_const (show |u x| < δ by simpa [u, hx] using hδ)
    obtain ⟨_, ⟨a, rfl⟩, ha, hwa⟩ := ((mem_closure_iff_frequently.mp
      ((Rat.denseRange_cast (𝕜 := ℝ)) x)).and_eventually
        (hsmall.and (hw.continuousAt.eventually_ne h))).exists
    exact ⟨a, b, u a, ha, by dsimp [u]; rw [div_mul_cancel₀ _ hwa]; ring, Or.inr rfl⟩

private theorem refineStage {n : ℕ} (s : Stage n) (r : ℚ ⊕ ℚ) :
    ∃ t : Stage (n + 1), Refines s t ∧ Meets t r := by
  classical
  let w := lockPoly s.pins
  obtain ⟨D, hD⟩ := weight_bound w
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (n : ℝ)).exists_bound_of_continuousOn
    (extension_entire w).continuous.continuousOn
  let K := max 1 (max M D)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left ..)
  have hs := (RealAnalysis.bijective_of_deriv_lower_bound (curve_diff s.p)
    (by linarith [radius_pos n] : 0 < 1 + radius n) s.slope).2
  obtain ⟨a, b, c, hc, hpair, hr⟩ := choose_pair (curve_diff s.p).continuous
    (show Continuous (weight w) from (show Differentiable ℝ (weight w) from
      fun x => (weight_derivative w x).differentiableAt).continuous) hs (fun x hx => by
        obtain ⟨q, hq, rfl⟩ := (weight_zero _ _).mp hx
        obtain ⟨v, hv⟩ := s.rational q hq
        exact ⟨q, v, rfl, hv⟩) (div_pos (radius_pos (n + 1)) hK) r
  have small {v : ℝ} (hv : v ≤ K) : |c| * v ≤ radius (n + 1) :=
    (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans ((lt_div_iff₀ hK).mp hc).le
  let p := s.p + C c * w
  have real_update x : curve p x = curve s.p x + c * weight w x := by
    simp [p, curve, weight]; ring
  have fixed q (hq : q ∈ s.pins) : curve p q = curve s.p q := by
    rw [real_update, (weight_zero _ _).mpr ⟨q, hq, rfl⟩]; ring
  have at_a : curve p a = b := (real_update _).trans hpair
  let t : Stage (n + 1) := {
    p := p
    pins := insert a s.pins
    rational := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ⟨b, at_a⟩
      · rw [fixed q hq]; exact s.rational q hq
    slope := by
      intro x
      have hd := ((curve_diff s.p x).hasDerivAt.add
        ((weight_derivative w x).differentiableAt.hasDerivAt.const_mul c)).deriv
      rw [funext real_update]
      change 1 + radius (n + 1) ≤ deriv (curve s.p + fun y => c * weight w y) x
      rw [hd]
      have hsmall : |c * deriv (weight w) x| ≤ radius (n + 1) := by
        rw [abs_mul]; exact small ((hD x).trans ((le_max_right M D).trans (le_max_right ..)))
      linarith [(abs_le.mp hsmall).1, s.slope x, radius_step n] }
  refine ⟨t, ⟨Finset.subset_insert _ _, fixed, ?_⟩, a, Finset.mem_insert_self .., b, at_a, hr⟩
  intro z hz
  have he : entireCurve p z - entireCurve s.p z = (c : ℂ) * extension w z := by
    simp [p, entireCurve, extension]
  change dist (entireCurve p z) (entireCurve s.p z) ≤ _
  rw [dist_eq_norm, he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact small ((hM z (by simpa using hz)).trans ((le_max_left M D).trans (le_max_right ..)))

-- The tail from stage n on has total width at most the remaining geometric budget.
private theorem entire_limit (F : ℕ → ℂ → ℂ) (hol : ∀ n, Differentiable ℂ (F n))
    (step : ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ n → dist (F (n + 1) z) (F n z) ≤ radius (n + 1)) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (f z)) := by
  have tail {n m : ℕ} (hnm : n ≤ m) {z : ℂ} (hz : ‖z‖ ≤ n) :
      dist (F m z) (F n z) ≤ radius n - radius m := by
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hnm ih =>
      have hzm : ‖z‖ ≤ m := hz.trans (by exact_mod_cast hnm)
      linarith [dist_triangle (F (m + 1) z) (F m z) (F n z), step m z hzm, radius_step m]
  have pick (R ε : ℝ) (hε : 0 < ε) : ∃ n : ℕ, R < n ∧ radius n < ε :=
    ((tendsto_natCast_atTop_atTop.eventually_gt_atTop R).and
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        ).eventually_lt_const hε)).exists
  have cauchy (z : ℂ) : CauchySeq (fun n => F n z) := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨n, hn, he⟩ := pick ‖z‖ ε hε
    exact ⟨n, fun m hm => by linarith [tail hm hn.le, radius_pos m]⟩
  choose f hf using fun z => cauchySeq_tendsto_of_complete (cauchy z)
  have bound (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ n) : dist (f z) (F n z) ≤ radius n := by
    refine le_of_tendsto ((hf z).dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    linarith [tail hm hz, radius_pos m]
  have loc : TendstoLocallyUniformly F f atTop := by
    refine Metric.tendstoLocallyUniformly_iff.mpr fun ε hε z => ?_
    obtain ⟨n, hn, he⟩ := pick ‖z‖ (ε / 2) (half_pos hε)
    refine ⟨ball (0 : ℂ) n, isOpen_ball.mem_nhds (by simpa using hn), ?_⟩
    filter_upwards [eventually_ge_atTop n] with m hm y hy
    have hy' : ‖y‖ ≤ n := by simpa using (ball_subset_closedBall hy : y ∈ closedBall 0 n)
    linarith [dist_triangle_right (f y) (F m y) (F n y), bound n y hy', tail hm hy', radius_pos m]
  exact ⟨f, differentiableOn_univ.mp (loc.tendstoLocallyUniformlyOn.differentiableOn
    (.of_forall fun n => (hol n).differentiableOn) isOpen_univ), hf⟩

/--
Resolved true: Barth and Schneider proved that for countable dense sets `A, B ⊆ ℝ` there is a
transcendental entire function `f` whose restriction to `ℝ` is a monotone homeomorphism of `ℝ` onto
itself taking `A` onto `B`; so for real `x`, `f(x) ∈ B` exactly when `x ∈ A`, and `A = B = ℚ`
answers the question. The condition concerns real points only: by the great Picard theorem a
transcendental entire function also takes values in `B` at non-real points.
erdosproblems.com/226 lists the problem as proved. Source: T. F. Bloom, Erdős Problems,
Problem #226, https://www.erdosproblems.com/226 (status PROVED (LEAN)); resolution: K. F. Barth and
W. J. Schneider, Entire functions mapping countable dense subsets of the reals onto each other
monotonically, J. London Math. Soc. (2) 2 (1970), 620-626, erdosproblems.com/226: for countable
dense A, B ⊆ ℝ there is a transcendental entire f such that, for real z, f(z) ∈ B if and only if
z ∈ A,
https://doi.org/10.1112/jlms/2.part_4.620.
-/
public theorem nonlinearEntireRationalIff_holds : nonlinearEntireRationalIff := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ ⊕ ℚ)
  let s : (n : ℕ) → Stage n := Nat.rec start fun n old => (refineStage old (e n)).choose
  have next (n : ℕ) : Refines (s n) (s (n + 1)) ∧ Meets (s (n + 1)) (e n) :=
    (refineStage (s n) (e n)).choose_spec
  obtain ⟨f, hf, hlim⟩ := entire_limit (fun n => entireCurve (s n).p)
    (fun n => entireCurve_diff _) (fun n => (next n).1.close)
  let g (x : ℝ) := (f x).re
  have glim (x : ℝ) : Tendsto (fun n => curve (s n).p x) atTop (𝓝 (g x)) := by
    simpa only [entireCurve_real, Complex.ofReal_re, Function.comp_def, g] using
      (Complex.continuous_re.tendsto (f x)).comp (hlim x)
  have real_eq (x : ℝ) : f x = (g x : ℂ) := tendsto_nhds_unique (hlim x) (by
    simpa only [entireCurve_real, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto (g x)).comp (glim x))
  have mono : StrictMono g := by
    intro x y hxy
    have h : y - x ≤ g y - g x := le_of_tendsto_of_tendsto' tendsto_const_nhds
      ((glim y).sub (glim x)) (fun n => (s n).secant hxy.le)
    linarith
  have lock {n : ℕ} {q : ℚ} (hq : q ∈ (s n).pins) : g q = curve (s n).p q := by
    have stable {m : ℕ} (hm : n ≤ m) : q ∈ (s m).pins ∧ curve (s m).p q = curve (s n).p q := by
      induction m, hm using Nat.le_induction with
      | base => exact ⟨hq, rfl⟩
      | succ m _ ih => exact ⟨(next m).1.pins ih.1, ((next m).1.fixed q ih.1).trans ih.2⟩
    exact tendsto_nhds_unique (glim q) (tendsto_const_nhds.congr' <|
      (eventually_ge_atTop n).mono fun m hm => (stable hm).2.symm)
  have meet (r : ℚ ⊕ ℚ) : ∃ a b : ℚ, g a = b ∧ (r = .inl a ∨ r = .inr b) := by
    obtain ⟨n, rfl⟩ := he r
    obtain ⟨a, ha, b, hb, hr⟩ := (next n).2
    exact ⟨a, b, (lock ha).trans hb, hr⟩
  refine ⟨f, hf, ?_, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨a, b, hab⟩
    have pinned (q : ℚ) (hq : q ∈ ({0, 1, 2} : Finset ℚ)) :
        f (q : ℝ) = (((q : ℝ) ^ 3 + 2 * q : ℝ) : ℂ) := by
      rw [real_eq, lock (n := 0) (q := q) hq]; simp [s, start, curve, weight]
    have h0 := (pinned 0 (by simp)).symm.trans (hab _)
    have h1 := (pinned 1 (by simp)).symm.trans (hab _)
    have h2 := (pinned 2 (by simp)).symm.trans (hab _)
    norm_num at h0 h1 h2
    have bad : (6 : ℂ) = 0 := by linear_combination h2 - 2 * h1 + h0
    norm_num at bad
  · rintro ⟨a, rfl⟩
    obtain ⟨q, b, hb, hr⟩ := meet (.inl a)
    have hq : a = q := by simpa using hr
    refine ⟨b, ?_⟩
    rw [real_eq, hq, hb]; norm_cast
  · rintro ⟨b, hb⟩
    obtain ⟨a, q, hq, hr⟩ := meet (.inr b)
    have heq : b = q := by simpa using hr
    have hx : g x = (b : ℝ) := by simpa [g] using (congrArg Complex.re hb).symm
    exact ⟨a, mono.injective (hq.trans (heq ▸ hx.symm))⟩

end

end MathlibExt.Analysis.EntireFunctionPreservingRationalsErdosProblem226Wanted
