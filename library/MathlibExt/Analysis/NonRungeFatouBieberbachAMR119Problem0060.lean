/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.CStarAlgebra.Classes
public import MathlibExt.Analysis.SeveralComplexVariablesShared

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# A non-Runge Fatou-Bieberbach domain

The theorem `nonRungeFatouBieberbachDomainExists_holds` gives a proper domain in `ℂ²`
biholomorphic to `ℂ²` on which polynomial approximation fails. This answers Problem 10.1.1
of the Several Complex Variables Problem List.

We linearize an attracting automorphism near zero and extend the inverse chart by iteration.
The image avoids the line where the first coordinate is `-1`. A holomorphic change of coordinates
moves the image into `ℂ* × ℂ` and puts a compact set of the form
`(z, z ^ n * u)`, with `z = exp (v + u)` and `u, v` in closed discs, inside it.

For large enough `n`, analytic discs and the maximum modulus principle show that the polynomial
hull of this compact set contains the origin. Applying the bound to `1 - z * p` rules out
uniform approximation of the reciprocal of the first coordinate by polynomials `p`.


## Attribution
Source: G. Buzzard, J. E. Fornæss, E. A. Gavosto, S. G. Krantz (eds.), The Several Complex Variables
Problem List, arXiv:math/9509202 (1995), Problem 10.1.1. UnsolvedMath record UM-00800264
(`AMR-119-0060`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Analysis.NonRungeFatouBieberbachAMR119Problem0060Wanted

open MathlibExt.Analysis.SeveralComplexVariablesShared

/-- An open set `Ω ⊆ ℂⁿ` is Runge: every function holomorphic on `Ω` is a uniform limit of
polynomials on every compact subset of `Ω`. -/
def IsRunge {n : ℕ} (Ω : Set (Fin n → ℂ)) : Prop :=
  ∀ f : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ f Ω → ∀ K ⊆ Ω, IsCompact K → ∀ ε > 0,
    ∃ p : MvPolynomial (Fin n) ℂ, ∀ z ∈ K, ‖f z - MvPolynomial.eval z p‖ < ε

/-- SCV Problem List, Problem 10.1.1 (F. Forstnerič): there is a Fatou-Bieberbach domain in `ℂ²` (a
proper subdomain biholomorphic to `ℂ²`) which is not Runge. -/
def nonRungeFatouBieberbachDomainExists : Prop :=
  ∃ Ω : Set (Fin 2 → ℂ), IsFatouBieberbachDomain 2 Ω ∧ ¬ IsRunge Ω

open Filter Metric Set Topology
noncomputable section

private abbrev E := ℂ × ℂ

-- The derivative of this automorphism at zero swaps the coordinates and halves them.
-- Its square therefore has scalar derivative, which simplifies the linearization.
private def step (x : E) : E :=
  let b := (1 / 2 : ℂ) * x.2 - x.1
  let a := (1 + x.1) * Complex.exp b - 1
  (a, (1 / 2 : ℂ) * (a - b))

private def back (y : E) : E :=
  let b := y.1 - 2 * y.2
  let a := (1 + y.1) * Complex.exp (-b) - 1
  (a, 2 * (b + a))

private lemma step_zero : step 0 = 0 := by
  simp [step]

private lemma step_mem (x : E) :
    1 + (step x).1 ≠ 0 ↔ 1 + x.1 ≠ 0 := by
  simp [step, add_sub_cancel, Complex.exp_ne_zero]

private lemma back_step (x : E) : back (step x) = x := by
  let b := (1 / 2 : ℂ) * x.2 - x.1
  have e : (step x).1 - 2 * (step x).2 = b := by unfold step b; ring
  have a : 1 + (step x).1 = (1 + x.1) * Complex.exp b := by unfold step b; ring
  simp only [back, e, a, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  ext <;> simp [b]

private lemma step_back (y : E) : step (back y) = y := by
  let b := y.1 - 2 * y.2
  have e : (1 / 2 : ℂ) * (back y).2 - (back y).1 = b := by unfold back b; ring
  have a : 1 + (back y).1 = (1 + y.1) * Complex.exp (-b) := by unfold back b; ring
  simp only [step, e, a, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  ext <;> simp [b]

private lemma step_smooth : ContDiff ℂ 1 step := by
  unfold step
  fun_prop

private lemma back_smooth : ContDiff ℂ 1 back := by
  unfold back
  fun_prop

private def F := step ∘ step
private def G := back ∘ back

private lemma F_zero : F 0 = 0 := by simp [F, step_zero]

private def D (x : E) := (4 : ℂ) • F x - x

private lemma D_zero : D 0 = 0 := by simp [D, F_zero]

private lemma D_deriv : HasFDerivAt D (0 : E →L[ℂ] E) 0 := by
  have u := @hasFDerivAt_fst ℂ _ ℂ _ _ ℂ _ _ (0 : E)
  have v := @hasFDerivAt_snd ℂ _ ℂ _ _ ℂ _ _ (0 : E)
  have b := (v.const_mul (1 / 2 : ℂ)).sub u
  have a := ((u.const_add 1).mul b.cexp).sub_const 1
  have h : HasFDerivAt step
      (((1 / 2 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
       ((1 / 2 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ)) 0 := by
    convert! a.prodMk ((a.sub b).const_mul (1 / 2 : ℂ)) using 1
    ext <;> simp
  have h' := h
  rw [← step_zero] at h'
  convert! ((h'.comp 0 h).const_smul (4 : ℂ)).sub (hasFDerivAt_id (𝕜 := ℂ) (0 : E))
    using 1
  ext <;> simp <;> ring

private lemma F_smooth : ContDiff ℂ 1 F := step_smooth.comp step_smooth

private lemma D_smooth : ContDiff ℂ 1 D :=
  (F_smooth.const_smul (4 : ℂ)).sub contDiff_id

private lemma contracting :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball (0 : E) r,
      ‖F x‖ ≤ 3 / 8 * ‖x‖ ∧ ‖D x‖ ≤ (r / 2) * (‖x‖ / r) ^ 2 := by
  have ho : D =o[𝓝 (0 : E)] fun x => x := by
    simpa [D_zero] using D_deriv.isLittleO
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (ho.bound (by norm_num : (0 : ℝ) < 1/2))
  have hd : MapsTo D (ball 0 r) (closedBall (D 0) (r / 2)) := by
    intro x hx
    rw [mem_closedBall, D_zero, dist_zero_right]
    refine (h (mem_ball.mp hx)).trans ?_
    rw [mem_ball, dist_zero_right] at hx
    linarith
  refine ⟨r, hr, fun x hx => ⟨?_, ?_⟩⟩
  · have ht := norm_add_le (D x) x
    rw [show D x + x = (4 : ℂ) • F x by simp [D], norm_smul] at ht
    norm_num at ht
    linarith [h (mem_ball.mp hx)]
  · have he := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO
      (n := 1) (D_smooth.differentiable one_ne_zero).differentiableOn hd
      (by simpa [D_zero] using ho.norm_right) hx
    simpa [D_zero] using he

-- Successive differences of the rescaled iterates form a normally convergent series
-- near zero. The quadratic estimate above gives a geometric ratio of 4 * (3 / 8) ^ 2.
private def term (n : ℕ) (x : E) := (4 : ℂ) ^ n • D (F^[n] x)

private lemma iter_smooth {f : E → E} (h : ContDiff ℂ 1 f) (n : ℕ) :
    ContDiff ℂ 1 f^[n] := by
  induction n with
  | zero => exact contDiff_id
  | succ n ih => exact ih.comp h

private lemma term_smooth (n : ℕ) : ContDiff ℂ 1 (term n) :=
  (D_smooth.comp (iter_smooth F_smooth n)).const_smul _

private lemma term_zero (n : ℕ) : term n 0 = 0 := by
  simp [term, Function.iterate_fixed F_zero, D_zero]

private lemma term_deriv (n : ℕ) : fderiv ℂ (term n) 0 = 0 := by
  have h := D_deriv
  rw [← Function.iterate_fixed F_zero n] at h
  have e := (h.comp 0 (((iter_smooth F_smooth n).differentiable one_ne_zero) 0).hasFDerivAt
    ).const_smul ((4 : ℂ) ^ n)
  simpa using! e.fderiv

private lemma term_bound :
    ∃ r : ℝ, 0 < r ∧ ∀ n x, x ∈ ball (0 : E) r →
      ‖term n x‖ ≤ r / 2 * (9 / 16) ^ n := by
  obtain ⟨r, hr, h⟩ := contracting
  refine ⟨r, hr, fun n x hx => ?_⟩
  have hi (m : ℕ) : ‖F^[m] x‖ < (3 / 8 : ℝ) ^ m * r ∧ F^[m] x ∈ ball 0 r := by
    induction m with
    | zero => simpa [mem_ball] using hx
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hlt := (h _ ih.2).1.trans_lt (mul_lt_mul_of_pos_left ih.1 (by norm_num))
      rw [pow_succ', mul_assoc]
      refine ⟨hlt, ?_⟩
      rw [mem_ball, dist_zero_right]
      have hh := ih.2
      rw [mem_ball, dist_zero_right] at hh
      linarith [(h _ ih.2).1]
  rw [term, norm_smul, norm_pow]
  norm_num
  calc
    _ ≤ 4 ^ n * (r / 2 * ((3 / 8 : ℝ) ^ n) ^ 2) := by
      gcongr
      refine (h _ (hi n).2).2.trans ?_
      gcongr
      exact (div_le_iff₀ hr).mpr (hi n).1.le
    _ = _ := by
      rw [pow_right_comm, ← mul_assoc, mul_comm _ (r / 2), mul_assoc, ← mul_pow]
      norm_num

private def L (x : E) := x + ∑' n, term n x

private lemma L_zero : L 0 = 0 := by simp [L, term_zero]

private lemma summable_ratio : Summable fun n : ℕ => (9 / 16 : ℝ) ^ n :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma L_conjugates : ∀ᶠ x in 𝓝 (0 : E), L x = (4 : ℂ) • L (F x) := by
  obtain ⟨r, hr, h⟩ := term_bound
  filter_upwards [ball_mem_nhds (0 : E) hr] with x hx
  have hs : Summable fun n => term n x :=
    (summable_ratio.mul_left (r / 2)).of_norm_bounded fun n => h n x hx
  have e : (fun n => term (n + 1) x) = fun n => (4 : ℂ) • term n (F x) := by
    funext n
    simp [term, pow_succ', Function.iterate_succ_apply, mul_smul]
  unfold L
  rw [hs.tsum_eq_zero_add, e, tsum_const_smul'', smul_add]
  simp [term, D, ← add_assoc]

-- Schwarz's derivative estimate on the smaller ball justifies termwise differentiation.
private lemma L_regular :
    ContDiffAt ℂ 1 L 0 ∧ HasFDerivAt L (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) 0 := by
  obtain ⟨r, hr, h⟩ := term_bound
  let s := ball (0 : E) (r / 2)
  have hs : (0 : E) ∈ s := mem_ball_self (by positivity)
  let d := fun n => fderiv ℂ (term n)
  have hd (n : ℕ) (x : E) (_ : x ∈ s) : HasFDerivAt (term n) (d n x) x :=
    ((term_smooth n).differentiable one_ne_zero x).hasFDerivAt
  have hb (n : ℕ) (x : E) (hx : x ∈ s) : ‖d n x‖ ≤ 2 * (9 / 16 : ℝ) ^ n := by
    have hsub : ball x (r / 2) ⊆ ball 0 r := by
      intro y hy
      rw [mem_ball] at hy ⊢
      have hx' := mem_ball.mp hx
      linarith [dist_triangle y x 0]
    have hm : MapsTo (term n) (ball x (r / 2))
        (closedBall (term n x) (r / 2 * (9 / 16) ^ n + r / 2 * (9 / 16) ^ n)) := by
      intro y hy
      rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add (h n y (hsub hy))
        (h n x (hsub (mem_ball_self (by positivity)))))
    refine (Complex.norm_fderiv_le_div_of_mapsTo_ball
      ((term_smooth n).differentiable one_ne_zero).differentiableOn hm
      (by positivity)).trans ?_
    rw [div_le_iff₀ (by positivity : 0 < r / 2)]
    exact le_of_eq (by ring)
  have hc : ContinuousOn (fun x => ∑' n, d n x) s :=
    continuousOn_tsum (fun n => ((term_smooth n).continuous_fderiv one_ne_zero).continuousOn)
      (summable_ratio.mul_left 2) hb
  have ha (x : E) (hx : x ∈ s) := hasFDerivAt_tsum_of_isPreconnected
    (summable_ratio.mul_left 2) isOpen_ball (convex_ball (0 : E) (r / 2)).isPreconnected
    hd hb hs (by simp [term_zero]) hx
  have hL (x : E) (hx : x ∈ s) : HasFDerivAt L
      (ContinuousLinearMap.id ℂ E + ∑' n, d n x) x :=
    (hasFDerivAt_id x).add (ha x hx)
  refine ⟨contDiffAt_one_iff.mpr ⟨_, s, isOpen_ball.mem_nhds hs,
    continuousOn_const.add hc, hL⟩, ?_⟩
  simpa [d, term_deriv] using hL 0 hs

private lemma local_chart :
    ∃ (B : E → E) (r : ℝ), B 0 = 0 ∧ 0 < r ∧ ∀ y ∈ ball (0 : E) r,
      DifferentiableAt ℂ B y ∧ DifferentiableAt ℂ L (B y) ∧
      1 + (B y).1 ≠ 0 ∧ L (B y) = y ∧ F (B y) = B ((4 : ℂ)⁻¹ • y) ∧
      ∀ᶠ z in 𝓝 (B y), B (L z) = z := by
  obtain ⟨hc, hd⟩ := L_regular
  let B := hc.localInverse hd one_ne_zero
  have hB : ContDiffAt ℂ 1 B 0 := by
    simpa only [L_zero] using hc.to_localInverse hd one_ne_zero
  have h0 : B 0 = 0 := by
    simpa only [L_zero] using hc.localInverse_apply_image hd one_ne_zero
  have he := hc.hasStrictFDerivAt hd one_ne_zero
  have h₁ : ∀ᶠ z in 𝓝 (0 : E), B (L z) = z := he.eventually_left_inverse
  have h₂ : ∀ᶠ y in 𝓝 (0 : E), L (B y) = y := by
    have hi := he.eventually_right_inverse
    rw [L_zero] at hi
    exact hi
  have ht : Tendsto B (𝓝 0) (𝓝 0) := by
    simpa only [h0] using hB.continuousAt.tendsto
  have hf : Tendsto F (𝓝 0) (𝓝 0) := by
    simpa only [F_zero] using (F_smooth.continuous.tendsto (0 : E))
  have hn : ∀ᶠ z in 𝓝 (0 : E), 1 + z.1 ≠ 0 :=
    (show Continuous (fun z : E => 1 + z.1) by fun_prop).continuousAt.eventually_ne
      (by simp)
  suffices ∀ᶠ y in 𝓝 (0 : E), DifferentiableAt ℂ B y ∧ DifferentiableAt ℂ L (B y) ∧
      1 + (B y).1 ≠ 0 ∧ L (B y) = y ∧ F (B y) = B ((4 : ℂ)⁻¹ • y) ∧
      ∀ᶠ z in 𝓝 (B y), B (L z) = z by
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp this
    exact ⟨B, r, h0, hr, fun _ hy => h (mem_ball.mp hy)⟩
  filter_upwards [hB.eventually (by simp), ht.eventually (hc.eventually (by simp)),
    ht.eventually hn, h₂, ht.eventually L_conjugates, ht.eventually (hf.eventually h₁),
    ht.eventually h₁.eventually_nhds] with y a b c d e f g
  refine ⟨a.differentiableAt one_ne_zero, b.differentiableAt one_ne_zero, c, d, ?_, g⟩
  rw [d] at e
  rw [← f, show (4 : ℂ)⁻¹ • y = L (F (B y)) by
    conv_lhs => rw [e, inv_smul_smul₀ (by norm_num : (4 : ℂ) ≠ 0)]]

private lemma FG : Function.LeftInverse F G := by
  intro x
  simp [F, G, step_back]

private lemma GF : Function.LeftInverse G F := by
  intro x
  simp [F, G, back_step]

private lemma G_mem (x : E) : 1 + (G x).1 ≠ 0 ↔ 1 + x.1 ≠ 0 := by
  rw [← step_mem, ← step_mem (step (G x))]
  exact (show 1 + (F (G x)).1 ≠ 0 ↔ _ by rw [FG x])

private def scale (n : ℕ) (x : E) := ((4 : ℂ)⁻¹) ^ n • x

private lemma scale_small (x : E) {r : ℝ} (hr : 0 < r) :
    ∃ n, scale n x ∈ ball (0 : E) r := by
  have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (by norm_num : ‖(4 : ℂ)⁻¹‖ < 1)).smul_const x
  rw [zero_smul] at h
  exact (h.eventually (ball_mem_nhds _ hr)).exists

private lemma scale_next (n : ℕ) (x : E) :
    scale (n + 1) x = (4 : ℂ)⁻¹ • scale n x := by simp [scale, pow_succ', mul_smul]

private lemma scale_diff (n : ℕ) : Differentiable ℂ (scale n) :=
  (differentiable_id (𝕜 := ℂ) (E := E)).const_smul (((4 : ℂ)⁻¹) ^ n)

private lemma scale_shrinks {x : E} {r : ℝ} {n : ℕ} (hx : scale n x ∈ ball 0 r) :
    scale (n + 1) x ∈ ball 0 r := by
  rw [mem_ball, dist_zero_right] at hx ⊢
  rw [scale_next, norm_smul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)) hx

private lemma scale_later {x : E} {r : ℝ} {n m : ℕ} (hx : scale n x ∈ ball 0 r)
    (hn : n ≤ m) : scale m x ∈ ball 0 r := by
  induction m, hn using Nat.le_induction with
  | base => exact hx
  | succ _ _ ih => exact scale_shrinks ih

private lemma G_iter_mem (n : ℕ) (x : E) : 1 + (G^[n] x).1 ≠ 0 ↔ 1 + x.1 ≠ 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', G_mem, ih]

-- Extend the chart by pulling back from a sufficiently small scale.
private lemma basin :
    ∃ A : E → E, A 0 = 0 ∧ Differentiable ℂ A ∧ Function.Injective A ∧
      (∀ x, 1 + (A x).1 ≠ 0) ∧ IsOpen (range A) ∧
      ∀ x ∈ range A, DifferentiableAt ℂ (Function.invFun A) x := by
  obtain ⟨B, r, hB, hr, h⟩ := local_chart
  let P (n : ℕ) (x : E) := G^[n] (B (scale n x))
  have stable (x : E) (n m : ℕ) (hx : scale n x ∈ ball 0 r) (hn : n ≤ m) :
      P m x = P n x := by
    induction m, hn using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      refine Eq.trans ?_ ih
      unfold P
      rw [Function.iterate_succ_apply, scale_next,
        ← (h _ (scale_later hx hm)).2.2.2.2.1, GF _]
  choose k hk using fun x => scale_small x hr
  let A (x : E) := P (k x) x
  have formula (x : E) (n : ℕ) (hx : scale n x ∈ ball 0 r) : A x = P n x := by
    rcases le_total n (k x) with hn | hn
    · exact stable x n _ hx hn
    · exact (stable x _ _ (hk x) hn).symm
  have ai : Function.Injective A := by
    intro x y he
    let n := max (k x) (k y)
    have hx := scale_later (hk x) (show k x ≤ n from le_max_left _ _)
    have hy := scale_later (hk y) (show k y ≤ n from le_max_right _ _)
    rw [formula x n hx, formula y n hy] at he
    have hb := (FG.iterate n).injective he
    have hs := congrArg L hb
    rw [(h _ hx).2.2.2.1, (h _ hy).2.2.2.1] at hs
    exact smul_right_injective E (by norm_num : ((4 : ℂ)⁻¹) ^ n ≠ 0) hs
  have localInv (x : E) : range A ∈ 𝓝 (A x) ∧
      DifferentiableAt ℂ (Function.invFun A) (A x) := by
    let n := k x
    let c := ((4 : ℂ)⁻¹) ^ n
    have cn : c ≠ 0 := by unfold c; norm_num
    let J (z : E) := c⁻¹ • L (F^[n] z)
    have eq : F^[n] (A x) = B (scale n x) := (FG.iterate n) _
    have hd := (iter_smooth F_smooth n).differentiable one_ne_zero (A x)
    have hl : DifferentiableAt ℂ L (F^[n] (A x)) := by
      rw [eq]
      exact (h _ (hk x)).2.1
    have hj : DifferentiableAt ℂ J (A x) := (hl.comp _ hd).const_smul c⁻¹
    have h₁ : ∀ᶠ z in 𝓝 (A x), B (L (F^[n] z)) = F^[n] z := by
      refine hd.continuousAt.tendsto.eventually (p := fun z => B (L z) = z) ?_
      rw [eq]
      exact (h _ (hk x)).2.2.2.2.2
    have h₂ : ∀ᶠ z in 𝓝 (A x), L (F^[n] z) ∈ ball 0 r := by
      refine (hl.comp _ hd).continuousAt.tendsto.eventually (p := fun y => y ∈ ball 0 r) ?_
      rw [Function.comp_apply, eq, (h _ (hk x)).2.2.2.1]
      exact isOpen_ball.mem_nhds (hk x)
    have e : ∀ᶠ z in 𝓝 (A x), A (J z) = z := by
      filter_upwards [h₁, h₂] with z hz hz'
      have es : scale n (J z) = L (F^[n] z) := smul_inv_smul₀ cn _
      rw [formula _ n (es.symm ▸ hz' : scale n (J z) ∈ ball 0 r)]
      unfold P
      rw [es, hz, GF.iterate n z]
    refine ⟨e.mono fun z hz => ⟨J z, hz⟩, hj.congr_of_eventuallyEq ?_⟩
    filter_upwards [e] with z hz
    exact ai ((Function.invFun_eq ⟨_, hz⟩).trans hz.symm)
  refine ⟨A, ?_, ?_, ai, ?_, isOpen_iff_mem_nhds.mpr ?_, ?_⟩
  · rw [formula 0 0 (by simpa [scale] using mem_ball_self (x := (0 : E)) hr)]
    simp [P, scale, hB]
  · intro x
    have hb := (h _ (hk x)).1.comp x (scale_diff (k x) x)
    have hg := (iter_smooth (back_smooth.comp back_smooth) (k x)).differentiable one_ne_zero
    have hp : DifferentiableAt ℂ (P (k x)) x := (hg _).comp _ hb
    refine hp.congr_of_eventuallyEq ?_
    filter_upwards [((scale_diff (k x) x).continuousAt.tendsto.eventually
      (isOpen_ball.eventually_mem (hk x)))] with y hy
    exact formula y _ hy
  · intro x
    exact (G_iter_mem _ _).mpr (h _ (hk x)).2.2.1
  · rintro _ ⟨x, rfl⟩
    exact (localInv x).1
  · rintro _ ⟨x, rfl⟩
    exact (localInv x).2

private abbrev V := Fin 2 → ℂ

private def pair : V ≃L[ℂ] E := ContinuousLinearEquiv.finTwoArrow ℂ ℂ

-- With u = x.2 / s the new coordinates are z = (1 + x.1) * exp u and w = z ^ n * u.
-- Recovering u from w requires z ≠ 0, the condition ensured by the basin construction.
private def twist (s : ℂ) (n : ℕ) (x : E) : E :=
  let u := x.2 / s
  let z := (1 + x.1) * Complex.exp u
  (z, z ^ n * u)

private def untwist (s : ℂ) (n : ℕ) (y : E) : E :=
  let u := y.2 / y.1 ^ n
  (y.1 * Complex.exp (-u) - 1, s * u)

private lemma twist_diff (s : ℂ) (n : ℕ) : Differentiable ℂ (twist s n) := by
  unfold twist
  fun_prop

private lemma untwist_diff (s : ℂ) (n : ℕ) (y : E) (hy : y.1 ≠ 0) :
    DifferentiableAt ℂ (untwist s n) y := by
  unfold untwist
  fun_prop (disch := exact pow_ne_zero _ hy)

private lemma twist_ne (s : ℂ) (n : ℕ) (x : E) (hx : 1 + x.1 ≠ 0) :
    (twist s n x).1 ≠ 0 := mul_ne_zero hx (Complex.exp_ne_zero _)

private lemma untwist_twist {s : ℂ} (hs : s ≠ 0) (n : ℕ) (x : E) (hx : 1 + x.1 ≠ 0) :
    untwist s n (twist s n x) = x := by
  have hz := pow_ne_zero n (twist_ne s n x hx)
  change ((twist s n x).1 * Complex.exp
    (-((twist s n x).1 ^ n * (x.2 / s) / (twist s n x).1 ^ n)) - 1,
    s * ((twist s n x).1 ^ n * (x.2 / s) / (twist s n x).1 ^ n)) = x
  rw [mul_div_cancel_left₀ _ hz, mul_div_cancel₀ _ hs]
  simp [twist, mul_assoc, ← Complex.exp_add]

private lemma twist_untwist {s : ℂ} (hs : s ≠ 0) (n : ℕ) (y : E) (hy : y.1 ≠ 0) :
    twist s n (untwist s n y) = y := by
  have e : (twist s n (untwist s n y)).1 = y.1 := by
    simp [twist, untwist, mul_div_cancel_left₀ _ hs, mul_assoc, ← Complex.exp_add]
  refine Prod.ext e ?_
  change (twist s n (untwist s n y)).1 ^ n * (s * (y.2 / y.1 ^ n) / s) = y.2
  rw [e, mul_div_cancel_left₀ _ hs, mul_div_cancel₀ _ (pow_ne_zero _ hy)]

private lemma twisted_domain {A : E → E} (ha : Differentiable ℂ A)
    (hi : Function.Injective A) (hn : ∀ x, 1 + (A x).1 ≠ 0) (ho : IsOpen (range A))
    (hd : ∀ x ∈ range A, DifferentiableAt ℂ (Function.invFun A) x)
    {s : ℂ} (hs : s ≠ 0) (n : ℕ) :
    ∃ Ω : Set V, IsFatouBieberbachDomain 2 Ω ∧ (∀ v ∈ Ω, (pair v).1 ≠ 0) ∧
      ∀ y : E, y.1 ≠ 0 → untwist s n y ∈ range A → pair.symm y ∈ Ω := by
  let Ω := {v : V | (pair v).1 ≠ 0 ∧ untwist s n (pair v) ∈ range A}
  let f := pair.symm ∘ twist s n ∘ A ∘ pair
  let g := pair.symm ∘ Function.invFun A ∘ untwist s n ∘ pair
  have df : Differentiable ℂ f :=
    pair.symm.differentiable.comp ((twist_diff s n).comp (ha.comp pair.differentiable))
  have hf (v : V) : f v ∈ Ω := by
    simp only [Ω, mem_ofPred_eq, f, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨twist_ne _ _ _ (hn _), _, (untwist_twist hs _ _ (hn _)).symm⟩
  have hgf (v : V) : g (f v) = v := by
    simp only [g, f, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply,
      untwist_twist hs _ _ (hn _), Function.leftInverse_invFun hi _, pair.symm_apply_apply]
  have hfg (v : V) (hv : v ∈ Ω) : f (g v) = v := by
    have he : A (Function.invFun A (untwist s n (pair v))) = untwist s n (pair v) :=
      Function.invFun_eq hv.2
    simp only [g, f, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply, he,
      twist_untwist hs _ _ hv.1, pair.symm_apply_apply]
  have hopen : IsOpen Ω := by
    refine isOpen_iff_mem_nhds.mpr fun v hv => ?_
    have hc := (untwist_diff s n _ hv.1).continuousAt.comp (pair.continuousAt (x := v))
    exact Filter.inter_mem (pair.continuousAt.fst.eventually_ne hv.1)
      (hc.preimage_mem_nhds (ho.mem_nhds hv.2))
  have hc : IsConnected Ω := by
    have e : Ω = range f :=
      Subset.antisymm (fun v hv => ⟨_, hfg v hv⟩) (range_subset_iff.mpr hf)
    rw [e]
    exact isConnected_range df.continuous
  have hp : Ω ≠ univ := by
    intro e
    have hz : (0 : V) ∈ Ω := e.symm ▸ mem_univ _
    exact hz.1 (by simp)
  have dg : DifferentiableOn ℂ g Ω := by
    intro v hv
    have hu := (untwist_diff s n _ hv.1).comp v (pair.differentiable v)
    exact ((pair.symm.differentiable _).comp v ((hd _ hv.2).comp v hu)).differentiableWithinAt
  refine ⟨Ω, ⟨hc.nonempty, hopen, hc, hp, f, g, df.differentiableOn, dg,
    fun x _ => hf x, hgf, hfg⟩, fun _ hv => hv.1, ?_⟩
  intro y hy hy'
  simpa only [Ω, mem_ofPred_eq, ContinuousLinearEquiv.apply_symm_apply] using And.intro hy hy'

private def R : ℝ := Real.pi + 1

private lemma R_pos : 0 < R := by unfold R; positivity

private def patch (n : ℕ) (x : E) : E :=
  let z := Complex.exp (x.1 + x.2)
  (z, z ^ n * x.2)

private def K (δ : ℝ) (n : ℕ) : Set E :=
  patch n '' (closedBall (0 : ℂ) (2 * δ) ×ˢ closedBall (0 : ℂ) R)

private lemma compact_K (δ : ℝ) (n : ℕ) : IsCompact (K δ n) :=
  ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
    (by unfold patch; fun_prop : Continuous (patch n))

-- A single radius works for all powers, since untwisting the patch cancels the power.
private lemma domains :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ n : ℕ, ∃ Ω : Set V, IsFatouBieberbachDomain 2 Ω ∧
      (∀ v ∈ Ω, (pair v).1 ≠ 0) ∧ pair.symm '' K δ n ⊆ Ω := by
  obtain ⟨A, h0, ha, hi, hn, ho, hd⟩ := basin
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (show (0 : E) ∈ range A
    from ⟨0, h0⟩))
  have hexp : ∀ᶠ v : ℂ in 𝓝 0, ‖Complex.exp v - 1‖ < r := by
    simpa [mem_ball, dist_eq_norm] using
      (Complex.continuous_exp.tendsto 0).eventually (ball_mem_nhds _ hr)
  obtain ⟨b, hb, he⟩ := Metric.eventually_nhds_iff.mp hexp
  let δ := min (b / 3) 1
  have hr' := R_pos
  let s : ℂ := ↑(r / (R + 1))
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  refine ⟨δ, by unfold δ; positivity, min_le_right _ _, fun n => ?_⟩
  obtain ⟨Ω, hΩ, hnz, hmem⟩ := twisted_domain ha hi hn ho hd hs n
  refine ⟨Ω, hΩ, hnz, ?_⟩
  rintro _ ⟨_, ⟨⟨v, u⟩, ⟨hv, hu⟩, rfl⟩, rfl⟩
  have hz := Complex.exp_ne_zero (v + u)
  apply hmem _ hz
  have e : untwist s n (patch n (v, u)) = (Complex.exp v - 1, s * u) := by
    simp [untwist, patch, mul_div_cancel_left₀ _ (pow_ne_zero n hz), ← Complex.exp_add]
  rw [e]
  apply hsub
  rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
  change v ∈ closedBall (0 : ℂ) (2 * δ) at hv
  change u ∈ closedBall (0 : ℂ) R at hu
  rw [mem_closedBall, dist_zero_right] at hu
  rw [mem_closedBall] at hv
  refine ⟨he (by linarith [show δ ≤ b / 3 from min_le_left _ _]), ?_⟩
  rw [norm_mul, show ‖s‖ = r / (R + 1) by
    unfold s
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (by linarith) hr

private lemma exp_estimates {M δ : ℝ} {n : ℕ} (hm : 0 < M) (hn : 4 * M ≤ n * δ)
    {t : ℂ} (ht : ‖t‖ = 1) :
    (0 ≤ t.re →
      ‖Complex.exp (M * (t ^ 2 - 2 * t))‖ ≤ Real.exp (-M)) ∧
    (t.re ≤ 0 → Real.exp (n * (δ * t.re)) *
      ‖Complex.exp (M * (t ^ 2 - 2 * t))‖ ≤ Real.exp (-M)) := by
  have hb := Complex.abs_re_le_norm t
  rw [ht, abs_le] at hb
  have he : (t ^ 2 - 2 * t).re = 2 * t.re ^ 2 - 1 - 2 * t.re := by
    have h := Complex.sq_norm_sub_sq_re t
    rw [ht] at h
    simp [sq]
    nlinarith
  rw [Complex.norm_exp, Complex.re_ofReal_mul, he]
  constructor
  · intro h
    rw [Real.exp_le_exp]
    have hh : 2 * t.re ^ 2 - 1 - 2 * t.re ≤ -1 := by nlinarith [hb.2]
    simpa using mul_le_mul_of_nonneg_left hh hm.le
  · intro h
    rw [← Real.exp_add, Real.exp_le_exp]
    have hh : 2 * t.re ^ 2 - 1 - 2 * t.re ≤ -1 - 4 * t.re := by nlinarith [hb.1]
    linarith [mul_le_mul_of_nonneg_left hh hm.le, mul_le_mul_of_nonpos_right hn h]

private lemma parameters {δ : ℝ} (hd : 0 < δ) :
    ∃ (M : ℝ) (n : ℕ), 0 < M ∧ 4 * M ≤ n * δ ∧ 2 * R * Real.exp (-M) ≤ δ := by
  let M := 2 * R / δ
  have hr := R_pos
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * M / δ)
  refine ⟨M, n, hm, ((div_lt_iff₀ hd).mp hn).le, ?_⟩
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm δ]
  exact (div_le_iff₀ hd).mp (show M ≤ Real.exp M by linarith [Real.add_one_le_exp M])

-- The exponential perturbation is small on the right semicircle. On the left, the
-- power of the first coordinate compensates for its growth.
private lemma discs {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ n : ℕ, ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ ≤ R →
      ∃ φ : ℂ → E, Differentiable ℂ φ ∧ φ 0 = (z, w) ∧ φ 1 ∈ K δ n ∧
        ∀ t : ℂ, ‖t‖ = 1 → φ t ∈ K δ n ∨ (‖(φ t).1‖ ≤ 1 ∧ ‖(φ t).2‖ ≤ R) := by
  obtain ⟨M, n, hm, hn, hsmall⟩ := parameters hd
  refine ⟨n, fun z w hz hw => ?_⟩
  have hz' : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  let l := Complex.log z
  have hl : ‖l‖ ≤ Real.pi := by
    refine (Complex.norm_le_abs_re_add_abs_im l).trans ?_
    simpa [l, Complex.log_re, Complex.log_im, hz] using Complex.abs_arg_le_pi z
  let d := w / z ^ n - l
  have hD : ‖d‖ ≤ 2 * R := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_pow, hz, one_pow, div_one]
    unfold R at hw ⊢
    linarith
  let Z (t : ℂ) := z * Complex.exp (δ * t)
  let H (t : ℂ) := Complex.exp (M * (t ^ 2 - 2 * t))
  let φ (t : ℂ) : E := (Z t, Z t ^ n * (l + d * H t))
  have hφ : Differentiable ℂ φ := by
    unfold φ Z H
    fun_prop
  have h0 : φ 0 = (z, w) := by
    simp [φ, Z, H, d, mul_div_cancel₀ _ (pow_ne_zero n hz')]
  have right (t : ℂ) (ht : ‖t‖ = 1) (hre : 0 ≤ t.re) : φ t ∈ K δ n := by
    have h₁ : ‖d * H t‖ ≤ δ := by
      rw [norm_mul]
      exact (mul_le_mul hD ((exp_estimates hm hn ht).1 hre) (norm_nonneg _)
        (by linarith [R_pos])).trans hsmall
    let u := l + d * H t
    let v := (δ : ℂ) * t - d * H t
    have hu : ‖u‖ ≤ R :=
      (norm_add_le _ _).trans (by unfold R; linarith)
    have hv : ‖v‖ ≤ 2 * δ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le, ht]
      linarith
    have e : Complex.exp (v + u) = Z t := by
      rw [show v + u = l + (δ : ℂ) * t by unfold v u; ring, Complex.exp_add,
        Complex.exp_log hz']
    refine ⟨(v, u), ⟨?_, ?_⟩, ?_⟩
    · simpa [mem_closedBall] using hv
    · simpa [mem_closedBall] using hu
    · change (Complex.exp (v + u), Complex.exp (v + u) ^ n * u) = φ t
      rw [e]
  refine ⟨φ, hφ, h0, right 1 (by simp) (by simp), fun t ht => ?_⟩
  rcases le_total 0 t.re with hre | hre
  · exact Or.inl (right t ht hre)
  right
  have he : ‖Z t‖ = Real.exp (δ * t.re) := by
    unfold Z
    rw [norm_mul, hz, one_mul, Complex.norm_exp, Complex.re_ofReal_mul]
  have hZ : ‖Z t‖ ≤ 1 := by
    rw [he, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hd.le hre
  have h₂ : ‖Z t ^ n * (d * H t)‖ ≤ δ := by
    rw [norm_mul, norm_mul, norm_pow, he, ← Real.exp_nat_mul, mul_left_comm]
    exact (mul_le_mul hD ((exp_estimates hm hn ht).2 hre) (by positivity)
      (by linarith [R_pos])).trans hsmall
  have h₃ : ‖Z t ^ n * l‖ ≤ Real.pi := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hZ)).trans hl
  refine ⟨hZ, ?_⟩
  change ‖Z t ^ n * (l + d * H t)‖ ≤ R
  rw [mul_add]
  exact (norm_add_le _ _).trans (by unfold R; linarith)

private lemma bidisc_max {q : E → ℂ} (hq : Differentiable ℂ q) :
    ∃ z w : ℂ, ‖z‖ = 1 ∧ ‖w‖ ≤ R ∧
      ∀ a b : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ R → ‖q (a, b)‖ ≤ ‖q (z, w)‖ := by
  let D := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) R
  have hc : IsCompact D := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hn : D.Nonempty := ⟨(0, 0), mem_closedBall_self zero_le_one,
    mem_closedBall_self R_pos.le⟩
  obtain ⟨⟨a, w⟩, ⟨ha, hw⟩, hmax⟩ := hc.exists_isMaxOn hn hq.continuous.norm.continuousOn
  have hf : Differentiable ℂ (fun b : ℂ => q (b, w)) := hq.comp
    (differentiable_id.prodMk (differentiable_const w))
  obtain ⟨z, hz, hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (isBounded_ball (x := (0 : ℂ)) (r := 1)) (nonempty_ball.mpr zero_lt_one) hf.diffContOnCl
  rw [frontier_ball _ one_ne_zero, mem_sphere, dist_zero_right] at hz
  rw [closure_ball _ one_ne_zero] at hm
  refine ⟨z, w, hz, ?_, fun x y hx hy => ?_⟩
  · simpa [mem_closedBall] using hw
  · have hxy : (x, y) ∈ D := ⟨by simpa [mem_closedBall] using hx,
      by simpa [mem_closedBall] using hy⟩
    exact (hmax hxy).trans (hm ha)

-- If the whole compact set lay below the bidisc maximum, the disc through a maximizing
-- point would attain its maximum at the center but have a smaller value at 1.
private lemma hull {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ n : ℕ, ∀ q : E → ℂ, Differentiable ℂ q → q 0 = 1 →
      ∃ x ∈ K δ n, 1 ≤ ‖q x‖ := by
  obtain ⟨n, h⟩ := discs hd hd'
  refine ⟨n, fun q hq h0 => ?_⟩
  obtain ⟨z, w, hz, hw, hmax⟩ := bidisc_max hq
  obtain ⟨φ, hφ, he, h1, hb⟩ := h z w hz hw
  have hlo : 1 ≤ ‖q (z, w)‖ := by
    have hh := hmax 0 0 (by simp) (by simpa using R_pos.le)
    rw [show ((0, 0) : E) = 0 from rfl, h0, norm_one] at hh
    exact hh
  by_contra! hlt
  have hf := (hq.comp hφ).diffContOnCl (s := ball (0 : ℂ) 1)
  have hm : IsMaxOn (norm ∘ q ∘ φ) (ball (0 : ℂ) 1) 0 := by
    intro t ht
    change ‖(q ∘ φ) t‖ ≤ ‖q (φ 0)‖
    rw [he]
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hf ?_
      (subset_closure ht)
    intro u hu
    rw [frontier_ball _ one_ne_zero, mem_sphere, dist_zero_right] at hu
    rcases hb u hu with hu' | ⟨hu₁, hu₂⟩
    · exact (hlt _ hu').le.trans hlo
    · exact hmax _ _ hu₁ hu₂
  have eq : ‖q (φ 1)‖ = ‖q (φ 0)‖ :=
    Complex.norm_eqOn_closedBall_of_isMaxOn hf hm (show (1 : ℂ) ∈ closedBall 0 1 by simp)
  rw [he] at eq
  exact (hlt _ h1).not_ge (eq.symm ▸ hlo)

private lemma eval_diff (p : MvPolynomial (Fin 2) ℂ) :
    Differentiable ℂ (fun v : V => MvPolynomial.eval v p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact differentiable_const _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (differentiable_apply _)

/--
Resolved true: Wold constructed a Fatou-Bieberbach domain `Ω` in ℂ² which is not Runge in ℂ². Two
ambient spaces enter: his Theorem 1 gives `Ω ⊂ ℂ* × ℂ` that is Runge in ℂ* × ℂ but not in ℂ². `Ω`
contains a compact union `Y` of two disjoint totally real discs that is holomorphically convex in
ℂ* × ℂ (hull taken with functions holomorphic on ℂ* × ℂ), while the polynomial hull of `Y` in ℂ²
contains the origin, so it is not contained in `Ω`. A Runge Fatou-Bieberbach domain in ℂ², being
biholomorphic to ℂ² and hence Stein, contains the polynomial hull of each of its compact subsets, so
`Ω` is not Runge in ℂ². The Fatou-Bieberbach hypothesis matters here: ℂ² \ {0} is Runge, yet the
polynomial hull of the unit sphere, which it contains, contains the origin. Source: G. Buzzard, J.
E. Fornæss, E. A. Gavosto, S. G. Krantz (eds.), The Several Complex Variables Problem List,
arXiv:math/9509202 (1995), Problem 10.1.1; resolution: E. F. Wold, A Fatou-Bieberbach domain in ℂ²
which is not Runge, Math. Ann. 340 (2008), 775-780, arXiv:math/0702195, Theorem 1 (a
Fatou-Bieberbach domain Ω in ℂ* × ℂ which is Runge in ℂ* × ℂ but not in ℂ²) and §2 (the set Y,
holomorphically convex in ℂ* × ℂ by Lemma 3.1, whose polynomial hull contains the origin); cited as
such in E. F. Wold, A long ℂ² which is not Stein, Ark. Mat. 48 (2010), 207-210, §1 ('the
construction of a non-Runge Fatou-Bieberbach domain in ℂ² [6]'), and in arXiv:2603.04903, §1 ('The
long-standing question whether there exist non-Runge Fatou-Bieberbach domains in ℂⁿ was settled by
Wold in the positive'), https://arxiv.org/abs/2603.04903.
-/
public theorem nonRungeFatouBieberbachDomainExists_holds :
    nonRungeFatouBieberbachDomainExists := by
  obtain ⟨δ, hd, hd', h⟩ := domains
  obtain ⟨n, hmax⟩ := hull hd hd'
  obtain ⟨Ω, hΩ, hne, hsub⟩ := h n
  refine ⟨Ω, hΩ, fun hr => ?_⟩
  let f (v : V) := (pair v).1⁻¹
  have hf : DifferentiableOn ℂ f Ω :=
    pair.differentiable.fst.differentiableOn.inv hne
  have hc := compact_K δ n
  obtain ⟨C, hC, hb⟩ := (hc.image continuous_fst).isBounded.exists_pos_norm_le
  obtain ⟨p, hp⟩ := hr f hf _ hsub (hc.image pair.symm.continuous) C⁻¹ (by positivity)
  let q (x : E) := 1 - x.1 * MvPolynomial.eval (pair.symm x) p
  have hq : Differentiable ℂ q :=
    (differentiable_const _).sub
      (differentiable_fst.mul ((eval_diff p).comp pair.symm.differentiable))
  obtain ⟨x, hx, hx'⟩ := hmax q hq (by simp [q])
  have hn : x.1 ≠ 0 := by
    simpa using hne _ (hsub (mem_image_of_mem _ hx))
  have e : q x = x.1 * (f (pair.symm x) - MvPolynomial.eval (pair.symm x) p) := by
    simp [f, q, mul_sub, hn]
  rw [e, norm_mul] at hx'
  have hlt := hp _ (mem_image_of_mem _ hx)
  exact hx'.not_gt (calc
    _ ≤ C * ‖f (pair.symm x) - MvPolynomial.eval (pair.symm x) p‖ :=
      mul_le_mul_of_nonneg_right (hb _ (mem_image_of_mem _ hx)) (norm_nonneg _)
    _ < C * C⁻¹ := mul_lt_mul_of_pos_left hlt hC
    _ = 1 := mul_inv_cancel₀ hC.ne')

end

end MathlibExt.Analysis.NonRungeFatouBieberbachAMR119Problem0060Wanted
