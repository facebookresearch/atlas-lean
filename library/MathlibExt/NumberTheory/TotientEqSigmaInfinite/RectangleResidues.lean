/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Analysis.Complex.RectilinearCycle
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Analytic.Order
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.LocalZeros
import MathlibExt.NumberTheory.ShiftedZetaMoments.DiskFactors

/-!
# Residues of a logarithmic derivative on a rectangle
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TotientEqSigmaInfinite

open Complex

/-- **Boundary values determine the boundary integral.** If `f = g` on the four sides of the
rectangle with corners `x₀ + i y₀` and `x₁ + i y₁`, their boundary integrals agree. -/
theorem boundaryIntegral_congr_sides {f g : ℂ → ℂ} {x₀ x₁ y₀ y₁ : ℝ}
    (hb : ∀ x ∈ Set.uIcc x₀ x₁, f (x + y₀ * I) = g (x + y₀ * I) ∧ f (x + y₁ * I) = g (x + y₁ * I))
    (hv : ∀ y ∈ Set.uIcc y₀ y₁, f (x₀ + y * I) = g (x₀ + y * I) ∧ f (x₁ + y * I) = g (x₁ + y * I)) :
    (RectilinearRectangle.ofBounds x₀ x₁ y₀ y₁).boundaryIntegral f =
      (RectilinearRectangle.ofBounds x₀ x₁ y₀ y₁).boundaryIntegral g := by
  unfold RectilinearRectangle.boundaryIntegral
  simp only [RectilinearRectangle.ofBounds_first_re, RectilinearRectangle.ofBounds_second_re,
    RectilinearRectangle.ofBounds_first_im, RectilinearRectangle.ofBounds_second_im]
  rw [intervalIntegral.integral_congr (fun x hx => (hb x hx).1),
    intervalIntegral.integral_congr (fun x hx => (hb x hx).2),
    intervalIntegral.integral_congr (fun y hy => (hv y hy).2),
    intervalIntegral.integral_congr (fun y hy => (hv y hy).1)]

/-- `g` is interval integrable along each of the four sides of the rectangle with corners
`x₀ + i y₀` and `x₁ + i y₁`. -/
private def SidesIntegrable (g : ℂ → ℂ) (x₀ x₁ y₀ y₁ : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => g (x + y₀ * I)) MeasureTheory.volume x₀ x₁ ∧
  IntervalIntegrable (fun x : ℝ => g (x + y₁ * I)) MeasureTheory.volume x₀ x₁ ∧
  IntervalIntegrable (fun y : ℝ => g (x₁ + y * I)) MeasureTheory.volume y₀ y₁ ∧
  IntervalIntegrable (fun y : ℝ => g (x₀ + y * I)) MeasureTheory.volume y₀ y₁

/-- A function continuous on the closed rectangle is interval integrable along its sides. -/
private theorem sidesIntegrable_of_continuousOn {g : ℂ → ℂ} {x₀ x₁ y₀ y₁ : ℝ}
    (hg : ContinuousOn g (RectilinearRectangle.ofBounds x₀ x₁ y₀ y₁).carrier) :
    SidesIntegrable g x₀ x₁ y₀ y₁ := by
  have hmaps1 : ∀ y ∈ Set.uIcc y₀ y₁, Set.MapsTo (fun x : ℝ => (x : ℂ) + y * I) (Set.uIcc x₀ x₁)
      (RectilinearRectangle.ofBounds x₀ x₁ y₀ y₁).carrier := fun y hy x hx => by
    simp [RectilinearRectangle.carrier, Complex.Rectangle, Complex.mem_reProdIm, hx, hy]
  have hmaps2 : ∀ x ∈ Set.uIcc x₀ x₁, Set.MapsTo (fun y : ℝ => (x : ℂ) + y * I) (Set.uIcc y₀ y₁)
      (RectilinearRectangle.ofBounds x₀ x₁ y₀ y₁).carrier := fun x hx y hy => by
    simp [RectilinearRectangle.carrier, Complex.Rectangle, Complex.mem_reProdIm, hx, hy]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hg.comp (by fun_prop) (hmaps1 y₀ Set.left_mem_uIcc)).intervalIntegrable
  · exact (hg.comp (by fun_prop) (hmaps1 y₁ Set.right_mem_uIcc)).intervalIntegrable
  · exact (hg.comp (by fun_prop) (hmaps2 x₁ Set.right_mem_uIcc)).intervalIntegrable
  · exact (hg.comp (by fun_prop) (hmaps2 x₀ Set.left_mem_uIcc)).intervalIntegrable

/-- The boundary integral of `g + h` is the sum of the boundary integrals when `g` and `h` are
interval integrable along the sides. -/
private theorem boundaryIntegral_add {g h : ℂ → ℂ} {x₀ x₁ y₀ y₁ : ℝ}
    (hg : SidesIntegrable g x₀ x₁ y₀ y₁) (hh : SidesIntegrable h x₀ x₁ y₀ y₁) :
    (RectilinearRectangle.ofBounds x₀ x₁ y₀ y₁).boundaryIntegral (fun z => g z + h z) =
      (RectilinearRectangle.ofBounds x₀ x₁ y₀ y₁).boundaryIntegral g +
        (RectilinearRectangle.ofBounds x₀ x₁ y₀ y₁).boundaryIntegral h := by
  unfold RectilinearRectangle.boundaryIntegral
  simp only [RectilinearRectangle.ofBounds_first_re, RectilinearRectangle.ofBounds_second_re,
    RectilinearRectangle.ofBounds_first_im, RectilinearRectangle.ofBounds_second_im]
  rw [intervalIntegral.integral_add hg.1 hh.1, intervalIntegral.integral_add hg.2.1 hh.2.1,
    intervalIntegral.integral_add hg.2.2.1 hh.2.2.1,
    intervalIntegral.integral_add hg.2.2.2 hh.2.2.2]
  simp only [smul_eq_mul]
  ring

/-- The boundary integral of `c * g` is `c` times the boundary integral of `g`. -/
private theorem boundaryIntegral_const_mul (c : ℂ) (g : ℂ → ℂ) (x₀ x₁ y₀ y₁ : ℝ) :
    (RectilinearRectangle.ofBounds x₀ x₁ y₀ y₁).boundaryIntegral (fun z => c * g z) =
      c * (RectilinearRectangle.ofBounds x₀ x₁ y₀ y₁).boundaryIntegral g := by
  unfold RectilinearRectangle.boundaryIntegral
  simp only [intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

/-- The sides are interval integrable when the function is continuous at every boundary point. -/
private theorem sidesIntegrable_of_continuousAt {g : ℂ → ℂ} {x₀ x₁ y₀ y₁ : ℝ}
    (h : ∀ z ∈ (RectilinearRectangle.ofBounds x₀ x₁ y₀ y₁).carrier,
      (z.re = x₀ ∨ z.re = x₁ ∨ z.im = y₀ ∨ z.im = y₁) → ContinuousAt g z) :
    SidesIntegrable g x₀ x₁ y₀ y₁ := by
  have hpt : ∀ x y : ℝ, x ∈ Set.uIcc x₀ x₁ → y ∈ Set.uIcc y₀ y₁ →
      ((x : ℂ) + y * I) ∈ (RectilinearRectangle.ofBounds x₀ x₁ y₀ y₁).carrier := by
    intro x y hx hy
    simp [RectilinearRectangle.carrier, Complex.Rectangle, Complex.mem_reProdIm, hx, hy]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ContinuousOn.intervalIntegrable fun x hx => ?_
    exact (ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + y₀ * I)
      (h _ (hpt x y₀ hx Set.left_mem_uIcc) (by simp)) (by fun_prop)).continuousWithinAt
  · refine ContinuousOn.intervalIntegrable fun x hx => ?_
    exact (ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + y₁ * I)
      (h _ (hpt x y₁ hx Set.right_mem_uIcc) (by simp)) (by fun_prop)).continuousWithinAt
  · refine ContinuousOn.intervalIntegrable fun y hy => ?_
    exact (ContinuousAt.comp (f := fun t : ℝ => (x₁ : ℂ) + t * I)
      (h _ (hpt x₁ y Set.right_mem_uIcc hy) (by simp)) (by fun_prop)).continuousWithinAt
  · refine ContinuousOn.intervalIntegrable fun y hy => ?_
    exact (ContinuousAt.comp (f := fun t : ℝ => (x₀ : ℂ) + t * I)
      (h _ (hpt x₀ y Set.left_mem_uIcc hy) (by simp)) (by fun_prop)).continuousWithinAt

/-- The boundary integral of a finite sum is the sum of the boundary integrals when every term is
interval integrable along the sides. -/
private theorem boundaryIntegral_finset_sum {ι : Type*} (S : Finset ι) (g : ι → ℂ → ℂ)
    {x₀ x₁ y₀ y₁ : ℝ}
    (hg : ∀ i ∈ S, SidesIntegrable (g i) x₀ x₁ y₀ y₁) :
    (RectilinearRectangle.ofBounds x₀ x₁ y₀ y₁).boundaryIntegral (fun z => ∑ i ∈ S, g i z) =
      ∑ i ∈ S, (RectilinearRectangle.ofBounds x₀ x₁ y₀ y₁).boundaryIntegral (g i) := by
  unfold RectilinearRectangle.boundaryIntegral
  simp only [RectilinearRectangle.ofBounds_first_re, RectilinearRectangle.ofBounds_second_re,
    RectilinearRectangle.ofBounds_first_im, RectilinearRectangle.ofBounds_second_im, smul_eq_mul]
  rw [intervalIntegral.integral_finsetSum (fun i hi => (hg i hi).1),
    intervalIntegral.integral_finsetSum (fun i hi => (hg i hi).2.1),
    intervalIntegral.integral_finsetSum (fun i hi => (hg i hi).2.2.1),
    intervalIntegral.integral_finsetSum (fun i hi => (hg i hi).2.2.2),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]

/-- **Cauchy's integral formula on a rectangle.** If `f` is complex differentiable on an open set
containing the closed rectangle with corners `x₀ + i y₀`, `x₁ + i y₁`, and `x₀ < re p < x₁` and
`y₀ < im p < y₁`, the boundary integral of `f(z) / (z - p)` is `2πi f(p)`. -/
private theorem boundaryIntegral_div_sub_eq {f : ℂ → ℂ} {x₀ x₁ y₀ y₁ : ℝ} {U : Set ℂ}
    (hU : IsOpen U)
    (hsub : (RectilinearRectangle.ofBounds x₀ x₁ y₀ y₁).carrier ⊆ U)
    (hf : DifferentiableOn ℂ f U) {p : ℂ} (hx₀ : x₀ < p.re) (hx₁ : p.re < x₁)
    (hy₀ : y₀ < p.im) (hy₁ : p.im < y₁) :
    (RectilinearRectangle.ofBounds x₀ x₁ y₀ y₁).boundaryIntegral (fun z => f z / (z - p)) =
      2 * Real.pi * I * f p := by
  have hpc : p ∈ (RectilinearRectangle.ofBounds x₀ x₁ y₀ y₁).carrier := by
    simp only [RectilinearRectangle.carrier, Complex.Rectangle, Complex.mem_reProdIm,
      RectilinearRectangle.ofBounds_first_re, RectilinearRectangle.ofBounds_second_re,
      RectilinearRectangle.ofBounds_first_im, RectilinearRectangle.ofBounds_second_im]
    exact ⟨Set.mem_uIcc.mpr (Or.inl ⟨hx₀.le, hx₁.le⟩), Set.mem_uIcc.mpr (Or.inl ⟨hy₀.le, hy₁.le⟩)⟩
  have hdsl : DifferentiableOn ℂ (dslope f p) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds (hsub hpc))).mpr hf
  -- on the sides, `f z / (z - p) = dslope f p z + f p * (z - p)⁻¹`
  have hside : ∀ z : ℂ, z ≠ p → f z / (z - p) = dslope f p z + f p * (z - p)⁻¹ := by
    intro z hz
    have hzp : z - p ≠ 0 := sub_ne_zero.mpr hz
    rw [dslope_of_ne _ hz, slope_def_field]
    field_simp
    ring
  have hne1 : ∀ x : ℝ, ∀ y : ℝ, (y = y₀ ∨ y = y₁) → (x : ℂ) + y * I ≠ p := by
    intro x y hy h
    have := congrArg Complex.im h
    simp at this
    rcases hy with rfl | rfl <;> linarith
  have hne2 : ∀ y : ℝ, ∀ x : ℝ, (x = x₀ ∨ x = x₁) → (x : ℂ) + y * I ≠ p := by
    intro y x hx h
    have := congrArg Complex.re h
    simp at this
    rcases hx with rfl | rfl <;> linarith
  rw [boundaryIntegral_congr_sides (g := fun z => dslope f p z + f p * (z - p)⁻¹)
    (fun x _ => ⟨hside _ (hne1 x y₀ (Or.inl rfl)), hside _ (hne1 x y₁ (Or.inr rfl))⟩)
    (fun y _ => ⟨hside _ (hne2 y x₀ (Or.inl rfl)), hside _ (hne2 y x₁ (Or.inr rfl))⟩)]
  have hint1 : SidesIntegrable (dslope f p) x₀ x₁ y₀ y₁ :=
    sidesIntegrable_of_continuousOn (hdsl.continuousOn.mono hsub)
  have hint2 : SidesIntegrable (fun z => f p * (z - p)⁻¹) x₀ x₁ y₀ y₁ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (Continuous.continuousOn ?_).intervalIntegrable
      exact continuous_const.mul ((by fun_prop : Continuous fun x : ℝ => (x : ℂ) + y₀ * I - p).inv₀
        (fun x => sub_ne_zero.mpr (hne1 x y₀ (Or.inl rfl))))
    · refine (Continuous.continuousOn ?_).intervalIntegrable
      exact continuous_const.mul ((by fun_prop : Continuous fun x : ℝ => (x : ℂ) + y₁ * I - p).inv₀
        (fun x => sub_ne_zero.mpr (hne1 x y₁ (Or.inr rfl))))
    · refine (Continuous.continuousOn ?_).intervalIntegrable
      exact continuous_const.mul ((by fun_prop : Continuous fun y : ℝ => (x₁ : ℂ) + y * I - p).inv₀
        (fun y => sub_ne_zero.mpr (hne2 y x₁ (Or.inr rfl))))
    · refine (Continuous.continuousOn ?_).intervalIntegrable
      exact continuous_const.mul ((by fun_prop : Continuous fun y : ℝ => (x₀ : ℂ) + y * I - p).inv₀
        (fun y => sub_ne_zero.mpr (hne2 y x₀ (Or.inl rfl))))
  rw [boundaryIntegral_add hint1 hint2, boundaryIntegral_const_mul,
    RectilinearRectangle.boundaryIntegral_eq_zero _ (hdsl.mono hsub),
    RectilinearRectangle.boundaryIntegral_ofBounds_inv_sub_eq_two_pi_mul_I hx₀ hx₁ hy₀ hy₁]
  ring

/-- **Zeros split off a logarithmic derivative on a disc.** For an entire `f` that is not
identically zero, a closed disc lies in an open set `U` on which
`f'/f = ∑_{ρ ∈ Z} m_ρ / (s - ρ) + H'/H` off the zeros, with `Z` a finite set of zeros of `f`
containing all zeros in `U`, `m_ρ` the multiplicity, and `H` differentiable and zero-free on
`U`. -/
theorem exists_logDeriv_eq_sum_add {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : ∃ s, f s ≠ 0)
    (a : ℂ) (R : ℝ) :
    ∃ (Z : Finset ℂ) (H : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ Metric.closedBall a R ⊆ U ∧
      DifferentiableOn ℂ H U ∧ (∀ s ∈ U, H s ≠ 0) ∧ (∀ ρ ∈ Z, f ρ = 0) ∧
      (∀ s ∈ U, f s = 0 → s ∈ Z) ∧
      ∀ s ∈ U, f s ≠ 0 → deriv f s / f s =
        ∑ ρ ∈ Z, ((analyticOrderAt f ρ).toNat : ℂ) / (s - ρ) + deriv H s / H s := by
  classical
  obtain ⟨s₁, hs₁⟩ := hf0
  have hfa : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have hord_fin : ∀ ρ, analyticOrderAt f ρ ≠ ⊤ := by
    intro ρ
    have h0 : analyticOrderAt f s₁ ≠ ⊤ := by
      rw [(hfa s₁ (Set.mem_univ _)).analyticOrderAt_eq_zero.mpr hs₁]; exact ENat.zero_ne_top
    exact hfa.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ s₁)
      (Set.mem_univ ρ) h0
  -- the zeros in the closed disc of radius `R + 1` around `a` form a finite set
  set R' : ℝ := 2 * (‖a - s₁‖ + |R| + 1) with hR'
  have hR'0 : 0 < R' := by positivity
  have hfin := zeros_closedBall_finite (f := f) (s₀ := s₁) hR'0 (fun z _ => hf.analyticAt z) hs₁
  have hsubB : Metric.closedBall a (|R| + 1) ⊆ Metric.closedBall s₁ (R' / 2) := by
    intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    calc dist z s₁ ≤ dist z a + dist a s₁ := dist_triangle _ _ _
      _ ≤ (|R| + 1) + ‖a - s₁‖ := by rw [dist_eq_norm a s₁]; linarith
      _ = R' / 2 := by rw [hR']; ring
  have hfin' : {ρ | ρ ∈ Metric.closedBall a (|R| + 1) ∧ f ρ = 0}.Finite :=
    hfin.subset fun ρ hρ => ⟨hsubB hρ.1, hρ.2⟩
  set Z := hfin'.toFinset with hZ
  obtain ⟨H, hHa, hZ0, hfPH⟩ := ShiftedZetaMoments.exists_remove_zeros (Z := Z) hfa
    (fun ρ _ => ⟨Set.mem_univ ρ, hord_fin ρ⟩)
  refine ⟨Z, H, Metric.ball a (|R| + 1), Metric.isOpen_ball, fun z hz => ?_,
    hHa.differentiableOn.mono (Set.subset_univ _), fun z hz => ?_, fun ρ hρ => ?_,
    fun z hz h0 => ?_, fun z hz hfz => ?_⟩
  · rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    linarith [le_abs_self R]
  · by_cases hfz : f z = 0
    · have hzZ : z ∈ Z := by
        rw [hZ, Set.Finite.mem_toFinset]
        exact ⟨Metric.ball_subset_closedBall hz, hfz⟩
      exact hZ0 z hzZ
    · intro hc
      apply hfz
      rw [hfPH z, hc, mul_zero]
  · rw [hZ, Set.Finite.mem_toFinset] at hρ
    exact hρ.2
  · rw [hZ, Set.Finite.mem_toFinset]
    exact ⟨Metric.ball_subset_closedBall hz, h0⟩
  · exact ShiftedZetaMoments.logDeriv_remove_zeros hfPH
      (hHa z (Set.mem_univ z)).differentiableAt hfz

/-- **Residues of `-f'/f · K` on a rectangle.** Suppose the decomposition of
`exists_logDeriv_eq_sum_add` holds off the zeros of `f` on an open set containing the closed
rectangle with corners `x₀ + i y₀` and `x₁ + i y₁`, with `H` differentiable and zero-free there
and `Z` a finite set containing all zeros there. If every `ρ ∈ Z` is either outside the closed
rectangle or satisfies `x₀ < re ρ < x₁` and `y₀ < im ρ < y₁`, and `K` is entire, the boundary
integral of `-f'/f · K` is `-2πi ∑ m_ρ K(ρ)` over the points of `Z` satisfying these strict
inequalities, with `m_ρ = (analyticOrderAt f ρ).toNat`. -/
theorem boundaryIntegral_neg_logDeriv_mul {f K H : ℂ → ℂ}
    (hK : Differentiable ℂ K) {x₀ x₁ y₀ y₁ : ℝ} {Z : Finset ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hsub : (RectilinearRectangle.ofBounds x₀ x₁ y₀ y₁).carrier ⊆ U)
    (hH : DifferentiableOn ℂ H U) (hH0 : ∀ s ∈ U, H s ≠ 0)
    (hZU : ∀ s ∈ U, f s = 0 → s ∈ Z)
    (hZ : ∀ ρ ∈ Z, ρ ∉ (RectilinearRectangle.ofBounds x₀ x₁ y₀ y₁).carrier ∨
      (x₀ < ρ.re ∧ ρ.re < x₁ ∧ y₀ < ρ.im ∧ ρ.im < y₁))
    (hdec : ∀ s ∈ U, f s ≠ 0 → deriv f s / f s =
        ∑ ρ ∈ Z, ((analyticOrderAt f ρ).toNat : ℂ) / (s - ρ) + deriv H s / H s) :
    (RectilinearRectangle.ofBounds x₀ x₁ y₀ y₁).boundaryIntegral
        (fun s => -deriv f s / f s * K s) =
      -(2 * Real.pi * I) * ∑ ρ ∈ Z.filter (fun ρ => x₀ < ρ.re ∧ ρ.re < x₁ ∧ y₀ < ρ.im ∧
        ρ.im < y₁), ((analyticOrderAt f ρ).toNat : ℂ) * K ρ := by
  set r := RectilinearRectangle.ofBounds x₀ x₁ y₀ y₁ with hr
  set m : ℂ → ℂ := fun ρ => ((analyticOrderAt f ρ).toNat : ℂ) with hm
  -- boundary points are neither zeros of `f` nor points of `Z`
  have hbd : ∀ z ∈ r.carrier, (z.re = x₀ ∨ z.re = x₁ ∨ z.im = y₀ ∨ z.im = y₁) →
      z ∉ Z ∧ f z ≠ 0 := by
    intro z hz hside
    have hnZ : z ∉ Z := by
      intro hzZ
      rcases hZ z hzZ with h | h
      · exact h hz
      · rcases hside with h' | h' | h' | h' <;> linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]
    exact ⟨hnZ, fun h0 => hnZ (hZU z (hsub hz) h0)⟩
  have hpt : ∀ x y : ℝ, x ∈ Set.uIcc x₀ x₁ → y ∈ Set.uIcc y₀ y₁ →
      ((x : ℂ) + y * I) ∈ r.carrier := by
    intro x y hx hy
    simp [hr, RectilinearRectangle.carrier, Complex.Rectangle, Complex.mem_reProdIm, hx, hy]
  set G : ℂ → ℂ := fun z => -(∑ ρ ∈ Z, m ρ * (K z / (z - ρ))) + -(deriv H z / H z * K z) with hG
  have hside : ∀ z ∈ r.carrier, (z.re = x₀ ∨ z.re = x₁ ∨ z.im = y₀ ∨ z.im = y₁) →
      -deriv f z / f z * K z = G z := by
    intro z hz hs
    obtain ⟨-, hfz⟩ := hbd z hz hs
    rw [hG]
    change -deriv f z / f z * K z = -(∑ ρ ∈ Z, m ρ * (K z / (z - ρ))) + -(deriv H z / H z * K z)
    rw [neg_div, hdec z (hsub hz) hfz, neg_mul, add_mul, Finset.sum_mul, neg_add]
    congr 2
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [hm]
    ring
  rw [boundaryIntegral_congr_sides (g := G)
    (fun x hx => ⟨hside _ (hpt x y₀ hx Set.left_mem_uIcc) (by simp),
      hside _ (hpt x y₁ hx Set.right_mem_uIcc) (by simp)⟩)
    (fun y hy => ⟨hside _ (hpt x₀ y Set.left_mem_uIcc hy) (by simp),
      hside _ (hpt x₁ y Set.right_mem_uIcc hy) (by simp)⟩)]
  -- continuity on the boundary
  have hdH : DifferentiableOn ℂ (deriv H) U := hH.deriv hU
  have hcK : ∀ ρ ∈ Z, ∀ z ∈ r.carrier, (z.re = x₀ ∨ z.re = x₁ ∨ z.im = y₀ ∨ z.im = y₁) →
      ContinuousAt (fun z => K z / (z - ρ)) z := by
    intro ρ hρ z hz hs
    have hzρ : z - ρ ≠ 0 := sub_ne_zero.mpr (fun h => (hbd z hz hs).1 (h ▸ hρ))
    exact (hK z).continuousAt.div (continuousAt_id.sub continuousAt_const) hzρ
  have hcH : ∀ z ∈ r.carrier, ContinuousAt (fun z => deriv H z / H z * K z) z := by
    intro z hz
    have hzU := hsub hz
    exact (((hdH z hzU).differentiableAt (hU.mem_nhds hzU)).continuousAt.div
      ((hH z hzU).differentiableAt (hU.mem_nhds hzU)).continuousAt (hH0 z hzU)).mul
      (hK z).continuousAt
  have hI1 : SidesIntegrable (fun z => -(∑ ρ ∈ Z, m ρ * (K z / (z - ρ)))) x₀ x₁ y₀ y₁ :=
    sidesIntegrable_of_continuousAt fun z hz hs => by
      refine ContinuousAt.neg ?_
      exact tendsto_finsetSum Z fun ρ hρ => continuousAt_const.mul (hcK ρ hρ z hz hs)
  have hI2 : SidesIntegrable (fun z => -(deriv H z / H z * K z)) x₀ x₁ y₀ y₁ :=
    sidesIntegrable_of_continuousAt fun z hz _ => (hcH z hz).neg
  rw [boundaryIntegral_add hI1 hI2]
  -- the zero-free part integrates to zero
  have hzero : r.boundaryIntegral (fun z => -(deriv H z / H z * K z)) = 0 := by
    apply RectilinearRectangle.boundaryIntegral_eq_zero
    intro z hz
    have hzU := hsub hz
    exact (((hdH z hzU).differentiableAt (hU.mem_nhds hzU)).div
      ((hH z hzU).differentiableAt (hU.mem_nhds hzU)) (hH0 z hzU)).mul
      (hK z) |>.neg |>.differentiableWithinAt
  rw [hzero, add_zero]
  -- the poles
  have hneg : ∀ g : ℂ → ℂ, r.boundaryIntegral (fun z => -g z) = -r.boundaryIntegral g := by
    intro g
    have := boundaryIntegral_const_mul (-1) g x₀ x₁ y₀ y₁
    simp only [neg_one_mul] at this
    exact this
  rw [hneg (fun z => ∑ ρ ∈ Z, m ρ * (K z / (z - ρ))),
    boundaryIntegral_finset_sum Z (fun ρ z => m ρ * (K z / (z - ρ)))
      (fun ρ hρ => sidesIntegrable_of_continuousAt fun z hz hs =>
        continuousAt_const.mul (hcK ρ hρ z hz hs))]
  have hterm : ∀ ρ ∈ Z, r.boundaryIntegral (fun z => m ρ * (K z / (z - ρ))) =
      if x₀ < ρ.re ∧ ρ.re < x₁ ∧ y₀ < ρ.im ∧ ρ.im < y₁ then 2 * Real.pi * I * (m ρ * K ρ)
        else 0 := by
    intro ρ hρ
    rw [boundaryIntegral_const_mul]
    split_ifs with hin
    · rw [boundaryIntegral_div_sub_eq isOpen_univ (Set.subset_univ _) hK.differentiableOn
        hin.1 hin.2.1 hin.2.2.1 hin.2.2.2]
      ring
    · rcases hZ ρ hρ with hout | hin'
      · rw [RectilinearRectangle.boundaryIntegral_eq_zero, mul_zero]
        intro z hz
        have hzρ : z - ρ ≠ 0 := sub_ne_zero.mpr (fun h => hout (h ▸ hz))
        exact ((hK z).div (differentiableAt_id.sub (differentiableAt_const _))
          hzρ).differentiableWithinAt
      · exact absurd hin' hin
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp only [hm]
  ring

end MathlibExt.NumberTheory.TotientEqSigmaInfinite
