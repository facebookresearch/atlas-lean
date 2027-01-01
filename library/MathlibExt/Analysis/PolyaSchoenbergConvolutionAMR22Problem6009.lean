/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import MathlibExt.Analysis.TaylorCoeffAtZero
public import MathlibExt.Analysis.UnivalentClassSSharedDefs
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import MathlibExt.Analysis.Complex.InjectiveHolomorphic

/-!
# The Pólya–Schoenberg conjecture

A convex function in the class `S` is a normalized univalent function on the open unit disc whose
image is convex. This file proves the Pólya–Schoenberg conjecture (Hayman–Lingham Problem 6.9): the
Hadamard product of two convex functions in `S` is again a convex function in `S`.

## Main definitions

* `IsConvexUnivalent`: the convex functions in `S`. The class `S` is `IsNormalizedUnivalent`
  (`MathlibExt.Analysis.UnivalentClassSSharedDefs`).
* `hadamardProduct`: the Hadamard product `f ∗ g = ∑ aₙ bₙ zⁿ`, where `aₙ` and `bₙ` are the Taylor
  coefficients of `f` and `g` at `0` (`taylorCoeff`).
* `hadamardProductOfConvexIsConvex`: the statement of the conjecture.

## Main results

* `hadamardProductOfConvexIsConvex_holds`: the conjecture holds.

## Attribution

Source: W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200, Problem 6.9 (Schoenberg's conjecture). UnsolvedMath record
UM-02306009 (`AMR-022-6009`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Analysis.PolyaSchoenbergConvolutionAMR22Problem6009Wanted

open MathlibExt.Analysis.UnivalentClassSShared

/-- A convex function in `S`: `f ∈ S` maps the unit disc onto a convex domain. -/
def IsConvexUnivalent (f : ℂ → ℂ) : Prop :=
  IsNormalizedUnivalent f ∧ Convex ℝ (f '' Metric.ball 0 1)

/-- The Hadamard product `f ∗ g = ∑ aₙ bₙ zⁿ` of the Taylor series of `f` and `g` at `0`. -/
noncomputable def hadamardProduct (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, taylorCoeff f n * taylorCoeff g n * z ^ n

/-- Schoenberg's conjecture (Hayman–Lingham Problem 6.9, the Pólya–Schoenberg conjecture): the
Hadamard product of two convex functions in `S` is a convex function in `S`. -/
def hadamardProductOfConvexIsConvex : Prop :=
  ∀ f g : ℂ → ℂ, IsConvexUnivalent f → IsConvexUnivalent g → IsConvexUnivalent (hadamardProduct f g)

open Complex Filter Function MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate Nat

/-! ### Support lines -/

/-- At each point `ζ` of `S`, the line through `f ζ` with normal vector `ζ * f' ζ` strictly
separates `f ζ` from the values of `f` at the other points of the closed disc of radius `‖ζ‖`. -/
private def HasSupportLines (f : ℂ → ℂ) (S : Set ℂ) : Prop :=
  ∀ ζ ∈ S, ∀ z, ‖z‖ ≤ ‖ζ‖ → z ≠ ζ → 0 < ((f ζ - f z) * conj (ζ * deriv f ζ)).re

/-- A function with strict support lines at the points of `S` is injective on `S`. -/
private lemma HasSupportLines.injOn {f : ℂ → ℂ} {S : Set ℂ} (hs : HasSupportLines f S) :
    InjOn f S := by
  intro z hz w hw h
  by_contra hne
  rcases le_total ‖z‖ ‖w‖ with hle | hle
  · simpa [h] using hs w hw z hle hne
  · simpa [h] using hs z hz w hle (Ne.symm hne)

/-- A holomorphic function on the unit disc with strict support lines has a convex image. -/
private lemma HasSupportLines.convex_image {f : ℂ → ℂ} (hs : HasSupportLines f (ball 0 1))
    (hf : DifferentiableOn ℂ f (ball 0 1)) : Convex ℝ (f '' ball 0 1) := by
  rw [convex_iff_segment_subset]
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ m hm
  by_contra hmem
  -- both points lie in the image of a smaller closed disc
  set r := max ‖p‖ ‖q‖
  have hr1 : r < 1 := max_lt (mem_ball_zero_iff.1 hp) (mem_ball_zero_iff.1 hq)
  have hr0 : 0 ≤ r := (norm_nonneg p).trans (le_max_left _ _)
  have hKb : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hEc : IsCompact (f '' closedBall 0 r) :=
    (isCompact_closedBall 0 r).image_of_continuousOn (hf.continuousOn.mono hKb)
  have hmE : m ∉ f '' closedBall 0 r := fun h ↦ hmem (image_mono hKb h)
  -- the last point of the segment from `f 0` to `m` that lies in this image
  set γ : ℝ → ℂ := fun t ↦ f 0 + t * (m - f 0) with hγ
  have hγc : Continuous γ := by fun_prop
  have hTc : IsCompact (Icc (0 : ℝ) 1 ∩ γ ⁻¹' (f '' closedBall 0 r)) :=
    isCompact_Icc.inter_right (hEc.isClosed.preimage hγc)
  obtain ⟨τ, ⟨hτ, ζ, hζ, hζτ⟩, hmax⟩ := hTc.exists_isGreatest
    ⟨0, left_mem_Icc.2 zero_le_one, 0, mem_closedBall_self hr0, by simp [hγ]⟩
  have hτ1 : τ < 1 := by
    refine lt_of_le_of_ne hτ.2 fun h ↦ hmE ⟨ζ, hζ, ?_⟩
    rw [hζτ, h]
    simp [hγ]
  -- it is the image of a boundary point `ζ`, by the open mapping theorem
  have hζr : ‖ζ‖ = r := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hζ) (not_lt.1 fun hlt ↦ ?_)
    have hopen : IsOpen (f '' ball 0 r) :=
      Complex.isOpen_image_of_injOn isOpen_ball (hf.mono (ball_subset_closedBall.trans hKb))
        (hs.injOn.mono (ball_subset_closedBall.trans hKb))
    have h1 : ∀ᶠ t in 𝓝[>] τ, γ t ∈ f '' ball 0 r :=
      mem_nhdsWithin_of_mem_nhds ((hopen.preimage hγc).mem_nhds
        ⟨ζ, mem_ball_zero_iff.2 hlt, hζτ⟩)
    obtain ⟨t, ht, ht'⟩ := (h1.and (Ioo_mem_nhdsGT hτ1)).exists
    exact not_lt.2 (hmax ⟨⟨hτ.1.trans ht'.1.le, ht'.2.le⟩,
      image_mono ball_subset_closedBall ht⟩) ht'.1
  -- the support line at `f ζ` separates `m` from `f p` and `f q`
  set n := conj (ζ * deriv f ζ)
  have hsup : ∀ z, ‖z‖ ≤ r → 0 ≤ ((f ζ - f z) * n).re := by
    intro z hz
    rcases eq_or_ne z ζ with rfl | hne
    · simp
    · exact (hs ζ (hKb hζ) z (hζr ▸ hz) hne).le
  have hζ0 : 0 ≠ ζ := by
    rintro rfl
    have hr' : r = 0 := by simpa using hζr.symm
    have hp0 : p = 0 := norm_le_zero_iff.1 (hr' ▸ le_max_left _ _)
    have hq0 : q = 0 := norm_le_zero_iff.1 (hr' ▸ le_max_right _ _)
    rw [hp0, hq0, segment_same, mem_singleton_iff] at hm
    exact hmem ⟨0, mem_ball_self one_pos, hm.symm⟩
  have h0 : 0 < ((f ζ - f 0) * n).re := hs ζ (hKb hζ) 0 (by simp) hζ0
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hm
  have hm0 : 0 ≤ ((f ζ - (a • f p + b • f q)) * n).re := by
    have h1 : (f ζ - (a • f p + b • f q)) * n =
        (a : ℂ) * ((f ζ - f p) * n) + (b : ℂ) * ((f ζ - f q) * n) := by
      have : (b : ℂ) = 1 - a := by rw [← ofReal_one, ← hab]; push_cast; ring
      simp only [real_smul, this]
      ring
    rw [h1, add_re, re_ofReal_mul, re_ofReal_mul]
    exact add_nonneg (mul_nonneg ha (hsup p (le_max_left _ _)))
      (mul_nonneg hb (hsup q (le_max_right _ _)))
  have h2 : (0 : ℝ) = (1 - τ) * ((f ζ - f 0) * n).re +
      τ * ((f ζ - (a • f p + b • f q)) * n).re := by
    rw [← re_ofReal_mul, ← re_ofReal_mul, ← add_re, ← zero_re, hζτ]
    congr 1
    simp only [hγ]
    push_cast
    ring
  linarith [mul_pos (sub_pos.2 hτ1) h0, mul_nonneg hτ.1 hm0]

/-- The quotient `(f z - f (x * z)) / (z * f' z)`, extended to `z = 0` through `dslope`. -/
private noncomputable def chordQuotient (f : ℂ → ℂ) (x z : ℂ) : ℂ :=
  (dslope f 0 z - x * dslope f 0 (x * z)) / deriv f z

private lemma chordQuotient_mul (f : ℂ → ℂ) (x : ℂ) {z : ℂ} (hz : z ≠ 0) (hd : deriv f z ≠ 0) :
    chordQuotient f x z * (z * deriv f z) = f z - f (x * z) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [chordQuotient, zero_mul, sub_zero, dslope_of_ne f hz, slope_def_field]
    field_simp
  · simp only [chordQuotient, dslope_of_ne f hz, dslope_of_ne f (mul_ne_zero hx hz),
      slope_def_field, sub_zero]
    field_simp
    ring

private lemma re_sub_mul_conj_eq (f : ℂ → ℂ) (x : ℂ) {z : ℂ} (hz : z ≠ 0) (hd : deriv f z ≠ 0) :
    ((f z - f (x * z)) * conj (z * deriv f z)).re =
      (chordQuotient f x z).re * normSq (z * deriv f z) := by
  rw [← chordQuotient_mul f x hz hd, mul_assoc, mul_conj, re_mul_ofReal]

private lemma differentiableOn_chordQuotient {f : ℂ → ℂ} {S : Set ℂ} (hS : S ∈ 𝓝 0)
    (hf : DifferentiableOn ℂ f S) (hf' : DifferentiableOn ℂ (deriv f) S)
    (hd : ∀ z ∈ S, deriv f z ≠ 0) {x : ℂ} (hx : MapsTo (fun z ↦ x * z) S S) :
    DifferentiableOn ℂ (chordQuotient f x) S := by
  have h := (Complex.differentiableOn_dslope hS).2 hf
  exact (h.sub ((h.comp (by fun_prop) hx).const_mul x)).div hf' hd

private lemma norm_mul_le_of_norm_le_one {x z : ℂ} (hx : ‖x‖ ≤ 1) : ‖x * z‖ ≤ ‖z‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg z) hx

private lemma mul_mem_ball {x z : ℂ} (hx : ‖x‖ ≤ 1) (hz : z ∈ ball (0 : ℂ) 1) :
    x * z ∈ ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.2 ((norm_mul_le_of_norm_le_one hx).trans_lt (mem_ball_zero_iff.1 hz))

/-- A univalent function on the unit disc with convex image satisfies the inequality of
`HasSupportLines`, with `≤` in place of `<`. -/
private lemma re_sub_mul_conj_nonneg_of_convex {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) (hconv : Convex ℝ (f '' ball 0 1))
    {w x : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hx : ‖x‖ ≤ 1) :
    0 ≤ ((f w - f (x * w)) * conj (w * deriv f w)).re := by
  set F := invFunOn f (ball 0 1)
  have hleft : LeftInvOn F f (ball 0 1) := hinj.leftInvOn_invFunOn
  have hd : deriv f w ≠ 0 := Complex.deriv_ne_zero_of_injOn isOpen_ball hf hinj hw
  set Δ := f (x * w) - f w with hΔ
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖F (f w + t * Δ)‖ ≤ ‖w‖ := by
    intro t ht
    have hmem : ∀ z ∈ ball (0 : ℂ) 1, f z + t * (f (x * z) - f z) ∈ f '' ball 0 1 := by
      intro z hz
      have := hconv (mem_image_of_mem f hz) (mem_image_of_mem f (mul_mem_ball hx hz))
        (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
      convert this using 1
      simp only [real_smul, ofReal_sub, ofReal_one]
      ring
    have hdiff : DifferentiableOn ℂ (fun z ↦ F (f z + t * (f (x * z) - f z))) (ball 0 1) := by
      intro z hz
      obtain ⟨p, hp, hpz⟩ := hmem z hz
      have hF : DifferentiableAt ℂ F (f z + t * (f (x * z) - f z)) := by
        rw [← hpz]
        exact (Complex.hasDerivAt_invFunOn isOpen_ball hf hinj hp).differentiableAt
      have hfz : DifferentiableAt ℂ f z := hf.differentiableAt (isOpen_ball.mem_nhds hz)
      have hfx : DifferentiableAt ℂ (fun z ↦ f (x * z)) z := DifferentiableAt.comp z
        (hf.differentiableAt (isOpen_ball.mem_nhds (mul_mem_ball hx hz))) (by fun_prop)
      exact (DifferentiableAt.comp z (f := fun z ↦ f z + t * (f (x * z) - f z)) hF
        (hfz.add ((hfx.sub hfz).const_mul _))).differentiableWithinAt
    refine Complex.norm_le_norm_of_mapsTo_ball hdiff
      (fun z hz ↦ ball_subset_closedBall (invFunOn_mem (hmem z hz))) ?_ (mem_ball_zero_iff.1 hw)
    simpa using hleft (mem_ball_self one_pos : (0 : ℂ) ∈ ball (0 : ℂ) 1)
  have hF0 : F (f w + ((0 : ℝ) : ℂ) * Δ) = w := by simpa using hleft hw
  have hderiv : HasDerivAt (fun t : ℝ ↦ F (f w + t * Δ)) ((deriv f w)⁻¹ * Δ) 0 := by
    have h1 : HasDerivAt F (deriv f w)⁻¹ (f w + ((0 : ℝ) : ℂ) * Δ) := by
      simpa using Complex.hasDerivAt_invFunOn isOpen_ball hf hinj hw
    have h2 : HasDerivAt (fun t : ℂ ↦ f w + t * Δ) Δ ((0 : ℝ) : ℂ) := by
      simpa using ((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const Δ).const_add (f w)
    exact (HasDerivAt.comp ((0 : ℝ) : ℂ) (h := fun t : ℂ ↦ f w + t * Δ) h1 h2).comp_ofReal
  have hsq := hderiv.norm_sq
  rw [hF0, Complex.inner, mul_comm ((deriv f w)⁻¹ * Δ)] at hsq
  have hle : 2 * (conj w * ((deriv f w)⁻¹ * Δ)).re ≤ 0 := by
    refine le_of_tendsto hsq.tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    rw [zero_add, hF0, smul_eq_mul]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht.1.le) (sub_nonpos.2 ?_)
    gcongr
    exact hbound t ⟨ht.1.le, ht.2.le⟩
  have hkey : (f w - f (x * w)) * conj (w * deriv f w) =
      ((-(normSq (deriv f w)) : ℝ) : ℂ) * (conj w * ((deriv f w)⁻¹ * Δ)) := by
    rw [map_mul, hΔ, ofReal_neg, normSq_eq_conj_mul_self]
    field_simp
    ring
  rw [hkey, re_ofReal_mul]
  nlinarith [normSq_nonneg (deriv f w)]

/-- A univalent function on the unit disc with convex image has strict support lines. -/
private lemma hasSupportLines_of_convex {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) (hconv : Convex ℝ (f '' ball 0 1)) :
    HasSupportLines f (ball 0 1) := by
  intro ζ hζ z hz hne
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    exact hne (by simpa using hz)
  have hd : ∀ w ∈ ball (0 : ℂ) 1, deriv f w ≠ 0 := fun w hw ↦
    Complex.deriv_ne_zero_of_injOn isOpen_ball hf hinj hw
  obtain ⟨x, rfl⟩ : ∃ x, z = x * ζ := ⟨z / ζ, (div_mul_cancel₀ z hζ0).symm⟩
  have hx : ‖x‖ ≤ 1 := by
    rw [norm_mul] at hz
    exact le_of_mul_le_mul_right (by simpa using hz) (norm_pos_iff.2 hζ0)
  have hxre : 0 < (1 - x).re := by
    rw [sub_re, one_re, sub_pos]
    refine ((re_le_norm x).trans hx).lt_of_ne fun h ↦ hne ?_
    have h1 : x.re = ‖x‖ := le_antisymm (re_le_norm x) (h ▸ hx)
    rw [eq_coe_norm_of_nonneg (re_eq_norm.1 h1), ← h1, h, ofReal_one, one_mul]
  have hP0 : chordQuotient f x 0 = 1 - x := by
    have := hd 0 (mem_ball_self one_pos)
    simp only [chordQuotient, mul_zero, dslope_same]
    field_simp
  have hP : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (chordQuotient f x w).re := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [hP0]
      exact hxre.le
    have h1 := re_sub_mul_conj_nonneg_of_convex hf hinj hconv hw hx
    rw [re_sub_mul_conj_eq f x hw0 (hd w hw)] at h1
    exact nonneg_of_mul_nonneg_left h1 (normSq_pos.2 (mul_ne_zero hw0 (hd w hw)))
  -- the quotient is constant or open, so its real part is positive
  have hPpos : 0 < (chordQuotient f x ζ).re := by
    have hPd := differentiableOn_chordQuotient (ball_mem_nhds _ one_pos) hf (hf.deriv isOpen_ball)
      hd fun w hw ↦ mul_mem_ball hx hw
    rcases (hPd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball (0 : ℂ) 1).isPreconnected with ⟨c, hc⟩ | hopen
    · rw [hc ζ hζ, ← hc 0 (mem_ball_self one_pos), hP0]
      exact hxre
    · have h1 : chordQuotient f x '' ball 0 1 ⊆ interior {w : ℂ | 0 ≤ w.re} :=
        interior_maximal (by rintro _ ⟨w, hw, rfl⟩; exact hP w hw)
          (hopen _ subset_rfl isOpen_ball)
      rw [Complex.interior_setOfPred_le_re] at h1
      exact h1 (mem_image_of_mem _ hζ)
  rw [re_sub_mul_conj_eq f x hζ0 (hd ζ hζ)]
  exact mul_pos hPpos (normSq_pos.2 (mul_ne_zero hζ0 (hd ζ hζ)))

/-! ### Averages over circles -/

private lemma circleAverage_const_mul (c : ℂ) (f : ℂ → ℂ) (R : ℝ) :
    circleAverage (fun z ↦ c * f z) 0 R = c * circleAverage f 0 R := by
  simpa only [smul_eq_mul] using circleAverage_fun_smul (a := c) (f := f) (c := 0) (R := R)

private lemma circleAverage_congr {F G : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ ζ ∈ sphere (0 : ℂ) ρ, F ζ = G ζ) : circleAverage F 0 ρ = circleAverage G 0 ρ :=
  circleAverage_congr_sphere fun ζ hζ ↦ h ζ (by rwa [abs_of_nonneg hρ] at hζ)

private lemma circleAverage_eq_add {F G H : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (a b : ℂ)
    (hG : ContinuousOn G (sphere 0 ρ)) (hH : ContinuousOn H (sphere 0 ρ))
    (h : ∀ ζ ∈ sphere (0 : ℂ) ρ, F ζ = a * G ζ + b * H ζ) :
    circleAverage F 0 ρ = a * circleAverage G 0 ρ + b * circleAverage H 0 ρ := by
  have h1 : ContinuousOn (fun ζ ↦ a * G ζ) (sphere 0 ρ) := by fun_prop
  have h2 : ContinuousOn (fun ζ ↦ b * H ζ) (sphere 0 ρ) := by fun_prop
  rw [circleAverage_congr hρ h, circleAverage_fun_add (h1.circleIntegrable hρ)
    (h2.circleIntegrable hρ), circleAverage_const_mul, circleAverage_const_mul]

/-- The averages over two circles centred at `0` commute. -/
private lemma circleAverage_circleAverage_comm {F : ℂ → ℂ → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : ContinuousOn (uncurry F) (sphere 0 a ×ˢ sphere 0 b)) :
    circleAverage (fun s ↦ circleAverage (F s) 0 b) 0 a =
      circleAverage (fun ζ ↦ circleAverage (fun s ↦ F s ζ) 0 a) 0 b := by
  have hc : Continuous (uncurry fun x y : ℝ ↦ F (circleMap 0 a x) (circleMap 0 b y)) :=
    hF.comp_continuous (f := fun p : ℝ × ℝ ↦ (circleMap 0 a p.1, circleMap 0 b p.2))
      (by fun_prop) fun p ↦ ⟨circleMap_mem_sphere 0 ha _, circleMap_mem_sphere 0 hb _⟩
  have hi := (hc.continuousOn (s := uIcc 0 (2 * π) ×ˢ uIcc 0 (2 * π))).integrableOn_compact
    (μ := volume) (isCompact_uIcc.prod isCompact_uIcc)
  have h := intervalIntegral_intervalIntegral_swap
    (hi.mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
  simp only [circleAverage_def, intervalIntegral.integral_smul]
  rw [h]

/-- Cauchy's integral formula as an average over a circle. -/
private lemma circleAverage_mul_div_sub {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (ball 0 R)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
    circleAverage (fun z ↦ f z * (z / (z - w))) 0 R = f w := by
  have := (abs_of_pos hR).symm ▸ hf
  rw [← this.circleAverage_smul_div ((abs_of_pos hR).symm ▸ hw)]
  simp only [sub_zero, smul_eq_mul, mul_comm]

private lemma sub_ne_zero_of_mem_sphere {ρ : ℝ} (hρ : 1 < ρ) {v : ℂ} (hv : ‖v‖ = 1) :
    ∀ ζ ∈ sphere (0 : ℂ) ρ, ζ - v ≠ 0 := by
  intro ζ hζ h
  rw [mem_sphere_zero_iff_norm, sub_eq_zero.1 h, hv] at hζ
  exact hρ.ne hζ

private lemma continuousOn_sphere_of_diffContOnCl {P : ℂ → ℂ} (hP : DiffContOnCl ℂ P (ball 0 1)) :
    ContinuousOn P (sphere 0 1) := by
  have := hP.continuousOn
  rw [closure_ball _ one_ne_zero] at this
  exact this.mono sphere_subset_closedBall

/-- The Schwarz integral formula: a holomorphic function on the unit disc is given by the boundary
values of its real part, up to an imaginary constant. -/
private lemma circleAverage_re_mul_kernel {P : ℂ → ℂ} (hP : DiffContOnCl ℂ P (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    circleAverage (fun s ↦ ((P s).re : ℂ) * ((s + z) / (s - z))) 0 1 = P z - (P 0).im * I := by
  have hPc := continuousOn_sphere_of_diffContOnCl hP
  have hre : CircleIntegrable (fun s ↦ (P s).re) 0 1 :=
    (continuous_re.comp_continuousOn hPc).circleIntegrable zero_le_one
  have hre' : CircleIntegrable (fun s ↦ ((P s).re : ℂ)) 0 1 :=
    (continuous_ofReal.comp_continuousOn
      (continuous_re.comp_continuousOn hPc)).circleIntegrable zero_le_one
  have hns : ∀ w ∈ ball (0 : ℂ) 1, w ∉ sphere (0 : ℂ) |1| := by
    intro w hw h
    rw [abs_one] at h
    exact (mem_ball.1 hw).ne (mem_sphere.1 h)
  set G : ℂ → ℂ := fun w ↦ circleAverage
    (fun s ↦ herglotzRieszKernel 0 w s • ((P s).re : ℂ)) 0 1 with hG
  have hGa : AnalyticOnNhd ℂ G (ball 0 1) :=
    (analyticOnNhd_circleAverage_herglotzRieszKernel_smul hre').mono hns
  -- `P` and the average have the same real part, so they differ by an imaginary constant
  have hGre : ∀ w ∈ ball (0 : ℂ) 1, ((P - G) w).re = 0 := by
    intro w hw
    have h1 : CircleIntegrable ((re ∘ herglotzRieszKernel 0 w) • P) 0 1 := by
      have h2 := continuousOn_herglotzRieszKernel_sphere (hns w hw)
      rw [abs_one] at h2
      exact ((continuous_re.comp_continuousOn h2).smul hPc).circleIntegrable zero_le_one
    have h3 := reCLM.circleAverage_comp_comm h1
    rw [hP.circleAverage_re_herglotzRieszKernel_smul hw] at h3
    rw [Pi.sub_apply, sub_re, re_circleAverage_herglotzRieszKernel_smul hre (hns w hw), sub_eq_zero]
    rw [← reCLM_apply, ← h3]
    congr 1
    ext s
    simp
  obtain ⟨c, hc⟩ := AnalyticOnNhd.eq_const_of_re_eq_const
    ((hP.differentiableOn.analyticOnNhd isOpen_ball).sub hGa) hGre isOpen_ball
    ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hc0 : c = (P 0).im * I := by
    have hP' : DiffContOnCl ℂ P (ball 0 |1|) := by rwa [abs_one]
    have h1 : G 0 = (P 0).re := by
      rw [← hP'.circleAverage, ← reCLM_apply, ← reCLM.circleAverage_comp_comm
        (hPc.circleIntegrable zero_le_one), ← ofRealCLM_apply,
        ← ofRealCLM.circleAverage_comp_comm (f := reCLM ∘ P) hre]
      refine circleAverage_congr zero_le_one fun s hs ↦ ?_
      have hs0 : s ≠ 0 := by
        rintro rfl
        simp at hs
      simp [herglotzRieszKernel_def, hs0]
    rw [← hc 0 h0, Pi.sub_apply, h1]
    linear_combination -(re_add_im (P 0))
  have h2 := hc z hz
  rw [Pi.sub_apply, hc0] at h2
  rw [← h2, sub_sub_cancel]
  simp only [hG, herglotzRieszKernel_def, sub_zero, smul_eq_mul, mul_comm]

private lemma mul_conj_of_norm_eq_one {s : ℂ} (hs : ‖s‖ = 1) : s * conj s = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, hs]
  simp

private lemma inv_mem_ball {ρ : ℝ} (hρ : 1 < ρ) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) ρ) :
    ζ⁻¹ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_inv, mem_sphere_zero_iff_norm.1 hζ]
  exact inv_lt_one_of_one_lt₀ hρ

private lemma ne_zero_of_mem_sphere {ρ : ℝ} (hρ : 0 < ρ) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) ρ) :
    ζ ≠ 0 := by
  rw [← norm_ne_zero_iff, mem_sphere_zero_iff_norm.1 hζ]
  exact hρ.ne'

/-- The Schwarz integral formula, averaged against a function `Φ` on a circle of radius `ρ > 1`. -/
private lemma circleAverage_mul_comp_inv {ρ : ℝ} (hρ : 1 < ρ) {Φ : ℂ → ℂ}
    (hΦ : ContinuousOn Φ (sphere 0 ρ)) {P : ℂ → ℂ} (hP : DiffContOnCl ℂ P (ball 0 1)) :
    circleAverage (fun ζ ↦ Φ ζ * P ζ⁻¹) 0 ρ =
      circleAverage (fun s ↦ ((P s).re : ℂ) *
        circleAverage (fun ζ ↦ Φ ζ * ((ζ + conj s) / (ζ - conj s))) 0 ρ) 0 1 +
      (P 0).im * I * circleAverage Φ 0 ρ := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hPc := continuousOn_sphere_of_diffContOnCl hP
  have hne : ∀ p ∈ sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) ρ, p.2 - conj p.1 ≠ 0 := fun p hp ↦
    sub_ne_zero_of_mem_sphere hρ (by rw [norm_conj]; exact mem_sphere_zero_iff_norm.1 hp.1) _ hp.2
  have hF : ContinuousOn (uncurry fun s ζ : ℂ ↦
      Φ ζ * (((P s).re : ℂ) * ((ζ + conj s) / (ζ - conj s)))) (sphere 0 1 ×ˢ sphere 0 ρ) := by
    have h1 : ContinuousOn (fun p : ℂ × ℂ ↦ Φ p.2) (sphere 0 1 ×ˢ sphere 0 ρ) :=
      hΦ.comp (by fun_prop) fun p hp ↦ hp.2
    have h2 : ContinuousOn (fun p : ℂ × ℂ ↦ P p.1) (sphere 0 1 ×ˢ sphere 0 ρ) :=
      hPc.comp (by fun_prop) fun p hp ↦ hp.1
    have h3 : ContinuousOn (fun p : ℂ × ℂ ↦ (p.2 + conj p.1) / (p.2 - conj p.1))
        (sphere 0 1 ×ˢ sphere 0 ρ) := by fun_prop (disch := assumption)
    exact h1.mul ((continuous_ofReal.comp_continuousOn
      (continuous_re.comp_continuousOn h2)).mul h3)
  have e : ∀ ζ ∈ sphere (0 : ℂ) ρ, Φ ζ * P ζ⁻¹ =
      1 * circleAverage (fun s ↦ Φ ζ * (((P s).re : ℂ) * ((ζ + conj s) / (ζ - conj s)))) 0 1 +
        (P 0).im * I * Φ ζ := by
    intro ζ hζ
    have h1 := circleAverage_re_mul_kernel hP (inv_mem_ball hρ hζ)
    have h2 : ∀ s ∈ sphere (0 : ℂ) 1, ((P s).re : ℂ) * ((s + ζ⁻¹) / (s - ζ⁻¹)) =
        ((P s).re : ℂ) * ((ζ + conj s) / (ζ - conj s)) := by
      intro s hs
      have h3 := ne_zero_of_mem_sphere hρ0 hζ
      have h4 := mul_conj_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hs)
      have h5 : ζ - conj s ≠ 0 := hne (s, ζ) ⟨hs, hζ⟩
      have h6 : s - ζ⁻¹ ≠ 0 := by
        intro h
        refine h5 ?_
        have h7 : ζ * (s * conj s) - conj s = 0 := by
          rw [sub_eq_zero.1 h]
          field_simp
          ring
        simpa [h4] using h7
      congr 1
      rw [div_eq_div_iff h6 h5]
      field_simp
      linear_combination (-2 * ζ) * h4
    rw [circleAverage_congr zero_le_one h2] at h1
    simp only [circleAverage_const_mul, h1]
    ring
  have hc : ContinuousOn (fun ζ ↦ circleAverage (fun s ↦
      Φ ζ * (((P s).re : ℂ) * ((ζ + conj s) / (ζ - conj s)))) 0 1) (sphere 0 ρ) := by
    have h1 : ContinuousOn (fun ζ ↦ P ζ⁻¹) (sphere 0 ρ) :=
      hP.differentiableOn.continuousOn.comp (continuousOn_inv₀.mono fun ζ hζ ↦
        ne_zero_of_mem_sphere hρ0 hζ) fun ζ hζ ↦ inv_mem_ball hρ hζ
    refine ((hΦ.mul h1).sub (g := fun ζ ↦ (P 0).im * I * Φ ζ) (by fun_prop)).congr fun ζ hζ ↦ ?_
    simp only [Pi.sub_apply, Pi.mul_apply]
    linear_combination -e ζ hζ
  rw [circleAverage_eq_add hρ0.le _ _ hc hΦ e, one_mul,
    ← circleAverage_circleAverage_comm zero_le_one hρ0.le hF]
  simp only [← circleAverage_const_mul]
  congr 2
  refine funext fun s ↦ congrArg (circleAverage · 0 ρ) (funext fun ζ ↦ ?_)
  ring

/-- Let the averages of `Φ ζ * ((ζ - u) / (ζ - v))` over the circle of radius `ρ > 1` be nonzero
for all `u` and `v ≠ y` on the unit circle. Then the average of `Φ ζ * P ζ⁻¹` divided by that of
`Φ` has positive real part whenever `P` is holomorphic on the unit disc with nonnegative real part
on the unit circle, positive at some point other than `y⁻¹`. -/
private lemma re_circleAverage_mul_comp_inv_div_pos {ρ : ℝ} (hρ : 1 < ρ) {Φ : ℂ → ℂ}
    (hΦ : ContinuousOn Φ (sphere 0 ρ)) {y : ℂ} (hy : ‖y‖ = 1)
    (hne : ∀ u v : ℂ, ‖u‖ = 1 → ‖v‖ = 1 → v ≠ y →
      circleAverage (fun ζ ↦ Φ ζ * ((ζ - u) / (ζ - v))) 0 ρ ≠ 0)
    {P : ℂ → ℂ} (hP : DiffContOnCl ℂ P (ball 0 1)) (hP0 : ∀ s, ‖s‖ = 1 → 0 ≤ (P s).re)
    (hP1 : ∃ s, ‖s‖ = 1 ∧ y * s ≠ 1 ∧ 0 < (P s).re) :
    0 < (circleAverage (fun ζ ↦ Φ ζ * P ζ⁻¹) 0 ρ / circleAverage Φ 0 ρ).re := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  set A := circleAverage Φ 0 ρ with hA
  set N : ℂ → ℂ := fun v ↦ circleAverage (fun ζ ↦ Φ ζ * ((ζ + v) / (ζ - v))) 0 ρ with hN
  -- the kernel `(ζ - u) / (ζ - v)` is a combination of `1` and `(ζ + v) / (ζ - v)`
  have hcomb : ∀ u v c₁ c₂ : ℂ, ‖v‖ = 1 → c₁ + c₂ = 1 → (c₂ - c₁) * v = u →
      circleAverage (fun ζ ↦ Φ ζ * ((ζ - u) / (ζ - v))) 0 ρ = c₁ * N v + c₂ * A := by
    intro u v c₁ c₂ hv h1 h2
    have hv' := sub_ne_zero_of_mem_sphere hρ hv
    refine circleAverage_eq_add hρ0.le _ _ (by fun_prop (disch := assumption)) hΦ fun ζ hζ ↦ ?_
    have := hv' ζ hζ
    field_simp
    rw [← h2]
    linear_combination (-Φ ζ * ζ) * h1
  have hA0 : A ≠ 0 := by
    have h1 : -y ≠ y := by
      intro h
      have h2 : y = 0 := by linear_combination (-1 / 2 : ℂ) * h
      simp [h2] at hy
    have h2 := hne (-y) (-y) (by rwa [norm_neg]) (by rwa [norm_neg]) h1
    rwa [hcomb (-y) (-y) 0 1 (by rwa [norm_neg]) (by ring) (by ring), zero_mul, zero_add,
      one_mul] at h2
  -- hence `N v / A` is never purely imaginary
  have hNre : ∀ v, ‖v‖ = 1 → v ≠ y → (N v / A).re ≠ 0 := by
    intro v hv hvy h
    set τ := (N v / A).im with hτ
    have h1 : N v = τ * I * A := by
      rw [← div_eq_iff hA0]
      exact Complex.ext (by simp [h]) (by simp [hτ])
    have h2 : (1 : ℂ) - τ * I ≠ 0 := fun h3 ↦ by simpa using congrArg Complex.re h3
    have h3 : (1 + τ * I) = conj ((1 : ℂ) - τ * I) := by simp
    refine hne (-((1 + τ * I) / (1 - τ * I)) * v) v ?_ hv hvy ?_
    · rw [norm_mul, norm_neg, norm_div, h3, norm_conj, div_self (norm_ne_zero_iff.2 h2), hv,
        one_mul]
    · rw [hcomb _ v (1 / (1 - τ * I)) (-(τ * I) / (1 - τ * I)) hv (by field_simp; ring)
        (by field_simp; ring), h1]
      field_simp
      ring
  -- parametrise the unit circle, starting from the exceptional point `conj y`
  obtain ⟨θ₀, -, hθ₀⟩ : conj y ∈ circleMap 0 1 '' Ioc 0 (2 * π) := by
    rw [image_circleMap_Ioc, abs_one, mem_sphere_zero_iff_norm, norm_conj, hy]
  set c : ℝ → ℂ := fun θ ↦ circleMap 0 1 (θ + θ₀) with hc
  have hcn : ∀ θ, ‖c θ‖ = 1 := fun θ ↦ by simp [hc]
  have hcmul : ∀ θ, c θ = circleMap 0 1 θ * conj y := by
    intro θ
    rw [← hθ₀]
    simp [hc, circleMap, add_mul, Complex.exp_add]
  have hcc : Continuous c := by fun_prop
  have hNc : Continuous fun θ ↦ N (conj (c θ)) := by
    simp only [hN, circleAverage_def]
    refine Continuous.const_smul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun θ t ↦ Φ (circleMap 0 ρ t) *
          ((circleMap 0 ρ t + conj (c θ)) / (circleMap 0 ρ t - conj (c θ)))) ?_ _ _) _
    have h1 : Continuous fun p : ℝ × ℝ ↦ Φ (circleMap 0 ρ p.2) :=
      hΦ.comp_continuous (by fun_prop) fun p ↦ circleMap_mem_sphere 0 hρ0.le _
    have h2 : ∀ p : ℝ × ℝ, circleMap 0 ρ p.2 - conj (c p.1) ≠ 0 := fun p ↦
      sub_ne_zero_of_mem_sphere hρ (by rw [norm_conj, hcn]) _ (circleMap_mem_sphere 0 hρ0.le _)
    have h3 : Continuous fun p : ℝ × ℝ ↦ (circleMap 0 ρ p.2 + conj (c p.1)) /
        (circleMap 0 ρ p.2 - conj (c p.1)) := by fun_prop (disch := assumption)
    exact h1.mul h3
  set m : ℝ → ℝ := fun θ ↦ (N (conj (c θ)) / A).re with hm
  have hmc : Continuous m := continuous_re.comp (hNc.div_const A)
  -- the real part of the quotient is an average of products of real parts
  have key : ∀ Q : ℂ → ℂ, DiffContOnCl ℂ Q (ball 0 1) →
      (circleAverage (fun ζ ↦ Φ ζ * Q ζ⁻¹) 0 ρ / A).re =
        (2 * π)⁻¹ * ∫ θ in 0..2 * π, (Q (c θ)).re * m θ := by
    intro Q hQ
    have hQc : Continuous fun θ ↦ Q (c θ) :=
      (continuousOn_sphere_of_diffContOnCl hQ).comp_continuous hcc fun θ ↦
        mem_sphere_zero_iff_norm.2 (hcn θ)
    have hi : Continuous fun θ ↦ ((Q (c θ)).re : ℂ) * N (conj (c θ)) :=
      (continuous_ofReal.comp (continuous_re.comp hQc)).mul hNc
    have h1 : (∫ θ in 0..2 * π, ((Q (c θ)).re : ℂ) * N (conj (c θ))) / A =
        ∫ θ in 0..2 * π, ((Q (c θ)).re : ℂ) * N (conj (c θ)) / A :=
      (intervalIntegral.integral_div A _).symm
    have h2 : (∫ θ in 0..2 * π, ((Q (c θ)).re : ℂ) * N (conj (c θ)) / A).re =
        ∫ θ in 0..2 * π, (((Q (c θ)).re : ℂ) * N (conj (c θ)) / A).re :=
      (reCLM.intervalIntegral_comp_comm ((hi.div_const A).intervalIntegrable _ _)).symm
    rw [circleAverage_mul_comp_inv hρ hΦ hQ, circleAverage_eq_integral_add θ₀, add_div,
      mul_div_cancel_right₀ _ hA0, add_re, real_smul, mul_div_assoc, re_ofReal_mul, h1, h2]
    simp [hm, mul_div_assoc]
  have hint : ∫ θ in 0..2 * π, m θ = 2 * π := by
    have h1 := key (fun _ ↦ 1) diffContOnCl_const
    simp only [mul_one, ← hA, div_self hA0, one_re, one_mul] at h1
    field_simp at h1
    linarith
  have hy0 : conj y ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_conj, hy]
    exact one_ne_zero
  have hcy : ∀ θ ∈ Ioo 0 (2 * π), conj (c θ) ≠ y := by
    intro θ hθ h
    have h1 : circleMap 0 1 θ = circleMap 0 1 0 := by
      refine mul_right_cancel₀ hy0 ?_
      rw [← hcmul, ← h, conj_conj]
      simp [circleMap]
    exact hθ.1.ne' (injOn_circleMap_of_abs_sub_le' one_ne_zero (by simp) ⟨hθ.1.le, hθ.2⟩
      ⟨le_rfl, two_pi_pos⟩ h1)
  -- `m` has no zero on `(0, 2π)` and has positive mean, so it is positive there
  have hpos : ∀ θ ∈ Ioo 0 (2 * π), 0 < m θ := by
    by_contra! h
    obtain ⟨θ₁, hθ₁, h1⟩ := h
    have h2 : ∀ θ ∈ Ioo 0 (2 * π), m θ ≤ 0 := by
      intro θ hθ
      by_contra! h3
      obtain ⟨t, ht, ht0⟩ := isPreconnected_Ioo.intermediate_value hθ₁ hθ hmc.continuousOn
        ⟨h1, h3.le⟩
      exact hNre _ (by rw [norm_conj, hcn]) (hcy t ht) ht0
    have h4 : ∫ θ in 0..2 * π, m θ ≤ ∫ θ in 0..2 * π, (0 : ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo two_pi_pos.le (hmc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) h2
    rw [hint, intervalIntegral.integral_zero] at h4
    exact two_pi_pos.not_ge h4
  have hnonneg : ∀ θ ∈ Icc 0 (2 * π), 0 ≤ m θ := by
    have h1 : Ioo 0 (2 * π) ⊆ {θ | 0 ≤ m θ} := fun θ hθ ↦ (hpos θ hθ).le
    have h2 := (isClosed_le continuous_const hmc).closure_subset_iff.2 h1
    rw [closure_Ioo two_pi_pos.ne] at h2
    exact h2
  have hPc : Continuous fun θ ↦ P (c θ) :=
    (continuousOn_sphere_of_diffContOnCl hP).comp_continuous hcc fun θ ↦
      mem_sphere_zero_iff_norm.2 (hcn θ)
  obtain ⟨s, hs, hsy, hsP⟩ := hP1
  obtain ⟨θ, hθ, hθs⟩ : s / conj y ∈ circleMap 0 1 '' Ioc 0 (2 * π) := by
    rw [image_circleMap_Ioc, abs_one, mem_sphere_zero_iff_norm, norm_div, norm_conj, hy, hs,
      div_one]
  have hθc : c θ = s := by rw [hcmul, hθs, div_mul_cancel₀ _ hy0]
  have hθ' : θ < 2 * π := by
    refine lt_of_le_of_ne hθ.2 fun h ↦ hsy ?_
    rw [← hθc, hcmul, h, mul_left_comm, mul_conj_of_norm_eq_one hy]
    simp [circleMap]
  rw [key P hP]
  refine mul_pos (by positivity) (intervalIntegral.integral_pos two_pi_pos
    ((continuous_re.comp hPc).mul hmc).continuousOn
    (fun t ht ↦ mul_nonneg (hP0 _ (hcn t)) (hnonneg t ⟨ht.1.le, ht.2⟩))
    ⟨θ, ⟨hθ.1.le, hθ.2⟩, mul_pos (by rwa [hθc]) (hpos θ ⟨hθ.1, hθ'⟩)⟩)

/-! ### Three points of a circle -/

/-- Three different points of the unit circle have noncollinear images, in the form needed for
divided differences. -/
private lemma HasSupportLines.mul_div_ne {f : ℂ → ℂ} (hs : HasSupportLines f (closedBall 0 1))
    {α y u v : ℂ} (hα : ‖α‖ = 1) (hy : ‖y‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hvy : v ≠ y)
    (hyα : y ≠ α) (hvα : v ≠ α) :
    (y - u) * ((f y - f α) / (y - α)) ≠ (v - u) * ((f v - f α) / (v - α)) := by
  intro h
  have hS : ∀ p q : ℂ, ‖p‖ = 1 → ‖q‖ = 1 → q ≠ p →
      0 < ((f p - f q) * conj (p * deriv f p)).re := fun p q hp hq hpq ↦
    hs p (mem_closedBall_zero_iff.2 hp.le) q (hq.trans hp.symm).le hpq
  have hyα' : y - α ≠ 0 := sub_ne_zero.2 hyα
  have hvα' : v - α ≠ 0 := sub_ne_zero.2 hvα
  have hy1 := hS y α hy hα (Ne.symm hyα)
  rcases eq_or_ne v u with rfl | hvu
  · rw [sub_self, zero_mul, mul_eq_zero, div_eq_zero_iff, sub_eq_zero, sub_eq_zero] at h
    have h1 := (h.resolve_left (Ne.symm hvy)).resolve_right hyα'
    simp [h1] at hy1
  have hvu' : v - u ≠ 0 := sub_ne_zero.2 hvu
  -- the two chords from `f α` are real multiples of each other
  set c := (y - u) * (v - α) / ((y - α) * (v - u)) with hc
  have hcc : conj c = c := by
    have h0 : ∀ p : ℂ, ‖p‖ = 1 → p ≠ 0 := by rintro _ hp rfl; simp at hp
    have hy0 := h0 y hy
    have hu0 := h0 u hu
    have hv0 := h0 v hv
    have hα0 := h0 α hα
    simp only [hc, map_div₀, map_mul, map_sub, ← inv_eq_conj hy, ← inv_eq_conj hu,
      ← inv_eq_conj hv, ← inv_eq_conj hα]
    have h1 : v⁻¹ - u⁻¹ ≠ 0 := sub_ne_zero.2 fun h ↦ hvu (inv_injective h)
    have h2 : y⁻¹ - α⁻¹ ≠ 0 := sub_ne_zero.2 fun h ↦ hyα (inv_injective h)
    have h3 : u - v ≠ 0 := sub_ne_zero.2 (Ne.symm hvu)
    have h4 : α - y ≠ 0 := sub_ne_zero.2 (Ne.symm hyα)
    field_simp
    ring
  have hΔ : f v - f α = (c.re : ℂ) * (f y - f α) := by
    rw [conj_eq_iff_re.1 hcc, hc]
    field_simp
    field_simp at h
    linear_combination -h
  -- the support lines at the three points give contradictory bounds for the real factor
  set t := c.re
  have hv1 := hS v α hv hα (Ne.symm hvα)
  have hv2 := hS v y hv hy (Ne.symm hvy)
  have hy2 := hS y v hy hv hvy
  have hα1 := hS α y hα hy hyα
  have hα2 := hS α v hα hv hvα
  rw [hΔ, mul_assoc, re_ofReal_mul] at hv1
  rw [show f v - f y = ((t - 1 : ℝ) : ℂ) * (f y - f α) by push_cast; linear_combination hΔ,
    mul_assoc, re_ofReal_mul] at hv2
  rw [show f y - f v = ((1 - t : ℝ) : ℂ) * (f y - f α) by push_cast; linear_combination -hΔ,
    mul_assoc, re_ofReal_mul] at hy2
  rw [show f α - f y = ((-1 : ℝ) : ℂ) * (f y - f α) by push_cast; ring,
    mul_assoc, re_ofReal_mul] at hα1
  rw [show f α - f v = ((-t : ℝ) : ℂ) * (f y - f α) by push_cast; linear_combination -hΔ,
    mul_assoc, re_ofReal_mul] at hα2
  have ht1 : t < 1 := by linarith [pos_of_mul_pos_left hy2 hy1.le]
  have ht0 : 0 < t := by nlinarith
  nlinarith [pos_of_mul_pos_right hv1 ht0.le]

/-- The case of `HasSupportLines.mul_div_ne` in which two of the three points coincide. -/
private lemma HasSupportLines.mul_deriv_ne {f : ℂ → ℂ} (hs : HasSupportLines f (closedBall 0 1))
    {y u v : ℂ} (hy : ‖y‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hvy : v ≠ y) :
    (y - u) * deriv f y ≠ (v - u) * ((f v - f y) / (v - y)) := by
  intro h
  have h0 := hs y (mem_closedBall_zero_iff.2 hy.le) v (hv.trans hy.symm).le hvy
  have hvy' : v - y ≠ 0 := sub_ne_zero.2 hvy
  rcases eq_or_ne v u with rfl | hvu
  · rw [sub_self, zero_mul, mul_eq_zero, sub_eq_zero] at h
    simp [h.resolve_left (Ne.symm hvy)] at h0
  have hvu' : v - u ≠ 0 := sub_ne_zero.2 hvu
  have hne : ∀ p : ℂ, ‖p‖ = 1 → p ≠ 0 := by rintro _ hp rfl; simp at hp
  have hy0 := hne y hy
  have hu0 := hne u hu
  have hv0 := hne v hv
  -- the chord divided by the normal vector is purely imaginary
  set W := (y - u) * (y - v) / (y * (v - u)) with hW
  have hWc : conj W = -W := by
    simp only [hW, map_div₀, map_mul, map_sub, ← inv_eq_conj hy, ← inv_eq_conj hu,
      ← inv_eq_conj hv]
    have h1 : v⁻¹ - u⁻¹ ≠ 0 := sub_ne_zero.2 fun h ↦ hvu (inv_injective h)
    have h2 : u - v ≠ 0 := sub_ne_zero.2 (Ne.symm hvu)
    field_simp
    ring
  have hWre : W.re = 0 := by
    have := congrArg Complex.re hWc
    simp only [conj_re, neg_re] at this
    linarith
  have h1 : (f y - f v) * conj (y * deriv f y) = W * (normSq (deriv f y) : ℂ) := by
    have h2 : f y - f v = (y - u) * (y - v) / (v - u) * deriv f y := by
      field_simp
      field_simp at h
      linear_combination h
    rw [h2, normSq_eq_conj_mul_self, map_mul, ← inv_eq_conj hy, hW]
    field_simp
  rw [h1, re_mul_ofReal, hWre, zero_mul] at h0
  exact lt_irrefl _ h0

/-- Partial fractions for two simple poles on the unit circle. -/
private lemma circleAverage_mul_div_mul {ρ : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF : ContinuousOn F (sphere 0 ρ)) {y v : ℂ} (hy : ‖y‖ = 1) (hv : ‖v‖ = 1) (hvy : v ≠ y)
    (u : ℂ) :
    circleAverage (fun ζ ↦ F ζ * (ζ * (ζ - u) / ((ζ - y) * (ζ - v)))) 0 ρ =
      ((y - u) * circleAverage (fun ζ ↦ F ζ * (ζ / (ζ - y))) 0 ρ -
        (v - u) * circleAverage (fun ζ ↦ F ζ * (ζ / (ζ - v))) 0 ρ) / (y - v) := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hyv' : y - v ≠ 0 := sub_ne_zero.2 (Ne.symm hvy)
  have h1 := sub_ne_zero_of_mem_sphere hρ hy
  have h2 := sub_ne_zero_of_mem_sphere hρ hv
  rw [circleAverage_eq_add hρ0.le ((y - u) / (y - v)) (-((v - u) / (y - v)))
    (G := fun ζ ↦ F ζ * (ζ / (ζ - y))) (H := fun ζ ↦ F ζ * (ζ / (ζ - v)))
    (by fun_prop (disch := assumption)) (by fun_prop (disch := assumption)) fun ζ hζ ↦ ?_]
  · ring
  · have h3 := h1 ζ hζ
    have h4 := h2 ζ hζ
    field_simp
    ring

/-- The average of `ζ / ((ζ - α) * (ζ - w))` over a circle around both poles vanishes, also for
`α = w`. -/
private lemma circleAverage_inv_mul_div {ρ : ℝ} (hρ : 1 < ρ) {α w : ℂ} (hα : ‖α‖ = 1)
    (hw : ‖w‖ = 1) : circleAverage (fun ζ ↦ (ζ - α)⁻¹ * (ζ / (ζ - w))) 0 ρ = 0 := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have h1 := sub_ne_zero_of_mem_sphere hρ hα
  have h2 := sub_ne_zero_of_mem_sphere hρ hw
  rcases eq_or_ne α w with rfl | hne
  · have e : ∀ ζ ∈ sphere (0 : ℂ) ρ,
        (ζ - 0)⁻¹ • ((ζ - α)⁻¹ * (ζ / (ζ - α))) = (ζ - α) ^ (-2 : ℤ) := by
      intro ζ hζ
      have h3 := h1 ζ hζ
      have h4 := ne_zero_of_mem_sphere hρ0 hζ
      rw [sub_zero, smul_eq_mul, zpow_neg]
      norm_cast
      field_simp
    rw [circleAverage_eq_circleIntegral hρ0.ne', circleIntegral.integral_congr hρ0.le e,
      circleIntegral.integral_sub_zpow_of_ne (by decide), smul_zero]
  · have hne' : α - w ≠ 0 := sub_ne_zero.2 hne
    have hc : ∀ p : ℂ, ‖p‖ = 1 → circleAverage (fun ζ ↦ 1 * (ζ / (ζ - p))) 0 ρ = 1 := fun p hp ↦
      circleAverage_mul_div_sub hρ0 diffContOnCl_const (by rwa [mem_ball_zero_iff, hp])
    rw [circleAverage_eq_add hρ0.le (α - w)⁻¹ (-(α - w)⁻¹)
      (G := fun ζ ↦ 1 * (ζ / (ζ - α))) (H := fun ζ ↦ 1 * (ζ / (ζ - w)))
      (by fun_prop (disch := assumption)) (by fun_prop (disch := assumption)) fun ζ hζ ↦ ?_,
      hc α hα, hc w hw]
    · ring
    · have h3 := h1 ζ hζ
      have h4 := h2 ζ hζ
      field_simp
      ring

/-- For four points of the unit circle with `v ≠ y`, a divided difference of `f` at `α`, `y` and
`v`, written as an average over a larger circle, does not vanish. -/
private lemma HasSupportLines.circleAverage_ne_zero {f : ℂ → ℂ} {R ρ : ℝ} (hρ : 1 < ρ)
    (hρR : ρ < R) (hf : DifferentiableOn ℂ f (ball 0 R)) (hs : HasSupportLines f (closedBall 0 1))
    {α y u v : ℂ} (hα : ‖α‖ = 1) (hy : ‖y‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hvy : v ≠ y) :
    circleAverage (fun ζ ↦ f ζ * (ζ / ((ζ - α) * (ζ - y))) * ((ζ - u) / (ζ - v))) 0 ρ ≠ 0 := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 R := closedBall_subset_ball hρR
  have hmem : ∀ p : ℂ, ‖p‖ = 1 → p ∈ ball (0 : ℂ) ρ := fun p hp ↦ by rwa [mem_ball_zero_iff, hp]
  have hd : DifferentiableOn ℂ (dslope f α) (ball 0 R) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds
      (hsub (ball_subset_closedBall (hmem α hα))))).2 hf
  have hdc : ContinuousOn (dslope f α) (sphere 0 ρ) :=
    hd.continuousOn.mono (sphere_subset_closedBall.trans hsub)
  have h1 := sub_ne_zero_of_mem_sphere hρ hα
  have h2 := sub_ne_zero_of_mem_sphere hρ hy
  have h3 := sub_ne_zero_of_mem_sphere hρ hv
  have hc : ContinuousOn (fun ζ : ℂ ↦ (ζ - α)⁻¹) (sphere 0 ρ) := by
    fun_prop (disch := assumption)
  have key : circleAverage (fun ζ ↦ f ζ * (ζ / ((ζ - α) * (ζ - y))) * ((ζ - u) / (ζ - v))) 0 ρ =
      ((y - u) * dslope f α y - (v - u) * dslope f α v) / (y - v) := by
    rw [circleAverage_eq_add hρ0.le 1 (f α)
      (G := fun ζ ↦ dslope f α ζ * (ζ * (ζ - u) / ((ζ - y) * (ζ - v))))
      (H := fun ζ ↦ (ζ - α)⁻¹ * (ζ * (ζ - u) / ((ζ - y) * (ζ - v))))
      (hdc.mul (by fun_prop (disch := simp_all))) (hc.mul (by fun_prop (disch := simp_all)))
      fun ζ hζ ↦ ?_, circleAverage_mul_div_mul hρ hdc hy hv hvy,
      circleAverage_mul_div_mul hρ hc hy hv hvy, circleAverage_inv_mul_div hρ hα hy,
      circleAverage_inv_mul_div hρ hα hv,
      circleAverage_mul_div_sub hρ0 (hd.diffContOnCl_ball hsub) (hmem y hy),
      circleAverage_mul_div_sub hρ0 (hd.diffContOnCl_ball hsub) (hmem v hv)]
    · simp
    · have h4 := h1 ζ hζ
      have h5 := h2 ζ hζ
      have h6 := h3 ζ hζ
      have h7 : f ζ = f α + (ζ - α) * dslope f α ζ := by
        rw [← smul_eq_mul, sub_smul_dslope, add_sub_cancel]
      rw [h7]
      field_simp
      ring
  rw [key]
  refine div_ne_zero (sub_ne_zero.2 ?_) (sub_ne_zero.2 (Ne.symm hvy))
  rcases eq_or_ne y α with rfl | hyα
  · rw [dslope_same, dslope_of_ne f hvy, slope_def_field]
    exact hs.mul_deriv_ne hy hu hv hvy
  rcases eq_or_ne v α with rfl | hvα
  · rw [dslope_same, dslope_of_ne f hyα, slope_def_field]
    exact (hs.mul_deriv_ne hv hu hy hyα).symm
  · rw [dslope_of_ne f hyα, dslope_of_ne f hvα, slope_def_field, slope_def_field]
    exact hs.mul_div_ne hα hy hu hv hvy hyα hvα

/-! ### Opposite points of a convex curve -/

private lemma one_sub_exp_eq (s : ℂ) :
    1 - Complex.exp (2 * s * I) = -2 * I * Complex.sin s * Complex.exp (s * I) := by
  have h1 : Complex.exp (2 * s * I) = Complex.exp (s * I) * Complex.exp (s * I) := by
    rw [← Complex.exp_add]
    ring_nf
  have h2 : Complex.exp (-s * I) * Complex.exp (s * I) = 1 := by
    rw [← Complex.exp_add]
    simp
  rw [h1, Complex.sin]
  linear_combination (Complex.exp (-s * I) * Complex.exp (s * I) -
    Complex.exp (s * I) * Complex.exp (s * I)) * I_mul_I - h2

/-- For the points `a`, `b` and `z` of the unit circle with arguments `α`, `β` and `t`, the product
`(1 - conj a * z) * (1 - conj b * z)` is a real multiple of `conj c * z`, where `c` has argument
`(α + β) / 2`. -/
private lemma one_sub_mul_one_sub_eq (α β t : ℝ) :
    (1 - conj (circleMap 0 1 α) * circleMap 0 1 t) *
        (1 - conj (circleMap 0 1 β) * circleMap 0 1 t) =
      ((4 * Real.sin ((t - α) / 2) * Real.sin ((β - t) / 2) : ℝ) : ℂ) *
        (conj (circleMap 0 1 ((α + β) / 2)) * circleMap 0 1 t) := by
  have hmul : ∀ s : ℝ, conj (circleMap 0 1 s) * circleMap 0 1 t = Complex.exp ((t - s) * I) := by
    intro s
    simp only [circleMap_zero, ofReal_one, one_mul, ← Complex.exp_conj, ← Complex.exp_add, map_mul,
      conj_ofReal, conj_I]
    ring_nf
  have hsin : Real.sin ((β - t) / 2) = -Real.sin ((t - β) / 2) := by
    rw [← Real.sin_neg]
    ring_nf
  rw [hmul, hmul, hmul, show ((t : ℂ) - α) * I = 2 * ((t - α) / 2) * I by ring,
    show ((t : ℂ) - β) * I = 2 * ((t - β) / 2) * I by ring, one_sub_exp_eq, one_sub_exp_eq, hsin,
    show ((t : ℂ) - ((α + β) / 2 : ℝ)) * I = (t - α) / 2 * I + (t - β) / 2 * I by push_cast; ring,
    Complex.exp_add]
  push_cast
  linear_combination (4 * Complex.sin ((t - α) / 2) * Complex.sin ((t - β) / 2) *
    Complex.exp ((t - α) / 2 * I) * Complex.exp ((t - β) / 2 * I)) * I_mul_I

/-- Let `g` be holomorphic across the unit circle with strict support lines at the points of the
closed unit disc. For every `u` on the unit circle there is a `w` on the unit circle such that
`(1 - u * z) * (1 - w * z) * g' z` maps the unit circle, except the zeros `conj u` and `conj w`,
into an open half-plane whose boundary passes through `0`. -/
private lemma HasSupportLines.exists_opposite {g : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hs : HasSupportLines g (closedBall 0 1))
    {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ w κ : ℂ, ‖w‖ = 1 ∧ ∀ z, ‖z‖ = 1 → u * z ≠ 1 → w * z ≠ 1 →
      0 < (κ * ((1 - u * z) * (1 - w * z) * deriv g z)).re := by
  obtain ⟨α, -, hα⟩ : conj u ∈ circleMap 0 1 '' Ioc 0 (2 * π) := by
    rw [image_circleMap_Ioc, abs_one, mem_sphere_zero_iff_norm, norm_conj, hu]
  set c : ℝ → ℂ := circleMap 0 1 with hc
  obtain rfl : u = conj (c α) := by rw [hα, conj_conj]
  have hcn : ∀ t, ‖c t‖ = 1 := fun t ↦ by simp [hc]
  have hcm : ∀ t, conj (c t) * c t = 1 := fun t ↦ by
    rw [mul_comm]
    exact mul_conj_of_norm_eq_one (hcn t)
  set ψ : ℂ → ℂ := fun z ↦ z * deriv g z with hψ
  have hS : ∀ s t, c t ≠ c s → 0 < ((g (c s) - g (c t)) * conj (ψ (c s))).re := fun s t h ↦
    hs _ (mem_closedBall_zero_iff.2 (hcn s).le) _ ((hcn t).trans (hcn s).symm).le h
  -- the height of `g (c t)` in the direction `ψ (c α)`, normal to the image curve at `g (c α)`
  set l : ℝ → ℝ := fun t ↦ (g (c t) * conj (ψ (c α))).re with hl
  have hld : ∀ t, HasDerivAt l (-(ψ (c t) * conj (ψ (c α))).im) t := by
    intro t
    have h0 : DifferentiableAt ℂ g (c t) := hg.differentiableAt (isOpen_ball.mem_nhds (by
      rw [mem_ball_zero_iff, hcn]
      exact hR))
    have h1 : HasDerivAt (fun t ↦ g (c t)) (deriv g (c t) * (c t * I)) t :=
      HasDerivAt.comp_of_eq t h0.hasDerivAt (hasDerivAt_circleMap 0 1 t) rfl
    have h2 := reCLM.hasFDerivAt.comp_hasDerivAt t (h1.mul_const (conj (ψ (c α))))
    have h3 : reCLM (deriv g (c t) * (c t * I) * conj (ψ (c α))) =
        -(ψ (c t) * conj (ψ (c α))).im := by
      rw [reCLM_apply, show deriv g (c t) * (c t * I) * conj (ψ (c α)) =
        (ψ (c t) * conj (ψ (c α))) * I by simp only [hψ]; ring, mul_I_re]
    rw [h3] at h2
    exact h2
  have hlc : Continuous l := continuous_iff_continuousAt.2 fun t ↦ (hld t).continuousAt
  have hinj : InjOn c (Ico α (α + 2 * π)) := injOn_circleMap_of_abs_sub_le' one_ne_zero (by simp)
  have hper : c (α + 2 * π) = c α := by simp [hc, circleMap, add_mul, Complex.exp_add]
  have hαm : α ∈ Ico α (α + 2 * π) := ⟨le_rfl, by linarith [two_pi_pos]⟩
  -- the height is largest at `α`, and smallest at some `β`
  have hlα : ∀ t ∈ Ioo α (α + 2 * π), l t < l α := by
    intro t ht
    have h1 := hS α t fun h ↦ ht.1.ne' (hinj ⟨ht.1.le, ht.2⟩ hαm h)
    rw [sub_mul, sub_re] at h1
    exact sub_pos.1 h1
  obtain ⟨β, hβ, hβmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (by linarith [two_pi_pos] : α ≤ α + 2 * π)) hlc.continuousOn
  have hβlt : l β < l α := by
    have h1 : α + π ∈ Ioo α (α + 2 * π) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    exact (hβmin (Ioo_subset_Icc_self h1)).trans_lt (hlα _ h1)
  have hβ' : β ∈ Ioo α (α + 2 * π) := by
    refine ⟨lt_of_le_of_ne hβ.1 ?_, lt_of_le_of_ne hβ.2 ?_⟩
    · rintro rfl
      exact lt_irrefl _ hβlt
    · rintro rfl
      simp only [hl, hper] at hβlt
      exact lt_irrefl _ hβlt
  have hψ0 : ψ (c α) ≠ 0 := by
    intro h
    have h1 := hS α β fun h ↦ hβ'.1.ne' (hinj ⟨hβ'.1.le, hβ'.2⟩ hαm h)
    simp [h] at h1
  -- the height has no other critical point
  have hcrit : ∀ t ∈ Ioo α (α + 2 * π), t ≠ β → -(ψ (c t) * conj (ψ (c α))).im ≠ 0 := by
    intro t ht htβ h
    have h1 : conj (ψ (c t) * conj (ψ (c α))) = ψ (c t) * conj (ψ (c α)) :=
      conj_eq_iff_im.2 (neg_eq_zero.1 h)
    set r := (ψ (c t) * conj (ψ (c α))).re
    have h2 : ((r : ℝ) : ℂ) = ψ (c t) * conj (ψ (c α)) := conj_eq_iff_re.1 h1
    have h3 : conj (ψ (c t)) = ((r / normSq (ψ (c α)) : ℝ) : ℂ) * conj (ψ (c α)) := by
      have h4 : ((normSq (ψ (c α)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (normSq_pos.2 hψ0).ne'
      push_cast
      rw [div_mul_eq_mul_div, eq_div_iff h4, h2, ← h1,
        map_mul (starRingEnd ℂ) (ψ (c t)) (conj (ψ (c α))), conj_conj, ← mul_conj]
      ring
    have h4 : ∀ s, ((g (c t) - g (c s)) * conj (ψ (c t))).re =
        r / normSq (ψ (c α)) * (l t - l s) := by
      intro s
      rw [h3, mul_left_comm, re_ofReal_mul, sub_mul, sub_re]
    have h5 := hS t α fun h ↦ ht.1.ne (hinj hαm ⟨ht.1.le, ht.2⟩ h)
    have h6 := hS t β fun h ↦ htβ (hinj ⟨hβ'.1.le, hβ'.2⟩ ⟨ht.1.le, ht.2⟩ h).symm
    rw [h4] at h5 h6
    have h7 : 0 ≤ l t - l β := sub_nonneg.2 (hβmin (Ioo_subset_Icc_self ht))
    nlinarith [pos_of_mul_pos_left h6 h7, hlα t ht]
  -- so it decreases on `(α, β)` and increases on `(β, α + 2π)`
  have hdec : ∀ t ∈ Ioo α β, -(ψ (c t) * conj (ψ (c α))).im < 0 := by
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo α β)
      (fun t _ ↦ (hld t).hasDerivWithinAt)
      (fun t ht ↦ hcrit t ⟨ht.1, ht.2.trans hβ'.2⟩ ht.2.ne) with h | h
    · exact h
    · obtain ⟨t, ht, h1⟩ := exists_hasDerivAt_eq_slope l _ hβ'.1 hlc.continuousOn fun t _ ↦ hld t
      have h2 := h t ht
      rw [h1] at h2
      exact absurd h2 (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hβlt.le)
        (sub_nonneg.2 hβ'.1.le)).not_gt
  have hinc : ∀ t ∈ Ioo β (α + 2 * π), 0 < -(ψ (c t) * conj (ψ (c α))).im := by
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo β (α + 2 * π))
      (fun t _ ↦ (hld t).hasDerivWithinAt)
      (fun t ht ↦ hcrit t ⟨hβ'.1.trans ht.1, ht.2⟩ ht.1.ne') with h | h
    · obtain ⟨t, ht, h1⟩ := exists_hasDerivAt_eq_slope l _ hβ'.2 hlc.continuousOn fun t _ ↦ hld t
      have h2 := h t ht
      have h3 : l (α + 2 * π) = l α := by simp only [hl, hper]
      rw [h1, h3] at h2
      exact absurd h2 (div_nonneg (sub_nonneg.2 hβlt.le) (sub_nonneg.2 hβ'.2.le)).not_gt
    · exact h
  refine ⟨conj (c β), -I * c ((α + β) / 2) * conj (ψ (c α)), by rw [norm_conj, hcn],
    fun z hz hzα hzβ ↦ ?_⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ioo α (α + 2 * π), c t = z := by
    obtain ⟨s, hs, hsz⟩ : conj (c α) * z ∈ circleMap 0 1 '' Ioc 0 (2 * π) := by
      rw [image_circleMap_Ioc, abs_one, mem_sphere_zero_iff_norm, norm_mul, norm_conj, hz, hcn,
        mul_one]
    have h1 : c (α + s) = c α * circleMap 0 1 s := by
      simp only [hc, circleMap_zero, ofReal_one, one_mul, ofReal_add, add_mul, Complex.exp_add]
    refine ⟨α + s, ⟨by linarith [hs.1], add_lt_add_of_le_of_lt le_rfl
      (lt_of_le_of_ne hs.2 fun h ↦ hzα ?_)⟩, ?_⟩
    · rw [← hsz, h]
      simp [circleMap]
    · rw [h1, hsz, ← mul_assoc, mul_comm (c α), hcm, one_mul]
  have htβ : t ≠ β := fun h ↦ hzβ (by rw [h, hcm])
  have h1 : -I * c ((α + β) / 2) * conj (ψ (c α)) *
      ((1 - conj (c α) * c t) * (1 - conj (c β) * c t) * deriv g (c t)) =
      ((4 * Real.sin ((t - α) / 2) * Real.sin ((β - t) / 2) : ℝ) : ℂ) *
        (-I * (ψ (c t) * conj (ψ (c α)))) := by
    rw [one_sub_mul_one_sub_eq α β t]
    simp only [hψ]
    linear_combination (-I * conj (c α * deriv g (c α)) * c t * deriv g (c t) *
      ((4 * Real.sin ((t - α) / 2) * Real.sin ((β - t) / 2) : ℝ) : ℂ)) * hcm ((α + β) / 2)
  have h2 : (-I * (ψ (c t) * conj (ψ (c α)))).re = (ψ (c t) * conj (ψ (c α))).im := by simp
  rw [h1, re_ofReal_mul, h2]
  have h3 : 0 < Real.sin ((t - α) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  rcases lt_or_gt_of_ne htβ with h | h
  · have h4 : 0 < Real.sin ((β - t) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.1, hβ'.2])
    exact mul_pos (by positivity) (neg_neg_iff_pos.1 (hdec t ⟨ht.1, h⟩))
  · have h4 : Real.sin ((β - t) / 2) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [ht.2, hβ'.1])
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity) h4)
      (neg_pos.1 (hinc t ⟨h, ht.2⟩))

/-! ### Functions holomorphic across the unit circle -/

/-- For `u` and `v` on the unit circle, the average of `f ζ * (g' ζ⁻¹ / ζ) * ((ζ - u) / (ζ - v))`
over a circle of radius `ρ > 1` does not vanish. -/
private lemma HasSupportLines.circleAverage_mul_ne_zero {f g : ℂ → ℂ} {R ρ : ℝ} (hρ : 1 < ρ)
    (hρR : ρ < R) (hf : DifferentiableOn ℂ f (ball 0 R)) (hfs : HasSupportLines f (closedBall 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hgs : HasSupportLines g (closedBall 0 1))
    {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    circleAverage (fun ζ ↦ f ζ * (ζ⁻¹ * deriv g ζ⁻¹) * ((ζ - u) / (ζ - v))) 0 ρ ≠ 0 := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hR : 1 < R := hρ.trans hρR
  obtain ⟨w, κ, hw, hκ⟩ := hgs.exists_opposite hR hg hu
  set P : ℂ → ℂ := fun z ↦ κ * ((1 - u * z) * (1 - w * z) * deriv g z) with hP
  have hPd : DiffContOnCl ℂ P (ball 0 1) := by
    have h1 : DifferentiableOn ℂ (deriv g) (ball 0 R) := hg.deriv isOpen_ball
    refine DifferentiableOn.diffContOnCl_ball (U := ball 0 R) ?_ (closedBall_subset_ball hR)
    fun_prop
  have h1 := sub_ne_zero_of_mem_sphere hρ hv
  have h2 := sub_ne_zero_of_mem_sphere hρ hw
  have hfc : ContinuousOn f (sphere 0 ρ) := hf.continuousOn.mono
    (sphere_subset_closedBall.trans (closedBall_subset_ball hρR))
  have hΦ : ContinuousOn (fun ζ ↦ f ζ * (ζ / ((ζ - v) * (ζ - w)))) (sphere 0 ρ) :=
    hfc.mul (by fun_prop (disch := simp_all))
  have hP0 : ∀ s, ‖s‖ = 1 → 0 ≤ (P s).re := by
    intro s hs
    by_cases h3 : u * s = 1
    · simp [hP, h3]
    by_cases h4 : w * s = 1
    · simp [hP, h4]
    exact (hκ s hs h3 h4).le
  have hP1 : ∃ s, ‖s‖ = 1 ∧ w * s ≠ 1 ∧ 0 < (P s).re := by
    have hu' := mul_conj_of_norm_eq_one hu
    rcases eq_or_ne w (-u) with rfl | hwu
    · have h3 : u * (I * conj u) ≠ 1 := by
        rw [mul_left_comm, hu']
        exact fun h ↦ by simpa using congrArg Complex.re h
      have h4 : -u * (I * conj u) ≠ 1 := by
        rw [neg_mul, mul_left_comm, hu']
        exact fun h ↦ by simpa using congrArg Complex.re h
      exact ⟨I * conj u, by simp [hu], h4, hκ _ (by simp [hu]) h3 h4⟩
    · have h3 : u * -conj u ≠ 1 := by
        rw [mul_neg, hu']
        norm_num
      have h4 : w * -conj u ≠ 1 := fun h ↦ hwu (by linear_combination -u * h - w * hu')
      exact ⟨-conj u, by simp [hu], h4, hκ _ (by simp [hu]) h3 h4⟩
  have key := re_circleAverage_mul_comp_inv_div_pos hρ hΦ hw (fun u' v' hu' hv' hvw ↦
    hfs.circleAverage_ne_zero hρ hρR hf hv hw hu' hv' hvw) hPd hP0 hP1
  have e : ∀ ζ ∈ sphere (0 : ℂ) ρ, f ζ * (ζ / ((ζ - v) * (ζ - w))) * P ζ⁻¹ =
      κ * (f ζ * (ζ⁻¹ * deriv g ζ⁻¹) * ((ζ - u) / (ζ - v))) := by
    intro ζ hζ
    have h3 := h1 ζ hζ
    have h4 := h2 ζ hζ
    have h5 := ne_zero_of_mem_sphere hρ0 hζ
    simp only [hP]
    field_simp
  rw [circleAverage_congr hρ0.le e, circleAverage_const_mul] at key
  intro h
  simp [h] at key

/-- The support-line inequality at the point `1` for the Hadamard product of `f` and `g`, with both
sides written as averages over a circle of radius `ρ > 1`. -/
private lemma HasSupportLines.re_circleAverage_div_pos {f g : ℂ → ℂ} {R ρ : ℝ} (hρ : 1 < ρ)
    (hρR : ρ < R) (hf : DifferentiableOn ℂ f (ball 0 R)) (hfs : HasSupportLines f (closedBall 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hgs : HasSupportLines g (closedBall 0 1))
    {x : ℂ} (hx : ‖x‖ ≤ 1) (hx1 : x ≠ 1) :
    0 < (circleAverage (fun ζ ↦ f ζ * (g ζ⁻¹ - g (x * ζ⁻¹))) 0 ρ /
      circleAverage (fun ζ ↦ f ζ * (ζ⁻¹ * deriv g ζ⁻¹)) 0 ρ).re := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 R := closedBall_subset_ball (hρ.trans hρR)
  have hg' : DifferentiableOn ℂ (deriv g) (ball 0 R) := hg.deriv isOpen_ball
  have hd : ∀ z ∈ closedBall (0 : ℂ) 1, deriv g z ≠ 0 := by
    intro z hz h
    rcases eq_or_ne z 0 with rfl | hz0
    · exact Complex.deriv_ne_zero_of_injOn isOpen_ball
        (hg.mono (ball_subset_closedBall.trans hsub))
        (hgs.injOn.mono ball_subset_closedBall) (mem_ball_self one_pos) h
    · simpa [h] using hgs z hz 0 (by simp) (Ne.symm hz0)
  have hPd : DiffContOnCl ℂ (chordQuotient g x) (ball 0 1) :=
    (differentiableOn_chordQuotient (closedBall_mem_nhds _ one_pos) (hg.mono hsub)
      (hg'.mono hsub) hd fun z hz ↦ mem_closedBall_zero_iff.2
        ((norm_mul_le_of_norm_le_one hx).trans (mem_closedBall_zero_iff.1 hz))).diffContOnCl_ball
      subset_rfl
  have hPpos : ∀ s, ‖s‖ = 1 → 0 < (chordQuotient g x s).re := by
    intro s hs
    have hsb : s ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hs.le
    have hs0 : s ≠ 0 := by
      rw [← norm_ne_zero_iff, hs]
      exact one_ne_zero
    have h1 := hgs s hsb (x * s) (norm_mul_le_of_norm_le_one hx)
      fun h ↦ hx1 (mul_right_cancel₀ hs0 (h.trans (one_mul s).symm))
    rw [re_sub_mul_conj_eq g x hs0 (hd s hsb)] at h1
    exact pos_of_mul_pos_left h1 (normSq_nonneg _)
  have hinv : ∀ ζ ∈ sphere (0 : ℂ) ρ, ζ⁻¹ ∈ closedBall (0 : ℂ) 1 := fun ζ hζ ↦
    ball_subset_closedBall (inv_mem_ball hρ hζ)
  have hfc : ContinuousOn f (sphere 0 ρ) := hf.continuousOn.mono
    (sphere_subset_closedBall.trans (closedBall_subset_ball hρR))
  have hic : ContinuousOn (fun ζ : ℂ ↦ ζ⁻¹) (sphere 0 ρ) :=
    continuousOn_inv₀.mono fun ζ hζ ↦ ne_zero_of_mem_sphere hρ0 hζ
  have hΦ : ContinuousOn (fun ζ ↦ f ζ * (ζ⁻¹ * deriv g ζ⁻¹)) (sphere 0 ρ) :=
    hfc.mul (hic.mul (hg'.continuousOn.comp hic fun ζ hζ ↦ hsub (hinv ζ hζ)))
  have key := re_circleAverage_mul_comp_inv_div_pos hρ hΦ (y := 1) (by simp)
    (fun u v hu hv _ ↦ hfs.circleAverage_mul_ne_zero hρ hρR hf hg hgs hu hv)
    hPd (fun s hs ↦ (hPpos s hs).le) ⟨-1, by simp, by norm_num, hPpos _ (by simp)⟩
  have e : ∀ ζ ∈ sphere (0 : ℂ) ρ, f ζ * (ζ⁻¹ * deriv g ζ⁻¹) * chordQuotient g x ζ⁻¹ =
      f ζ * (g ζ⁻¹ - g (x * ζ⁻¹)) := by
    intro ζ hζ
    rw [← chordQuotient_mul g x (inv_ne_zero (ne_zero_of_mem_sphere hρ0 hζ)) (hd _ (hinv ζ hζ))]
    ring
  rwa [circleAverage_congr hρ0.le e] at key

/-! ### Taylor coefficients -/

private lemma hasSum_taylorCoeff {f : ℂ → ℂ} {r : ℝ} (hf : DifferentiableOn ℂ f (ball 0 r)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) r) : HasSum (fun n ↦ taylorCoeff f n * z ^ n) (f z) := by
  convert Complex.hasSum_taylorSeries_on_ball hf hz using 2 with n
  simp only [taylorCoeff, smul_eq_mul, sub_zero]
  ring

private lemma hasSum_mul_taylorCoeff {f : ℂ → ℂ} {r : ℝ} (hf : DifferentiableOn ℂ f (ball 0 r))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    HasSum (fun n ↦ n * taylorCoeff f n * z ^ n) (z * deriv f z) := by
  have h := (hasSum_taylorCoeff (hf.deriv isOpen_ball) hz).mul_left z
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  convert h using 2 with n
  simp only [taylorCoeff, iteratedDeriv_succ', Nat.factorial_succ]
  have h1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have h2 : ((n ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  push_cast at h1 ⊢
  field_simp
  ring

private lemma taylorCoeff_eq_of_hasFPowerSeriesOnBall {f : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} {r : ENNReal} (h : HasFPowerSeriesOnBall f p 0 r) (n : ℕ) :
    taylorCoeff f n = p n fun _ ↦ 1 := by
  have h1 := h.factorial_smul 1 n
  rw [← iteratedDeriv_eq_iteratedFDeriv] at h1
  have h2 : ((n ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [taylorCoeff, ← h1, nsmul_eq_mul, mul_div_cancel_left₀ _ h2]

/-- The sum of a power series on the unit disc is holomorphic there, and the coefficients of the
series are its Taylor coefficients. -/
private lemma differentiableOn_and_taylorCoeff_eq_of_hasSum {f : ℂ → ℂ} {c : ℕ → ℂ}
    (h : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ c n * z ^ n) (f z)) :
    DifferentiableOn ℂ f (ball 0 1) ∧ ∀ n, taylorCoeff f n = c n := by
  have hp : HasFPowerSeriesOnBall f (.ofScalars ℂ c) 0 1 := by
    refine ⟨?_, one_pos, fun {y} hy ↦ ?_⟩
    · refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
      refine FormalMultilinearSeries.le_radius_of_summable _ ?_
      simpa using (h r (by simpa using hr)).summable.norm
    · have hy' : y ∈ ball (0 : ℂ) 1 := by
        rwa [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one] at hy
      simpa [mul_comm] using h y hy'
  refine ⟨?_, fun n ↦ ?_⟩
  · have h1 := hp.differentiableOn
    rwa [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one] at h1
  · rw [taylorCoeff_eq_of_hasFPowerSeriesOnBall hp]
    simp

private lemma hasSum_hadamardProduct {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n ↦ taylorCoeff f n * taylorCoeff g n * z ^ n) (hadamardProduct f g z) := by
  refine Summable.hasSum ?_
  have hs : ((√‖z‖ : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_lt' one_pos).2 (by simpa using hz)
  have h1 := (hasSum_taylorCoeff hf hs).summable.norm
  have h2 := (hasSum_taylorCoeff hg hs).summable.norm
  refine Summable.of_norm_bounded (h1.mul_right
    (∑' n, ‖taylorCoeff g n * ((√‖z‖ : ℝ) : ℂ) ^ n‖)) fun n ↦ ?_
  have h3 : ‖taylorCoeff f n * taylorCoeff g n * z ^ n‖ =
      ‖taylorCoeff f n * ((√‖z‖ : ℝ) : ℂ) ^ n‖ * ‖taylorCoeff g n * ((√‖z‖ : ℝ) : ℂ) ^ n‖ := by
    simp only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    nth_rewrite 1 [← Real.mul_self_sqrt (norm_nonneg z)]
    ring
  rw [h3]
  exact mul_le_mul_of_nonneg_left (h2.le_tsum n fun _ _ ↦ norm_nonneg _) (norm_nonneg _)

private lemma taylorCoeff_comp_mul {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {a : ℂ}
    (ha : ‖a‖ ≤ 1) (n : ℕ) : taylorCoeff (fun z ↦ f (a * z)) n = a ^ n * taylorCoeff f n := by
  refine (differentiableOn_and_taylorCoeff_eq_of_hasSum (c := fun n ↦ a ^ n * taylorCoeff f n)
    fun z hz ↦ ?_).2 n
  convert hasSum_taylorCoeff hf (mul_mem_ball ha hz) using 2 with n
  ring

/-- Cauchy's formula for the Taylor coefficients as an average over a circle. -/
private lemma circleAverage_mul_inv_pow {F : ℂ → ℂ} {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hF : DifferentiableOn ℂ F (ball 0 R)) (n : ℕ) :
    circleAverage (fun ζ ↦ F ζ * ζ⁻¹ ^ n) 0 ρ = taylorCoeff F n := by
  lift ρ to NNReal using hρ.le
  have h1 : HasFPowerSeriesOnBall F (cauchyPowerSeries F 0 ρ) 0 ρ :=
    (hF.mono (closedBall_subset_ball hρR)).hasFPowerSeriesOnBall (by exact_mod_cast hρ)
  rw [taylorCoeff_eq_of_hasFPowerSeriesOnBall h1, cauchyPowerSeries_apply,
    circleAverage_eq_circleIntegral hρ.ne']
  congr 1
  refine circleIntegral.integral_congr hρ.le fun z _ ↦ ?_
  simp only [smul_eq_mul, one_div]
  ring

/-- The average of `F ζ * G ζ⁻¹` over a circle is the sum of the products of the coefficients. -/
private lemma hasSum_circleAverage_mul_inv {F G : ℂ → ℂ} {c : ℕ → ℂ} {R ρ : ℝ} (hρ : 0 < ρ)
    (hρR : ρ < R) (hF : DifferentiableOn ℂ F (ball 0 R))
    (hG : ∀ z : ℂ, ‖z‖ = ρ⁻¹ → HasSum (fun n ↦ c n * z ^ n) (G z)) :
    HasSum (fun n ↦ taylorCoeff F n * c n) (circleAverage (fun ζ ↦ F ζ * G ζ⁻¹) 0 ρ) := by
  have hFc : Continuous fun θ : ℝ ↦ F (circleMap 0 ρ θ) :=
    (hF.continuousOn.mono (sphere_subset_closedBall.trans
      (closedBall_subset_ball hρR))).comp_continuous (by fun_prop) fun θ ↦
      circleMap_mem_sphere 0 hρ.le θ
  have hne : ∀ θ : ℝ, circleMap 0 ρ θ ≠ 0 := fun θ ↦ circleMap_ne_center hρ.ne'
  have hsum : Summable fun n ↦ ‖c n‖ * ρ⁻¹ ^ n := by
    simpa [abs_of_pos hρ] using (hG (ρ⁻¹ : ℝ) (by simp [abs_of_pos hρ])).summable.norm
  have hterm : ∀ n, taylorCoeff F n * c n =
      (2 * π)⁻¹ • ∫ θ in 0..2 * π, F (circleMap 0 ρ θ) * (c n * (circleMap 0 ρ θ)⁻¹ ^ n) := by
    intro n
    rw [← circleAverage_mul_inv_pow hρ hρR hF n, mul_comm, ← circleAverage_const_mul,
      circleAverage_def]
    congr 2
    ext θ
    ring
  simp only [hterm, circleAverage_def]
  refine HasSum.const_smul _ ?_
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n θ ↦ ‖F (circleMap 0 ρ θ)‖ * (‖c n‖ * ρ⁻¹ ^ n)) (fun n ↦ ?_) (fun n ↦ ?_) ?_ ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    exact hFc.mul (by fun_prop (disch := assumption))
  · refine .of_forall fun θ _ ↦ le_of_eq ?_
    simp [abs_of_pos hρ]
  · exact .of_forall fun θ _ ↦ hsum.mul_left _
  · simp only [tsum_mul_left]
    exact (hFc.norm.mul_const _).intervalIntegrable _ _
  · refine .of_forall fun θ _ ↦ (hG _ ?_).mul_left _
    simp [abs_of_pos hρ]

/-! ### The Hadamard product -/

private lemma HasSupportLines.comp_mul {f : ℂ → ℂ} (hs : HasSupportLines f (ball 0 1)) {a : ℂ}
    (ha0 : a ≠ 0) (ha : ‖a‖ < 1) : HasSupportLines (fun z ↦ f (a * z)) (closedBall 0 1) := by
  intro ζ hζ z hz hne
  have h1 : a * ζ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg a) (mem_closedBall_zero_iff.1 hζ)).trans_lt ha
  have h2 : ‖a * z‖ ≤ ‖a * ζ‖ := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg a)
  have h3 := hs (a * ζ) h1 (a * z) h2 fun h ↦ hne (mul_left_cancel₀ ha0 h)
  rwa [deriv_comp_mul_left, smul_eq_mul, mul_left_comm, ← mul_assoc]

private lemma differentiableOn_comp_mul {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {a : ℂ}
    (ha0 : a ≠ 0) : DifferentiableOn ℂ (fun z ↦ f (a * z)) (ball 0 ‖a‖⁻¹) := by
  refine hf.comp (by fun_prop) fun z hz ↦ ?_
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_mul]
  exact (lt_inv_mul_iff₀ (norm_pos_iff.2 ha0)).1 (by simpa using hz)

/-- The Hadamard product of two holomorphic functions on the unit disc with strict support lines has
strict support lines. -/
private lemma hasSupportLines_hadamardProduct {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hfs : HasSupportLines f (ball 0 1))
    (hgs : HasSupportLines g (ball 0 1)) :
    HasSupportLines (hadamardProduct f g) (ball 0 1) := by
  intro ζ hζ z hz hne
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    exact hne (by simpa using hz)
  have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hz.trans_lt (mem_ball_zero_iff.1 hζ))
  obtain ⟨hhd, hhc⟩ := differentiableOn_and_taylorCoeff_eq_of_hasSum
    fun w hw ↦ hasSum_hadamardProduct hf hg hw
  obtain ⟨x, rfl⟩ : ∃ x, z = x * ζ := ⟨z / ζ, (div_mul_cancel₀ z hζ0).symm⟩
  have hx : ‖x‖ ≤ 1 := by
    rw [norm_mul] at hz
    exact le_of_mul_le_mul_right (by simpa using hz) (norm_pos_iff.2 hζ0)
  have hx1 : x ≠ 1 := fun h ↦ hne (by rw [h, one_mul])
  -- write `ζ = a * b` with `‖a‖ = ‖b‖ < 1` and rescale both functions
  obtain ⟨a, b, s, hs0, hs1, hab, hna, hnb⟩ :
      ∃ (a b : ℂ) (s : ℝ), 0 < s ∧ s < 1 ∧ a * b = ζ ∧ ‖a‖ = s ∧ ‖b‖ = s := by
    have hs0 : 0 < √‖ζ‖ := Real.sqrt_pos.2 (norm_pos_iff.2 hζ0)
    have hna : ‖((√‖ζ‖ : ℝ) : ℂ)‖ = √‖ζ‖ := by rw [norm_real, Real.norm_of_nonneg hs0.le]
    refine ⟨((√‖ζ‖ : ℝ) : ℂ), ζ / ((√‖ζ‖ : ℝ) : ℂ), √‖ζ‖, hs0,
      (Real.sqrt_lt' one_pos).2 (by simpa using hζ),
      mul_div_cancel₀ ζ (by exact_mod_cast hs0.ne'), hna, ?_⟩
    rw [norm_div, hna, div_eq_iff hs0.ne', Real.mul_self_sqrt (norm_nonneg ζ)]
  have ha0 : a ≠ 0 := norm_ne_zero_iff.1 (hna ▸ hs0.ne')
  have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (hnb ▸ hs0.ne')
  obtain ⟨ρ, hρ, hρR⟩ := exists_between ((one_lt_inv₀ hs0).2 hs1)
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hF := differentiableOn_comp_mul hf ha0
  have hG := differentiableOn_comp_mul hg hb0
  rw [hna] at hF
  rw [hnb] at hG
  have key := (hfs.comp_mul ha0 (hna.trans_lt hs1)).re_circleAverage_div_pos hρ hρR hF hG
    (hgs.comp_mul hb0 (hnb.trans_lt hs1)) hx hx1
  have hinv : ∀ w : ℂ, ‖w‖ = ρ⁻¹ → w ∈ ball (0 : ℂ) 1 := by
    intro w hw
    rw [mem_ball_zero_iff, hw]
    exact inv_lt_one_of_one_lt₀ hρ
  have hN : circleAverage (fun ξ ↦ f (a * ξ) * (g (b * ξ⁻¹) - g (b * (x * ξ⁻¹)))) 0 ρ =
      hadamardProduct f g ζ - hadamardProduct f g (x * ζ) := by
    have h1 := hasSum_circleAverage_mul_inv (G := fun w ↦ g (b * w) - g (b * (x * w)))
      (c := fun n ↦ b ^ n * taylorCoeff g n * (1 - x ^ n)) hρ0 hρR hF fun w hw ↦ by
        convert (hasSum_taylorCoeff hg (mul_mem_ball (hnb.trans_lt hs1).le (hinv w hw))).sub
          (hasSum_taylorCoeff hg (mul_mem_ball (hnb.trans_lt hs1).le
            (mul_mem_ball hx (hinv w hw)))) using 2 with n
        ring
    refine h1.unique ?_
    convert (hasSum_hadamardProduct hf hg hζ).sub (hasSum_hadamardProduct hf hg hzb) using 2 with n
    rw [taylorCoeff_comp_mul hf (hna.trans_lt hs1).le, ← hab]
    ring
  have hD : circleAverage (fun ξ ↦ f (a * ξ) * (ξ⁻¹ * deriv (fun w ↦ g (b * w)) ξ⁻¹)) 0 ρ =
      ζ * deriv (hadamardProduct f g) ζ := by
    have h1 := hasSum_circleAverage_mul_inv (G := fun w ↦ w * deriv (fun w ↦ g (b * w)) w)
      (c := fun n ↦ n * taylorCoeff (fun w ↦ g (b * w)) n) hρ0 hρR hF fun w hw ↦
        hasSum_mul_taylorCoeff hG (ball_subset_ball ((one_lt_inv₀ hs0).2 hs1).le (hinv w hw))
    refine h1.unique ?_
    convert hasSum_mul_taylorCoeff hhd hζ using 2 with n
    rw [taylorCoeff_comp_mul hf (hna.trans_lt hs1).le,
      taylorCoeff_comp_mul hg (hnb.trans_lt hs1).le, hhc, ← hab]
    ring
  rw [hN, hD] at key
  set N := hadamardProduct f g ζ - hadamardProduct f g (x * ζ)
  set D := ζ * deriv (hadamardProduct f g) ζ
  have hD0 : D ≠ 0 := fun h ↦ by simp [h] at key
  have h1 : N * conj D = N / D * (normSq D : ℂ) := by
    rw [← mul_conj]
    field_simp
  rw [h1, re_mul_ofReal]
  exact mul_pos key (normSq_pos.2 hD0)

/--
**Ruscheweyh–Sheil-Small proof of the Pólya–Schoenberg conjecture.**
If $f(z) = \sum_{n \ge 1} a_n z^n$ and $g(z) = \sum_{n \ge 1} b_n z^n$ are convex functions in the
class $S$ of normalized univalent functions on the unit disc (univalent with convex image), then
their Hadamard product $f * g = \sum_{n \ge 1} a_n b_n z^n$ is again a convex function in $S$.

Source claims: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth
Anniversary Edition (2019), arXiv:1809.07200v2, p. 119. Problem 6.9 (Schoenberg's conjecture): "If
$f(z) = \sum_{n=1}^\infty a_n z^n$ and $g(z) = \sum_{n=1}^\infty b_n z^n$ are convex, and $f$, $g$
belong to $S$, is it true that $f * g = \sum_{n=1}^\infty a_n b_n z^n$ is also a convex function in
$S$? See Pólya and Schoenberg [638]." Update 6.9: "Ruscheweyh and Sheil-Small (see [690] and [689])
have proved this result."

Source: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200v2, Problem 6.9 and Update 6.9, p. 119; St. Ruscheweyh and T.
Sheil-Small, Hadamard products of Schlicht functions and the Pólya–Schoenberg conjecture, Comment.
Math. Helv. 48 (1973), 119–135, as cited there.
-/
public theorem hadamardProductOfConvexIsConvex_holds : hadamardProductOfConvexIsConvex := by
  rintro f g ⟨⟨hf, hfi, hf0, hf1⟩, hfc⟩ ⟨⟨hg, hgi, hg0, hg1⟩, hgc⟩
  have hs := hasSupportLines_hadamardProduct hf hg (hasSupportLines_of_convex hf hfi hfc)
    (hasSupportLines_of_convex hg hgi hgc)
  obtain ⟨hd, hc⟩ := differentiableOn_and_taylorCoeff_eq_of_hasSum
    fun z hz ↦ hasSum_hadamardProduct hf hg hz
  refine ⟨⟨hd, hs.injOn, ?_, ?_⟩, hs.convex_image hd⟩
  · simpa [taylorCoeff, hf0, hg0] using hc 0
  · simpa [taylorCoeff, hf1, hg1] using hc 1

end MathlibExt.Analysis.PolyaSchoenbergConvolutionAMR22Problem6009Wanted
