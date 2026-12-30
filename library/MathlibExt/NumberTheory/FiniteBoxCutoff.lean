/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import MathlibExt.ControlTheory.Signals.SincKernel

/-!
# Compact cutoffs by finite box smoothing

## References

* B. Green, *The Prime Number Theorem*, Oxford C3.8 (Hilary 2018), Appendix A.
-/

namespace Real
open MeasureTheory Set ContinuousLinearMap
open scoped FourierTransform Convolution

private noncomputable def box (r : ℝ) (c : ℂ) : ℝ → ℂ :=
  (Icc (-r) r).indicator (fun _ => c)

/-- **Finite box-smoothed interval cutoff.**
For a list of positive radii $d_1,\ldots,d_n$, start with the height-one indicator of $[-1,1]$.
For each radius $d$ convolve with the function of height $1/(2d)$ on $[-d,d]$ and zero
outside. The empty list gives the starting indicator. Values are viewed as complex numbers.

Source: B. Green, [*The Prime Number Theorem*](https://people.maths.ox.ac.uk/greenbj/papers/primenumbers.pdf), Oxford C3.8 (Hilary 2018), Appendix A, pp. 65–66. The initial interval is given height one to preserve the plateau. -/
public noncomputable def finiteBoxCutoff : List ℝ → ℝ → ℂ
  | [] => box 1 1
  | d :: ds => box d ((2 * (d : ℂ))⁻¹) ⋆[mul ℂ ℂ] finiteBoxCutoff ds

private lemma box_int (r : ℝ) (c : ℂ) : Integrable (box r c) :=
  (integrableOn_const (s := Icc (-r) r) (by simp)).integrable_indicator measurableSet_Icc

private lemma box_fourier (r : ℝ) (hr : 0 < r) (c : ℂ) (ξ : ℝ) :
    𝓕 (box r c) ξ = c * (2*r*sinc (2*π*r*ξ) : ℝ) := by
  rw [fourier_real_eq_integral_exp_smul]
  have point (x : ℝ) : Complex.exp (↑(-2*π*x*ξ)*Complex.I) • box r c x =
      (Icc (-r) r).indicator (fun y : ℝ => c * Complex.exp (2*π*Complex.I*y*(-ξ))) x := by
    by_cases h : x ∈ Icc (-r) r
    · simp only [box,indicator_of_mem h,smul_eq_mul]; rw [mul_comm c]; congr 2; push_cast; ring
    · simp [box,h]
  simp_rw [point]
  rw [MeasureTheory.integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r), intervalIntegral.integral_const_mul]
  have h := ControlTheory.integral_cexp_band_eq_sinc (T := (2*r)⁻¹) (s := -ξ) (by positivity)
  have harg : π*(-ξ)/(2*r)⁻¹ = -(2*π*r*ξ) := by simp [div_eq_mul_inv]; ring
  have hradius : 1 / (2 * (2*r)⁻¹) = r := by field_simp
  rw [hradius,inv_inv,harg,sinc_neg] at h
  simpa only [Complex.ofReal_neg] using congrArg (c * ·) h

private lemma box_step_const (r : ℝ) (hr : 0 < r) (f : ℝ → ℂ) (x : ℝ) (a : ℂ)
    (hf : ∀ t ∈ Icc (-r) r, f (x - t) = a) :
    (box r ((2*(r : ℂ))⁻¹) ⋆[mul ℂ ℂ] f) x = a := by
  rw [convolution_mul]
  have eqv (t : ℝ) : box r ((2*(r : ℂ))⁻¹) t * f (x-t) =
      (Icc (-r) r).indicator (fun _ => (2*(r : ℂ))⁻¹*a) t := by
    by_cases ht : t ∈ Icc (-r) r
    · simp [box,ht,hf t ht]
    · simp [box,ht]
  simp_rw [eqv]; rw [MeasureTheory.integral_indicator measurableSet_Icc, setIntegral_const,
    measureReal_def, Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
  rw [Complex.real_smul]; push_cast; field_simp [hr.ne']; ring

private lemma box_ind (ds : List ℝ) (hp : ∀ r ∈ ds, 0 < r) :
    Integrable (finiteBoxCutoff ds) ∧
    (∀ x, |x| ≤ 1-ds.sum → finiteBoxCutoff ds x = 1) ∧
    (∀ x, 1+ds.sum < |x| → finiteBoxCutoff ds x = 0) ∧
    ∀ ξ, 𝓕 (finiteBoxCutoff ds) ξ = (2 * sinc (2*π*ξ) *
      (ds.map (fun r => sinc (2*π*r*ξ))).prod : ℝ) := by
  induction ds with
  | nil =>
    refine ⟨box_int ..,?_,?_,?_⟩
    · intro x h; change (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℂ)) x = 1
      apply indicator_of_mem; simpa [abs_le] using h
    · intro x h; apply indicator_of_notMem
      simpa [← abs_le] using (show ¬|x| ≤ 1 by simpa using not_le.mpr h)
    · intro ξ; simpa [finiteBoxCutoff] using box_fourier 1 zero_lt_one 1 ξ
  | cons d ds ih =>
    have hd := hp d (List.mem_cons_self ..)
    obtain ⟨integ,inside,outside,ft⟩ := ih (fun r hr => hp r (List.mem_cons_of_mem _ hr))
    refine ⟨(box_int ..).integrable_convolution (mul ℂ ℂ) integ,?_,?_,?_⟩
    · intro x hx; apply box_step_const _ hd; intro t ht; apply inside
      have ht' := abs_le.mpr ht; rw [List.sum_cons] at hx
      linarith [abs_sub x t]
    · intro x hx; apply box_step_const _ hd; intro t ht; apply outside
      have ht' := abs_le.mpr ht; rw [List.sum_cons] at hx
      have he := abs_add_le (x-t) t; rw [sub_add_cancel] at he; linarith
    · intro ξ; rw [finiteBoxCutoff,fourier_mul_convolution_eq (box_int ..) integ,
        box_fourier d hd,ft]; simp [List.prod_cons]; field_simp [hd.ne']

/-- **Plateau, support and Fourier transform of a finite box cutoff.**
Let $d_1,\ldots,d_n>0$ have sum $e<1$. Smooth the height-one indicator of $[-1,1]$ using the
normalized boxes of these radii, obtaining $F$. Then $F(x)=1$ for $|x|\le 1-e$ and $F(x)=0$
for $|x|>1+e$. In the convention $\widehat F(\xi)=\int F(x)e^{-2\pi ix\xi}\,dx$, the
transform is $2\,\mathrm{sinc}(2\pi\xi)\prod_j\mathrm{sinc}(2\pi d_j\xi)$, with
$\mathrm{sinc}(t)=\sin(t)/t$ for $t\ne0$ and $\mathrm{sinc}(0)=1$. In particular
$|\widehat F(\xi)|(2\pi|\xi|)^{n+1}\prod_j d_j\le2$ for every real frequency $\xi$.

Green assumes $e = \sum_j d_j < 1$; the statement for arbitrary positive radii $d_j$ is derived
here.

Source: B. Green,
[*The Prime Number Theorem*](https://people.maths.ox.ac.uk/greenbj/papers/primenumbers.pdf),
Oxford C3.8 (Hilary 2018), Appendix A, (A.1), Lemma A.1, pp. 65–66. The exact product and decay
coefficient here use the cycles-per-unit Fourier convention. -/
public theorem finite_box_cutoff_fourier (ds : List ℝ) (hp : ∀ d ∈ ds, 0 < d) :
    (∀ x, |x| ≤ 1 - ds.sum → finiteBoxCutoff ds x = 1) ∧
    (∀ x, 1 + ds.sum < |x| → finiteBoxCutoff ds x = 0) ∧
    ∀ ξ : ℝ, 𝓕 (finiteBoxCutoff ds) ξ = (2 * sinc (2 * π * ξ) *
      (ds.map (fun d => sinc (2 * π * d * ξ))).prod : ℝ) ∧
      ‖𝓕 (finiteBoxCutoff ds) ξ‖ * (2 * π * |ξ|) ^ (ds.length + 1) * ds.prod ≤ 2 := by
  obtain ⟨-,hi,ho,ft⟩ := box_ind ds hp
  refine ⟨hi,ho,fun ξ => ⟨ft ξ,?_⟩⟩; rw [ft,Complex.norm_real,Real.norm_eq_abs]
  have basic (x : ℝ) : |sinc x| * |x| ≤ 1 := by
    by_cases h : x = 0
    · simp [h]
    · rw [sinc_of_ne_zero h,abs_div,div_mul_cancel₀ _ (abs_ne_zero.mpr h)]; exact abs_sin_le_one _
  let c := 2*π*|ξ|
  have h₀ : |sinc (2*π*ξ)| * c ≤ 1 := by simpa [c,abs_mul,abs_of_pos pi_pos] using basic (2*π*ξ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have H : |(ds.map fun d => sinc (2*π*d*ξ)).prod| * c^ds.length * ds.prod ≤ 1 := by
    clear hi ho ft
    induction ds with
    | nil => simp
    | cons d ds ih =>
      have hd := hp d (List.mem_cons_self ..)
      have h₁ : |sinc (2*π*d*ξ)| * c * d ≤ 1 := by
        simpa [c,abs_mul,abs_of_pos pi_pos,abs_of_pos hd,mul_comm,mul_assoc,mul_left_comm] using
          basic (2*π*d*ξ)
      simp only [List.map_cons,List.prod_cons,List.length_cons,abs_mul,pow_succ]
      have ih' := ih (fun r hr => hp r (List.mem_cons_of_mem _ hr))
      calc _ = (|sinc (2*π*d*ξ)| * c*d) *
              (|(ds.map fun r => sinc (2*π*r*ξ)).prod| * c^ds.length*ds.prod) := by ring
           _ ≤ 1 := by
             have hdprod := List.prod_nonneg (fun r hr => (hp r (List.mem_cons_of_mem d hr)).le)
             simpa only [one_mul] using mul_le_mul h₁ ih' (by positivity) zero_le_one
  simp only [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),pow_succ]
  change _ * (c ^ ds.length * c) * _ ≤ _
  calc _ = 2*((|sinc (2*π*ξ)| * c)*
            (|(ds.map fun d => sinc (2*π*d*ξ)).prod| * c^ds.length*ds.prod)) := by ring
       _ ≤ 2 := by
         have hdprod := List.prod_nonneg (fun r hr => (hp r hr).le)
         have h := mul_le_mul h₀ H (by positivity) zero_le_one
         linarith only [h]

end Real
