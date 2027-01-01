/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.WeightedGaussianObservation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

/-- **Among scores bounded by the same cap, clipped linear scores uniquely minimize the Gaussian
second moment at their location calibration.**
For a standard Gaussian observation $X$, let $g(X)$ be $aX$ clipped to $[-M,M]$, with both
$a,M>0$. Among measurable scores bounded by $M$, centered at the null, and with calibration
$E[Xh(X)]=E[Xg(X)]$, $g$ has the least variance. Its advantage is the squared distance plus
a penalty supported on the clipped tails. Equality is equality almost surely.
The same comparison of second moments holds without centering. At fixed cap the
calibration is strictly increasing in $a$, so two slopes cannot specify
the same optimization problem.

Sources: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, Notation 11.1, p. 328, specifies the standard Gaussian density. The least second
moment of the clipped score among non-decreasing scores bounded by the same cap with the same
calibration is Hampel's optimality theorem for the normal location model, stated and proved as
Theorem 2 in the course notes *Optimally Bounding the GES (Hampel's Problem)*, University of British
Columbia, 2015, <https://www.stat.ubc.ca/~ruben/RobCourseWebsite/Slides_5_2015.pdf> (not read;
unverified). -/
theorem gaussian_clipped_score_optimum (M a : ℝ) (pM : 0 < M) (pa : 0 < a) :
    let G := gaussianReal 0 1
    let clip := fun b x : ℝ => min M (max (-M) (b*x))
    let cal := fun h : ℝ → ℝ => ∫ x,x*h x ∂G
    let V := fun h : ℝ → ℝ => ∫ x,(h x)^2 ∂G
    let bounded := fun h : ℝ → ℝ => AEStronglyMeasurable h G ∧ ∀ᵐ x ∂G,|h x|≤M
    (∫ x,clip a x ∂G)=0 ∧ (∀ b, a<b → cal (clip a)<cal (clip b)) ∧
      ∀ h,bounded h → cal h=cal (clip a) →
        V h=V (clip a)+(∫ x,(h x-clip a x)^2 ∂G)+2*(∫ x,(a*x-clip a x)*(clip a x-h x) ∂G) ∧
          V (clip a)≤V h ∧ (V h=V (clip a) ↔ h=ᵐ[G] clip a) := by
  classical
  intro G clip cal V bounded
  have cont b : Continuous (clip b) := by dsimp [clip]; fun_prop
  have cap b x : |clip b x|≤M := abs_le.mpr ⟨le_min (by linarith) (le_max_left ..),min_le_left ..⟩
  have meas b : bounded (clip b) := ⟨(cont b).aestronglyMeasurable,ae_of_all _ (cap b)⟩
  have X : Integrable (fun x : ℝ => x) G := (memLp_id_gaussianReal 2).integrable (by norm_num)
  have cross h (ok : bounded h) : Integrable (fun x => x*h x) G := by
    apply (X.abs.mul_const M).mono' (aestronglyMeasurable_id.mul ok.1)
    filter_upwards [ok.2] with x hx
    change ‖x*h x‖≤ |x| * M; rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have prod h z (ok : bounded h) (oz : bounded z) : Integrable (fun x => h x*z x) G := by
    apply (integrable_const (M*M)).mono' (ok.1.mul oz.1); filter_upwards [ok.2,oz.2] with x hx hy
    change ‖h x*z x‖≤M*M; rw [Real.norm_eq_abs,abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) pM.le
  have square (h : ℝ → ℝ) (ok : bounded h) : Integrable (fun x => (h x)^2) G := by
    simpa only [sq] using prod h h ok ok
  have ca := meas a
  let : Measure.IsOpenPosMeasure G := ⟨fun U hU ne zero =>
    (hU.measure_ne_zero volume ne) (gaussianReal_absolutelyContinuous' 0 one_ne_zero zero)⟩
  have odd x : clip a (-x)= -clip a x := by
    dsimp only [clip]; rw [mul_neg]; simp only [min_def,max_def]; split_ifs <;> linarith
  have negMap : G.map (fun x : ℝ => -x)=G := by simp [G,gaussianReal_map_neg]
  have zero : (∫ x,clip a x ∂G)=0 := by
    have eq := integral_map (μ := G) (φ := fun x : ℝ => -x) (f := clip a) (by fun_prop)
      ((cont a).aestronglyMeasurable)
    rw [negMap] at eq; simp_rw [odd,integral_neg] at eq; linarith only [eq]
  refine ⟨zero,?_,?_⟩
  · intro b lt; let f := fun x => x*(clip b x-clip a x)
    have nn x : 0≤f x := by
      by_cases pos : 0≤x
      · apply mul_nonneg pos; apply sub_nonneg.mpr; apply min_le_min_left
        apply max_le_max_left; exact mul_le_mul_of_nonneg_right lt.le pos
      · apply mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge pos); apply sub_nonpos.mpr
        apply min_le_min_left; apply max_le_max_left
        exact mul_le_mul_of_nonpos_right lt.le (le_of_not_ge pos)
    have rep x : f x=x*clip b x-x*clip a x := by dsimp only [f]; ring
    have fi : Integrable f G := ((cross _ (meas b)).sub (cross _ ca)).congr
      (ae_of_all _ fun x => (rep x).symm)
    let y := M/(2*b); have pb := pa.trans lt; have py : 0<y := div_pos pM (by positivity)
    have byM : b*y=M/2 := by dsimp [y]; field_simp
    have ay : clip a y=a*y := by
      dsimp only [clip]; have := mul_lt_mul_of_pos_right lt py; rw [byM] at this
      rw [max_eq_right (by linarith only [mul_pos pa py,pM]),
        min_eq_right (by linarith only [this,pM])]
    have by' : clip b y=b*y := by
      dsimp only [clip]; rw [byM,max_eq_right (by linarith),min_eq_right (by linarith)]
    have fy : 0<f y := by
      dsimp only [f]; rw [by',ay]; exact mul_pos py (sub_pos.mpr (mul_lt_mul_of_pos_right lt py))
    have support : 0<∫ x,f x ∂G := integral_pos_of_integrable_nonneg_ne_zero
      (continuous_id.mul ((cont b).sub (cont a))) fi nn fy.ne'
    dsimp only [cal]; apply sub_pos.mp; rw [←integral_sub (cross _ (meas b)) (cross _ ca)]
    exact (integral_congr_ae (ae_of_all _ rep)) ▸ support
  · intro h ok calibration
    let d := fun x => (h x-clip a x)^2
    let t := fun x => (a*x-clip a x)*(clip a x-h x)
    have tpos : 0≤ᵐ[G] t := by
      filter_upwards [ok.2] with x hx; obtain ⟨lo,hi⟩ := abs_le.mp hx
      dsimp only [t,clip]; rcases le_total (a*x) (-M) with l|l
      · rw [max_eq_left l,min_eq_right (by linarith)]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr l) (sub_nonpos.mpr lo)
      · rw [max_eq_right l]; rcases le_total (a*x) M with r|r
        · rw [min_eq_right r,sub_self,zero_mul]; exact le_rfl
        · rw [min_eq_left r]; exact mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr hi)
    have di : Integrable d G := by
      apply (integrable_const ((2*M)^2)).mono' ((ok.1.sub ca.1).pow 2)
      filter_upwards [ok.2] with x hx
      change ‖(h x-clip a x)^2‖≤(2*M)^2
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have le := (abs_sub (h x) (clip a x)).trans (add_le_add hx (cap a x))
      simpa only [two_mul,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) le 2
    have ti : Integrable t G := by
      have e := (((cross _ ca).sub (cross _ ok)).const_mul a).sub
        ((prod _ _ ca ca).sub (prod _ _ ca ok))
      apply e.congr; filter_upwards with x; dsimp [t]; ring
    have point x : (h x)^2=(clip a x)^2+d x+2*t x+2*a*(x*h x-x*clip a x) := by dsimp [d,t]; ring
    have eq : V h=V (clip a)+(∫ x,d x ∂G)+2*(∫ x,t x ∂G) := by
      dsimp only [V]; conv_lhs => arg 2; ext x; rw [point]
      have s1 : Integrable (fun x => (clip a x)^2+d x) G := (square _ ca).add di
      have s2 : Integrable (fun x => (clip a x)^2+d x+2*t x) G := s1.add (ti.const_mul 2)
      have dx : Integrable (fun x => x*h x-x*clip a x) G := (cross _ ok).sub (cross _ ca)
      rw [integral_add s2 (dx.const_mul (2*a)),integral_add s1 (ti.const_mul 2),
        integral_add (square _ ca) di,integral_const_mul,integral_const_mul,
        integral_sub (cross _ ok) (cross _ ca)]
      change _+2*a*(cal h-cal (clip a))=_; rw [calibration]; ring
    have nnD := integral_nonneg (μ := G) (fun x => sq_nonneg (h x-clip a x))
    have nnT := integral_nonneg_of_ae tpos
    refine ⟨eq,by linarith only [eq,nnD,nnT],⟨?_,?_⟩⟩
    · intro equal; have e : (∫ x,d x ∂G)=0 := by linarith only [eq,nnD,nnT,equal]
      have zeroAE := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun x => sq_nonneg (h x-clip a x)) di).mp e
      filter_upwards [zeroAE] with x hx; change (h x-clip a x)^2=0 at hx; nlinarith only [hx]
    · intro same; exact integral_congr_ae (same.mono fun x e => congrArg (·^2) e)

end MathlibExt.Probability
