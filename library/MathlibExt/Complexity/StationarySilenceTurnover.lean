/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set Filter Topology

/-- **Stationary turnover and one silent-window probability determine both rates.**
Observe an alternating two-state continuous-time chain in stationarity. Write $h>0$
for the mean number of switches per time unit. Over a fixed duration $t>0$, the chance
of no switch ranges from $\exp(-ht)$ inclusive to $\exp(-ht/2)$ exclusive. Every value
in the range uniquely fixes the stationary mass imbalance and thus the two rates
$h/(1+v)$ and $h/(1-v)$ up to swapping the states.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, uses a full-support finite probability law. The
two-state holding-time inversion and attainable no-switch range are proved here. -/
theorem stationary_silence_turnover (h t : ℝ) (ph : 0 < h) (pt : 0 < t) :
    let g := fun x : ℝ => x*exp (-(h*t)/x)
    let F := fun v : ℝ => (g (1+v)+g (1-v))/2
    StrictMonoOn F (Icc 0 1) ∧ ∀ s : ℝ,(∃! v,v∈Ico (0:ℝ) 1 ∧ F v=s) ↔
      s∈Ico (exp (-(h*t))) (exp (-(h*t)/2)) := by
  intro g F; let c := h*t; have pc : 0<c := mul_pos ph pt
  let G := fun x : ℝ => exp (-c/x)*(1+c/x)
  have ed (x : ℝ) (px : 0<x) : HasDerivAt (fun z : ℝ => exp (-c/z)) (exp (-c/x)*(c/x^2)) x := by
    convert ((hasDerivAt_const x (-c)).div (hasDerivAt_id x) px.ne').exp using 1 <;> dsimp; ring
  have der x (px : 0<x) : HasDerivAt g (G x) x := by
    apply ((hasDerivAt_id x).mul (ed x px)).congr_deriv; dsimp only [G,id_eq]; field_simp
  have inc : StrictMonoOn G (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    · intro x hx; have nz := ne_of_gt hx; dsimp only [G]; fun_prop (disch := assumption)
    · intro x hx; rw [interior_Ioi] at hx; have px : 0<x := hx
      have r := (ed x px).mul (((hasDerivAt_const x c).div (hasDerivAt_id x) px.ne').const_add 1)
      have val : deriv G x=exp (-c/x)*(c^2/x^3) := by
        rw [show deriv G x=_ from r.deriv]; dsimp only [id_eq,Pi.div_apply]
        field_simp [px.ne']; ring
      rw [val]; positivity
  have contG : ContinuousOn g (Ici 0) := by
    intro x hx; by_cases eq : x=0
    · subst x; change Tendsto (fun x : ℝ => x*exp (-c/x)) (𝓝[Ici 0] 0) (𝓝 (0*exp (-c/0)))
      simp only [zero_mul]; apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      · filter_upwards [self_mem_nhdsWithin] with x hx using mul_nonneg hx (exp_pos _).le
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have e : exp (-c/x)≤1 := exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pc.le) hx)
        change x*exp (-c/x)≤x; simpa only [mul_one] using mul_le_mul_of_nonneg_left e hx
    · exact (der x (lt_of_le_of_ne hx (Ne.symm eq))).continuousAt.continuousWithinAt
  have cont : ContinuousOn F (Icc 0 1) := by
    apply ContinuousOn.div_const; apply ContinuousOn.add
    · apply contG.comp (by fun_prop : ContinuousOn (fun x : ℝ => 1+x) (Icc 0 1))
      intro x hx; change 0≤1+x; linarith only [hx.1]
    · apply contG.comp (by fun_prop : ContinuousOn (fun x : ℝ => 1-x) (Icc 0 1))
      intro x hx; exact sub_nonneg.mpr hx.2
  have mono : StrictMonoOn F (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) cont; intro x hx; rw [interior_Icc] at hx
    have l : 0<1-x := sub_pos.mpr hx.2; have r : 0<1+x := by linarith only [hx.1]
    have cross := inc l r (show 1-x<1+x by linarith only [hx.1])
    have a := (der _ r).comp x ((hasDerivAt_id x).const_add 1)
    have b := (der _ l).comp x ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x))
    rw [show deriv F x=_ from ((a.add b).div_const 2).deriv]; linarith only [cross]
  have low : F 0=exp (-c) := by dsimp [F,g,c]; simp
  have high : F 1=exp (-c/2) := by dsimp [F,g,c]; norm_num
  refine ⟨mono,fun s => ⟨?_,?_⟩⟩
  · rintro ⟨x,⟨hx,e⟩,_⟩; change s∈Ico (exp (-c)) (exp (-c/2)); rw [←e,←low,←high]
    exact ⟨mono.monotoneOn ⟨le_rfl,by norm_num⟩ ⟨hx.1,hx.2.le⟩ hx.1,
      mono ⟨hx.1,hx.2.le⟩ ⟨by norm_num,le_rfl⟩ hx.2⟩
  · intro hs; obtain ⟨x,hx,e⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1) cont
      (show s∈Icc (F 0) (F 1) from ⟨low ▸ hs.1,high ▸ hs.2.le⟩)
    have upper := lt_of_le_of_ne hx.2 (by rintro rfl; linarith only [e,high,hs.2])
    exact ⟨x,⟨⟨hx.1,upper⟩,e⟩,fun y hy => mono.injOn ⟨hy.1.1,hy.1.2.le⟩ hx (hy.2.trans e.symm)⟩

end MathlibExt.Probability
