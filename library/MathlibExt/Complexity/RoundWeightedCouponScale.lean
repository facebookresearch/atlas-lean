/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open MeasureTheory Set intervalIntegral
open scoped BigOperators

/-- **One pair of round-weighted representatives calibrates an incidence-weighted coupon survey.**
Include labels independently: the distinguished pair has probabilities $sa,sb$ with
$0<b<a$, and other labels have probabilities $s q_i$ with $q_i≥0$. Weighting rounds by
their number of active labels and picking a uniform active label gives relative weights
$a,b$ and $q_i$ respectively. Instead count each
nonempty round once. Draw fresh iid continuous uniform priorities on $[0,1]$ independently
of inclusion; the lowest included priority wins. Write $H(t)=\prod_i(1-q_i t)$ over the
other labels and $N(c,s)=\int_0^s(1-ct)H(t)\,dt$. At priority $u$ the winning density for
$a$ is $sa(1-sbu)H(su)$, since each rival must be absent or have a higher priority.
Substituting $t=su$ gives winning mass $aN(b,s)$, and similarly $bN(a,s)$ for $b$.
Divide the winner odds by $a/b$. The result exceeds one and increases strictly with $s$.
On any specified closed range $[L,U]$ with $0<L\le U$, $Ua\le1$, and $Uq_i\le1$ for all
other labels, its possible readings are exactly the closed interval between the two endpoint
values, each attained at only one scale. Those other weights may also be zero. No silence
frequency or singleton count is needed. The displayed integrals use the uniform priorities
with scale absorbed into the integration variable.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite product sampling.
The round-weighted representative comparison is derived here. -/
theorem round_weighted_coupon_scale {I : Type*} [Fintype I] (q : I → ℝ) (a b L U : ℝ)
    (pb : 0 < b) (ba : b < a) (pl : 0 < L) (lu : L ≤ U) (bound : U * a ≤ 1)
    (cap : ∀ i, 0 ≤ q i ∧ U * q i ≤ 1) :
    let H := fun t : ℝ => ∏ i,(1-q i*t)
    let N := fun (c s : ℝ) => ∫ t in (0:ℝ)..s,(1-c*t)*H t
    let odds := fun s => N b s/N a s
    (∀ s∈Icc L U,1<odds s) ∧ StrictMonoOn odds (Icc L U) ∧
      ∀ y : ℝ,(∃! s,s∈Icc L U ∧ odds s=y) ↔ y∈Icc (odds L) (odds U) := by
  classical
  intro H N odds; let pa := pb.trans ba; have pu := pl.trans_le lu
  have cont : Continuous H := by dsimp only [H]; fun_prop
  have sig z (hz : z∈Icc (0:ℝ) U) : 0≤H z := Finset.prod_nonneg (fun i _ => by
    have e := mul_le_mul_of_nonneg_left hz.2 (cap i).1; nlinarith only [e,(cap i).2])
  have hz : H 0=1 := by simp [H]
  have cN c : Continuous (N c) := intervalIntegral.continuous_primitive
    (fun l u => (show Continuous (fun t => (1-c*t)*H t) by fun_prop).intervalIntegrable l u) 0
  have dN c x : HasDerivAt (N c) ((1-c*x)*H x) x :=
    (show Continuous (fun t => (1-c*t)*H t) by fun_prop).integral_hasStrictDerivAt 0 x |>.hasDerivAt
  have nonzero s (hs : s∈Icc L U) : 0<N a s := by
    apply intervalIntegral.integral_pos (pl.trans_le hs.1) (by fun_prop)
    · intro z h; apply mul_nonneg _ (sig z ⟨h.1.le,h.2.trans hs.2⟩)
      nlinarith only [mul_le_mul_of_nonneg_left (h.2.trans hs.2) pa.le,bound]
    · refine ⟨0,⟨le_rfl,(pl.trans_le hs.1).le⟩,?_⟩; simp [hz]
  have co : ContinuousOn odds (Icc L U) := (cN b).continuousOn.div (cN a).continuousOn
    fun x hx => (nonzero x hx).ne'
  have inc : StrictMonoOn odds (Icc L U) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc L U) co
    rw [interior_Icc]; intro x hx
    have xx := pl.trans hx.1
    have base : 0<H x := Finset.prod_pos (fun i _ => by
      by_cases e : q i=0
      · simp [e]
      · have l := mul_lt_mul_of_pos_right hx.2 (lt_of_le_of_ne (cap i).1 (Ne.symm e))
        nlinarith only [l,(cap i).2])
    have integ : 0<∫ t in (0:ℝ)..x,((1-b*x)*((1-a*t)*H t)-(1-a*x)*((1-b*t)*H t)) := by
      apply intervalIntegral.integral_pos xx (by fun_prop)
      · intro z h; have id : (1-b*x)*((1-a*z)*H z)-(1-a*x)*((1-b*z)*H z)=
            (a-b)*(x-z)*H z := by ring
        rw [id]; exact mul_nonneg (mul_nonneg (sub_nonneg.mpr ba.le) (sub_nonneg.mpr h.2))
          (sig z ⟨h.1.le,h.2.trans hx.2.le⟩)
      · refine ⟨0,⟨le_rfl,xx.le⟩,?_⟩; rw [hz]; nlinarith only [mul_pos (sub_pos.mpr ba) xx]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at integ
    have den := nonzero x ⟨hx.1.le,hx.2.le⟩
    rw [show deriv odds x=_ from ((dN b x).div (dN a x) den.ne').deriv]
    apply div_pos _ (sq_pos_of_pos den); dsimp only [N] at *
    nlinarith only [mul_pos base integ]
  have above s (hs : s∈Icc L U) : 1<odds s := by
    apply (one_lt_div (nonzero s hs)).mpr
    have ps := pl.trans_le hs.1
    let m := s/2; have m0 : 0<m := half_pos ps; have ms : m<s := half_lt_self ps
    have hm : 0<H m := Finset.prod_pos (fun i _ => by
      by_cases e : q i=0
      · simp [e]
      · nlinarith only [(cap i).2,mul_lt_mul_of_pos_right (ms.trans_le hs.2)
          (lt_of_le_of_ne (cap i).1 (Ne.symm e))])
    have id z : (1-b*z)*H z-(1-a*z)*H z=(a-b)*z*H z := by ring
    have positive : 0<∫ z in (0:ℝ)..s,((1-b*z)*H z-(1-a*z)*H z) := by
      apply intervalIntegral.integral_pos ps (by fun_prop)
      · intro z hz; rw [id]; exact mul_nonneg (mul_nonneg (sub_pos.mpr ba).le hz.1.le)
          (sig z ⟨hz.1.le,hz.2.trans hs.2⟩)
      · exact ⟨m,⟨m0.le,ms.le⟩,by rw [id]; exact mul_pos (mul_pos (sub_pos.mpr ba) m0) hm⟩
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)] at positive; exact sub_pos.mp positive
  refine ⟨above,inc,?_⟩; intro y; constructor
  · rintro ⟨s,⟨h,rfl⟩,_⟩
    exact ⟨inc.monotoneOn ⟨le_rfl,lu⟩ h h.1,inc.monotoneOn h ⟨lu,le_rfl⟩ h.2⟩
  · intro hy; obtain ⟨s,hs,ey⟩ := intermediate_value_Icc lu co hy
    exact ⟨s,⟨hs,ey⟩,fun u hu => inc.injOn hu.1 hs (hu.2.trans ey.symm)⟩

end MathlibExt.Probability
