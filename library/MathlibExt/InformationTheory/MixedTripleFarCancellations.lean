/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace InformationTheory
open Set Filter

/-- **Discarding unanimous triples can cancel its selection bias at three widely separated doses.**
Consider three populations with baseline success odds $x,1,1/x$ and weights $w,1-2w,w$, where
$0<w<1/2$. Multiply all odds by a common positive dose. Draw one population, then sample three
independent bits there. Among triples that contain both outcomes, the chance of a majority of
successes is the success probability of a single bit in that population. The mixture need not
retain its original single-bit mean. For every prescribed $T>1$ some $0<x<1/T$ makes the
retained mean strictly larger at $T$ and strictly smaller at another dose above $T$. It equals
the original mean at one, at a dose strictly above $T$, and at its reciprocal. This holds for
every allowed mixture weight, not just a tuned weight.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.24, p. 179, uses repeated Bernoulli observations.
Proved here: arbitrarily separated nonneutral cancellations under mixed-triple selection.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem mixed_triple_far_cancellations (w T : ℝ) (weight : w ∈ Ioo (0 : ℝ) (1 / 2))
    (far : 1 < T) :
    let J:=fun a b c : ℝ => w*a+(1-2*w)*b+w*c
    let H:=fun p : ℝ=>p*(1-p)
    let D:=fun x t : ℝ => let a:=x*t/(1+x*t); let b:=t/(1+t); let c:=t/(x+t)
      J (a*H a) (b*H b) (c*H c)/J (H a) (H b) (H c)-J a b c
    ∃ x∈Ioo (0:ℝ) (1/T),∃ U>T,0<D x T ∧ D x U<0 ∧
      ∃ t∈Ioo T U,D x 1=0 ∧ D x t=0 ∧ D x (1/t)=0 := by
  intro J H D; obtain ⟨wp,wu⟩:=weight; have Tp:=zero_lt_one.trans far
  let P:=fun p q : ℝ=>(p-q)^2*(1-p-q)
  let S:=fun a b c : ℝ => w*(1-2*w)*(P a b+P b c)+w^2*P a c
  let F:=fun x t : ℝ=> S (x*t/(1+x*t)) (t/(1+t)) (t/(x+t))
  have cer x t (xp : 0<x) (tp : 0<t) : ∃ d>0,D x t*d=F x t := by
    let a:=x*t/(1+x*t); let b:=t/(1+t); let c:=t/(x+t)
    have hh y (pos : 0<y) (lt : y<1) : 0<H y := mul_pos pos (sub_pos.mpr lt)
    have a1 : a<1 := (div_lt_one (by positivity)).mpr (by linarith)
    have b1 : b<1 := (div_lt_one (by positivity)).mpr (by linarith)
    have c1 : c<1 := (div_lt_one (by positivity)).mpr (by linarith)
    have ha:=hh a (by dsimp [a]; positivity) a1; have hb:=hh b (by dsimp [b]; positivity) b1
    have hc:=hh c (by dsimp [c]; positivity) c1
    have pd : 0<J (H a) (H b) (H c) := by
      dsimp only [J]
      nlinarith only [mul_pos wp ha,mul_pos wp hc,mul_pos (by linarith : 0<1-2*w) hb]
    refine ⟨_,pd,?_⟩; change (_/J (H a) (H b) (H c)-J a b c)*_=S a b c
    rw [sub_mul,div_mul_cancel₀ _ pd.ne']; dsimp only [J,H,S,P]; ring
  have init : 0<F 0 T := by
    have eq : F 0 T=w*(1-2*w)*T*(T-1)/(1+T)^3 := by dsimp only [F,S,P]; field_simp; ring
    rw [eq]
    exact div_pos (mul_pos (mul_pos (mul_pos wp (by linarith)) Tp) (sub_pos.mpr far))
      (by positivity)
  have ct : ContinuousAt (fun x=>F x T) 0 := by dsimp only [F,S,P]; fun_prop (disch := positivity)
  have ev:=ct.eventually (lt_mem_nhds init)
  obtain ⟨δ,dp,ball⟩:=Metric.eventually_nhds_iff.mp ev
  let x:=min (δ/2) (1/(2*T)); have xp : 0<x := lt_min (by positivity) (by positivity)
  have xd : x<δ := (min_le_left ..).trans_lt (by linarith)
  have xt : x<1/T := (min_le_right ..).trans_lt (by field_simp; linarith)
  have small : 0<F x T := ball (by simpa [Real.dist_eq,abs_of_pos xp] using xd)
  let U:=2/x; have ux : x*U=2 := by dsimp [U]; field_simp
  have tu : T<U := by apply (lt_div_iff₀ xp).mpr; nlinarith only [(lt_div_iff₀ Tp).mp xt]
  have U1:=far.trans tu; have big : F x U<0 := by
    let a:=x*U/(1+x*U); let b:=U/(1+U); let c:=U/(x+U)
    have x1 : x<1 := xt.trans (by rw [div_lt_one Tp]; exact far)
    have ab : a<b := by
      dsimp only [a,b]; rw [ux]; apply (div_lt_div_iff₀ (by norm_num) (by positivity)).mpr
      have : 2<U := by apply (lt_div_iff₀ xp).mpr; linarith
      linarith
    have ah : 1/2<a := by dsimp only [a]; rw [ux]; norm_num
    have bh := ah.trans ab; have bc : b<c := by
      dsimp only [b,c]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_pos (zero_lt_one.trans U1) (sub_pos.mpr x1)]
    have f u v (h : 1/2<u) (l : u<v) : P u v<0 := mul_neg_of_pos_of_neg
      (sq_pos_of_ne_zero (sub_ne_zero.mpr l.ne)) (by linarith)
    change S a b c<0; dsimp only [S]; exact add_neg (mul_neg_of_pos_of_neg
      (mul_pos wp (by linarith)) (add_neg (f _ _ ah ab) (f _ _ bh bc)))
      (mul_neg_of_pos_of_neg (sq_pos_of_pos wp) (f _ _ ah (ab.trans bc)))
  have sym t (tp : 0<t) : F x (1/t)= -F x t := by dsimp only [F,S,P]; field_simp; ring
  have cont : ContinuousOn (F x) (Icc T U) := by
    intro t ht; have tp:=Tp.trans_le ht.1; dsimp only [F,S,P]; fun_prop (disch := positivity)
  obtain ⟨t,box,z⟩:=intermediate_value_Icc' tu.le cont
    (show (0:ℝ)∈Icc (F x U) (F x T) from ⟨big.le,small.le⟩)
  have ti : t∈Ioo T U := ⟨lt_of_le_of_ne box.1 (by rintro rfl; linarith),
    lt_of_le_of_ne box.2 (by rintro rfl; linarith)⟩
  have zero s (sp : 0<s) (z : F x s=0) : D x s=0 := by
    obtain ⟨d,p,e⟩:=cer x s xp sp; exact (mul_eq_zero.mp (e.trans z)).resolve_right p.ne'
  obtain ⟨d,dd,l⟩:=cer x T xp Tp; obtain ⟨e,ee,r⟩:=cer x U xp (Tp.trans tu)
  refine ⟨x,⟨xp,xt⟩,U,tu,pos_of_mul_pos_left (l.trans_gt small) dd.le,
    neg_of_mul_neg_left (r.trans_lt big) ee.le,t,ti,zero _ zero_lt_one ?_,zero _ (Tp.trans ti.1) z,
    zero _ (one_div_pos.mpr (Tp.trans ti.1)) ?_⟩
  · have eq:=sym 1 zero_lt_one; norm_num at eq; linarith
  · rw [sym t (Tp.trans ti.1),z,neg_zero]

end InformationTheory
