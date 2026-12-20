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
open Set

/-- **Optimal threshold spacing for two explicit cost expressions.**
Let $0<h<1$. For $0<m<1$ and $0\le d\le\min(m,1-m)$ put $v=m(1-m)$ and
$B(m,d)=((m-d)^3+(2d)^3+(1-m-d)^3)/12$, and consider the two costs
$hB(m,d)+(1-h)\bigl(1/12-(v-d^2)/4\bigr)$ (the named convention) and
$hB(m,d)+(1-h)\bigl(1/12-(v-d^2)^2/(4v)\bigr)$ (the anonymous convention).
The named cost has the unique minimizer $m=1/2$, $d=k$ for some $0<k<1/6$, and the anonymous
cost has the unique minimizer $m=1/2$, $d=u$ with $k/2<u<k$. The two half-spacings solve
respectively $-h/8+k/2+3hk^2/2=0$ and $-h/8+u/2+3hu^2/2+(1-h)(u/2-4u^3)=0$.

Read as a reporting model, the two costs are the squared-loss risks of reconstructing a
uniform point of the unit interval at its conditional mean from comparisons with the
thresholds $m-d,m+d$: independently of the point, both readings arrive with probability $h$,
and otherwise one uniformly chosen reading arrives, naming its comparator or not. The theorem
proves the statements about the displayed costs, not this model.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §24.1, p. 477, introduces scalar quantization.
Proved here: the minimizers of the two displayed costs.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem anonymous_threshold_spacing_contraction (h : ℝ) (mix : h ∈ Ioo (0 : ℝ) 1) :
    let both:=fun m d : ℝ=>((m-d)^3+(2*d)^3+(1-m-d)^3)/12
    let cost:=fun (tag : Bool) (m d : ℝ)=>let v:=m*(1-m)
      h*both m d+(1-h)*(1/12-if tag then (v-d^2)/4 else (v-d^2)^2/(4*v))
    let slope:=fun d : ℝ=> -h/8+d/2+3*h*d^2/2
    ∃ k∈Ioo (0:ℝ) (1/6),∃ u∈Ioo (k/2) k,slope k=0 ∧ slope u+(1-h)*(u/2-4*u^3)=0 ∧
      ∀ m∈Ioo (0:ℝ) 1,∀ d∈Icc (0:ℝ) (min m (1-m)),∀ tag : Bool,
        let opt:=if tag then k else u
        cost tag (1/2) opt≤cost tag m d ∧
          (cost tag m d=cost tag (1/2) opt ↔ m=1/2 ∧ d=opt) := by
  intro both cost slope; obtain ⟨hp,hu⟩:=mix
  let anon:=fun d=>slope d+(1-h)*(d/2-4*d^3)
  have root (f : ℝ → ℝ) (a b : ℝ) (ab : a≤b) (co : Continuous f) (lo : f a<0) (hi : 0<f b) :
      ∃ x∈Ioo a b,f x=0 := by
    obtain ⟨x,hx,z⟩:=intermediate_value_Icc ab co.continuousOn
      (show (0:ℝ)∈Icc (f a) (f b) from ⟨lo.le,hi.le⟩)
    exact ⟨x,⟨lt_of_le_of_ne hx.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hx.2 (by rintro rfl; linarith)⟩,z⟩
  obtain ⟨k,kb,sk⟩:=root slope 0 (1/6) (by norm_num) (by dsimp only [slope]; fun_prop)
    (by dsimp only [slope]; linarith) (by dsimp only [slope]; linarith)
  have low : anon (k/2)<0 := by
    dsimp only [anon,slope]; dsimp only [slope] at sk
    nlinarith only [sk,mul_pos hp kb.1,mul_nonneg hp.le (sq_nonneg k),
      mul_nonneg (sub_nonneg.mpr hu.le) (pow_nonneg kb.1.le 3)]
  have high : 0<anon k := by
    dsimp only [anon]; rw [sk,zero_add]; apply mul_pos (sub_pos.mpr hu)
    have cap:=sq_lt_sq' (by linarith [kb.1] : -(1/6:ℝ)<k) kb.2
    nlinarith only [mul_pos kb.1 (show 0<1/2-4*k^2 by nlinarith only [cap])]
  obtain ⟨u,ub,su⟩:=root anon (k/2) k (by linarith [kb.1])
    (by dsimp only [anon,slope]; fun_prop) low high
  refine ⟨k,kb,u,ub,sk,su,?_⟩
  intro m hm d hd tag opt
  have dm:=hd.2.trans (min_le_left ..); have dr:=hd.2.trans (min_le_right ..)
  have dh : d≤1/2 := by linarith
  let V:=m*(1-m); have vp : 0<V := mul_pos hm.1 (sub_pos.mpr hm.2)
  have vg : 0≤1/4-V := by dsimp only [V]; nlinarith only [sq_nonneg (m-1/2)]
  have vv : d^2≤V := by dsimp only [V]; nlinarith only [mul_le_mul dm dr hd.1 hm.1.le]
  have dt:=sq_le_sq' (by linarith [hd.1] : -(1/2:ℝ)≤d) dh
  have coef : 0≤1/4-d^4/V := by
    apply sub_nonneg.mpr; rw [div_le_iff₀ vp]
    nlinarith only [vv,mul_nonneg (sq_nonneg d) (show 0≤1/4-d^2 by nlinarith only [dt])]
  have cGap : both m d-both (1/2) d=(1/4-V)*(1-2*d)/4 := by dsimp only [both,V]; ring
  have mid : cost tag (1/2) d≤cost tag m d ∧ (cost tag m d=cost tag (1/2) d → m=1/2) := by
    have val : cost tag m d-cost tag (1/2) d=(1/4-V)*
        (h*(1-2*d)/4+(1-h)*(if tag then 1/4 else 1/4-d^4/V)) := by
      have vm : m*(1-m)=V := rfl
      have vh : (1/2:ℝ)*(1-1/2)=1/4 := by norm_num
      cases tag <;> simp only [cost,vm,vh,Bool.false_eq_true,ite_false,ite_true]
      all_goals rw [show both m d=both (1/2) d+(1/4-V)*(1-2*d)/4 by linarith only [cGap]]
      all_goals field_simp [vp.ne']; ring
    have nn : 0≤(if tag then (1/4:ℝ) else 1/4-d^4/V) := by
      cases tag
      · exact coef
      · norm_num
    have cpos : 0≤h*(1-2*d)/4+(1-h)*(if tag then (1/4:ℝ) else 1/4-d^4/V) := by
      have a:=mul_nonneg hp.le (show 0≤1-2*d by linarith)
      linarith only [a,mul_nonneg (sub_nonneg.mpr hu.le) nn]
    refine ⟨by linarith only [val,mul_nonneg vg cpos],?_⟩
    intro eq; by_contra ne
    have s : 0<1/4-V := by dsimp only [V]; nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    have small : d<1/2 := lt_of_le_of_ne dh (by rintro rfl; apply ne; linarith)
    have g:=mul_pos hp (show 0<1-2*d by linarith)
    have pos : 0<h*(1-2*d)/4+(1-h)*(if tag then (1/4:ℝ) else 1/4-d^4/V) := by
      linarith only [g,mul_nonneg (sub_nonneg.mpr hu.le) nn]
    linarith only [eq,val,mul_pos s pos]
  let K:=fun d : ℝ=>1/48-h*d/8+d^2/4+h*d^3/2
  have atCenter (x : ℝ) : cost tag (1/2) x=K x+(if tag then 0 else (1-h)*(x^2/4-x^4)) := by
    cases tag <;> simp [cost,both,K] <;> ring
  have ss : slope opt+(if tag then 0 else (1-h)*(opt/2-4*opt^3))=0 := by
    cases tag <;> simp only [opt,Bool.false_eq_true,ite_false,ite_true,add_zero] <;> assumption
  have ob : 0<opt ∧ opt<1/6 := by
    cases tag
    · change 0<u ∧ u<1/6; constructor <;> linarith [ub.1,ub.2,kb.1,kb.2]
    · exact kb
  let A:=(1/4:ℝ)+h*(d+2*opt)/2
  let B:=1/4-(d^2+2*d*opt+3*opt^2)
  have rem : cost tag (1/2) d-cost tag (1/2) opt=
      (d-opt)^2*(A+(if tag then 0 else (1-h)*B)) := by
    rw [atCenter,atCenter]; dsimp only [K,A,B]; dsimp only [slope] at ss
    cases tag <;> simp only [Bool.false_eq_true,ite_false,ite_true,add_zero] at ss ⊢ <;>
      linear_combination (d-opt)*ss
  have a0 : 1/4≤A := by
    dsimp only [A]; nlinarith only [mul_nonneg hp.le (by linarith [ob.1,hd.1] : 0≤d+2*opt)]
  have b0 : -(1/4:ℝ)≤B := by
    dsimp only [B]; have cap:=sq_le_sq' (by linarith [ob.1] : -(1/6:ℝ)≤opt) ob.2.le
    nlinarith only [dt,cap,mul_le_mul dh ob.2.le ob.1.le (by norm_num : (0:ℝ)≤1/2)]
  have coefpos : 0<A+(if tag then 0 else (1-h)*B) := by
    cases tag <;> simp only [Bool.false_eq_true,ite_false,ite_true,add_zero]
    · nlinarith only [a0,b0,hp,mul_nonneg (sub_nonneg.mpr hu.le) (by linarith : 0≤B+1/4)]
    · linarith
  have le : cost tag (1/2) opt≤cost tag (1/2) d := by
    linarith only [rem,mul_nonneg (sq_nonneg (d-opt)) coefpos.le]
  refine ⟨le.trans mid.1,?_⟩; constructor
  · intro eq; have cent:=le_antisymm (eq.trans_le le) mid.1
    refine ⟨mid.2 cent,?_⟩; by_contra ne
    linarith only [eq,cent,rem,mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) coefpos]
  · rintro ⟨rfl,rfl⟩; rfl

end InformationTheory
