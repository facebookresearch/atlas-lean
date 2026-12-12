/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set Real

/-- **Two unanimous rates yield exactly two heterogeneous one-exception Bernoulli panels.**
A labelled site has bias $y$, and $n+2$ ordinary sites share bias $x$. All $n+3$ sites are
mutually independent.
Parameterize the all-success probability as $a^{n+3}$ with $0<a<1$. For a positive
all-failure target $b$, unequal interior biases fit precisely if $b<(1-a)^{n+3}$.
In that case the exceptional bias is above the ordinary bias in exactly one fit and
below it in exactly one fit. The success product fixes $y$ once $x$ is known.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, specifies independent binary coordinates with
individual biases. Counting the heterogeneous fits of a panel with one exceptional bias and at
least two ordinary sites is proved here. -/
theorem exceptional_bit_panel_fits (n : ℕ) (a b : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) (pb : 0 < b) :
    let k := n+2; let A := a^(k+1); let Y := fun x : ℝ => A/x^k
    let fit := fun x : ℝ => x∈Ioo (0:ℝ) 1 ∧ Y x∈Ioo (0:ℝ) 1 ∧
      x≠Y x ∧ (1-x)^k*(1-Y x)=b
    ((∃ x,fit x) ↔ b<(1-a)^(k+1)) ∧ (b<(1-a)^(k+1) →
      (∃! x,fit x ∧ x<Y x) ∧ (∃! x,fit x ∧ Y x<x)) := by
  intro k A Y fit
  have pk : 0<k := by dsimp only [k]; omega
  have pA : 0<A := pow_pos ha.1 _
  let L := A^((k:ℝ)⁻¹); have pL : 0<L := rpow_pos_of_pos pA _
  have lp : L^k=A := rpow_inv_natCast_pow pA.le pk.ne'
  have la : L<a := by
    by_contra! h; have ge := pow_le_pow_left₀ ha.1.le h k; rw [lp] at ge
    change a^k≤a^(k+1) at ge; rw [pow_succ] at ge
    exact (mul_lt_of_lt_one_right (pow_pos ha.1 k) ha.2).not_ge ge
  let F := fun x : ℝ => (1-x)^k*(1-Y x)
  have cont : ContinuousOn F (Icc L 1) := by
    intro x hx; apply ContinuousAt.continuousWithinAt; have px := pL.trans_le hx.1
    dsimp only [F,Y]; fun_prop (disch := positivity)
  have fl : F L=0 := by dsimp only [F,Y]; rw [lp,div_self pA.ne']; ring
  have fr : F 1=0 := by simp [F,pk.ne']
  have fa : F a=(1-a)^(k+1) := by
    have y : Y a=a := (div_eq_iff (pow_pos ha.1 k).ne').mpr (by
      dsimp only [A]; rw [pow_succ,mul_comm])
    dsimp only [F]; rw [y,pow_succ (1-a) k]
  have df x (px : 0<x) : deriv F x=
      (k:ℝ)*(1-x)^(n+1)*(A-x^(k+1))/x^(k+1) := by
    have h := ((((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).pow k).mul
      ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_const x A).div ((hasDerivAt_id x).pow k)
        (pow_ne_zero k px.ne')))).deriv
    change deriv (fun x : ℝ => (1-x)^k*(1-A/x^k)) x=_
    convert h using 1
    · rfl
    · dsimp only [id_eq,Pi.sub_apply,Pi.div_apply,Pi.mul_apply,Pi.pow_apply,zero_sub,one_mul,
        mul_one,zero_mul,sub_zero]
      rw [show k-1=n+1 by dsimp only [k]; omega]
      field_simp [px.ne']; dsimp only [k]; ring
  have mono : StrictMonoOn F (Icc L a) := strictMonoOn_of_deriv_pos (convex_Icc ..)
    (cont.mono (Icc_subset_Icc_right ha.2.le)) (by
      intro x hx; rw [interior_Icc] at hx; have px := pL.trans hx.1; rw [df x px]
      have z : x^(k+1)<A := pow_lt_pow_left₀ hx.2 px.le (by omega)
      have v := sub_pos.mpr (hx.2.trans ha.2); exact div_pos (mul_pos
        (mul_pos (by exact_mod_cast pk) (pow_pos v _)) (sub_pos.mpr z)) (pow_pos px _))
  have anti : StrictAntiOn F (Icc a 1) := strictAntiOn_of_deriv_neg (convex_Icc ..)
    (cont.mono (Icc_subset_Icc_left la.le)) (by
      intro x hx; rw [interior_Icc] at hx; have px := ha.1.trans hx.1; rw [df x px]
      have z : A<x^(k+1) := pow_lt_pow_left₀ hx.1 ha.1.le (by omega)
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
        (mul_pos (by exact_mod_cast pk) (pow_pos (sub_pos.mpr hx.2) _)) (sub_neg.mpr z))
        (pow_pos px _))
  have left x (px : 0<x) : x<Y x ↔ x<a := by
    rw [show Y x=A/x^k by rfl,lt_div_iff₀ (pow_pos px _),mul_comm,←pow_succ]
    exact pow_lt_pow_iff_left₀ px.le ha.1.le (by omega)
  have right x (px : 0<x) : Y x<x ↔ a<x := by
    rw [show Y x=A/x^k by rfl,div_lt_iff₀ (pow_pos px _),mul_comm,←pow_succ]
    exact pow_lt_pow_iff_left₀ ha.1.le px.le (by omega)
  have interior x (px : 0<x) : Y x<1 ↔ L<x := by
    rw [show Y x=A/x^k by rfl,div_lt_one (pow_pos px _),←lp]
    exact pow_lt_pow_iff_left₀ pL.le px.le pk.ne'
  have iffF x : fit x ↔ x∈Ioo L 1 ∧ x≠a ∧ F x=b := by
    constructor
    · rintro ⟨bx,by',ne,e⟩; refine ⟨⟨(interior x bx.1).mp by'.2,bx.2⟩,?_,e⟩
      rcases lt_or_gt_of_ne ne with l|r
      · exact ((left x bx.1).mp l).ne
      · exact ((right x bx.1).mp r).ne'
    · rintro ⟨bx,ne,e⟩; have px := pL.trans bx.1
      refine ⟨⟨px,bx.2⟩,⟨div_pos pA (pow_pos px _),(interior x px).mpr bx.1⟩,?_,e⟩
      rcases lt_or_gt_of_ne ne with l|r
      · exact ((left x px).mpr l).ne
      · exact ((right x px).mpr r).ne'
  have both (low : b<(1-a)^(k+1)) :
      (∃! x,fit x ∧ x<Y x) ∧ (∃! x,fit x ∧ Y x<x) := by
    obtain ⟨u,hu,eu⟩ := intermediate_value_Icc la.le (f := F)
      (cont.mono (Icc_subset_Icc_right ha.2.le))
      (show b∈Icc (F L) (F a) by rw [fl,fa]; exact ⟨pb.le,low.le⟩)
    obtain ⟨v,hv,ev⟩ := intermediate_value_Icc' ha.2.le (f := F)
      (cont.mono (Icc_subset_Icc_left la.le))
      (show b∈Icc (F 1) (F a) by rw [fr,fa]; exact ⟨pb.le,low.le⟩)
    have lu := hu.1.lt_of_ne (by rintro rfl; linarith only [fl,eu,pb]); have ua := hu.2.lt_of_ne
      (by rintro rfl; linarith only [fa,eu,low])
    have av := hv.1.lt_of_ne (by rintro rfl; linarith only [fa,ev,low])
    have vr := hv.2.lt_of_ne (by rintro rfl; linarith only [fr,ev,pb])
    constructor
    · refine ⟨u,⟨(iffF u).mpr ⟨⟨lu,ua.trans ha.2⟩,ua.ne,eu⟩,(left u (pL.trans lu)).mpr ua⟩,?_⟩
      rintro x ⟨fitX,small⟩; obtain ⟨bx,_,ex⟩ := (iffF x).mp fitX
      exact mono.injOn ⟨bx.1.le,((left x (pL.trans bx.1)).mp small).le⟩ hu (ex.trans eu.symm)
    · refine ⟨v,⟨(iffF v).mpr ⟨⟨la.trans av,vr⟩,av.ne',ev⟩,(right v (ha.1.trans av)).mpr av⟩,?_⟩
      rintro x ⟨fitX,large⟩; obtain ⟨bx,_,ex⟩ := (iffF x).mp fitX
      exact anti.injOn ⟨((right x (pL.trans bx.1)).mp large).le,bx.2.le⟩ hv (ex.trans ev.symm)
  refine ⟨⟨?_,fun low => by obtain ⟨u,hu,_⟩ := (both low).1; exact ⟨u,hu.1⟩⟩,both⟩
  rintro ⟨x,h⟩; obtain ⟨bx,ne,ex⟩ := (iffF x).mp h; rw [←fa,←ex]
  rcases lt_or_gt_of_ne ne with l|r
  · exact mono ⟨bx.1.le,l.le⟩ ⟨la.le,le_rfl⟩ l
  · exact anti ⟨le_rfl,ha.2.le⟩ ⟨r.le,bx.2.le⟩ r

end MathlibExt.Probability
