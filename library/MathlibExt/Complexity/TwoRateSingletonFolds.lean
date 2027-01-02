/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Two-rate singleton exposure has a sharp three-stationary-window regime.**
For $x\ge 0$, let a report have a Poisson count of mean $x$ or $hx$ conditional on slow or
fast type, respectively, with fixed fast-to-slow odds $g>0$. Its singleton probability is
proportional to the sum of $x\exp(-x)$ and $g h x\exp(-hx)$.
For rate ratio $h>3+2\sqrt2$, two explicit exposures delimit three disjoint windows.
Each window contains exactly one stationary exposure precisely for an open interval of prior
odds. Its two endpoints are the values of the critical-odds curve at the delimiters.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes expectations under a finite
probability law. The two-type exposure bifurcation is proved here. -/
theorem two_rate_singleton_folds (h : ℝ) (fast : 3 + 2 * sqrt 2 < h) :
    let D := sqrt ((h-1)^2-4*h); let l := (h+1-D)/(2*h); let u := (h+1+D)/(2*h)
    let R := fun x : ℝ => exp ((h-1)*x)*(1-x)/(h*(h*x-1))
    let F := fun (g x : ℝ) => x*exp (-x)+g*h*x*exp (-h*x)
    1/h<l ∧ l<u ∧ u<1 ∧ R l<R u ∧ ∀ g>0,
      ((∃! x,x∈Ioo (1/h) l ∧ deriv (F g) x=0) ∧ (∃! x,x∈Ioo l u ∧ deriv (F g) x=0) ∧
        (∃! x,x∈Ioo u 1 ∧ deriv (F g) x=0)) ↔ R l<g ∧ g<R u := by
  intro D l u R F; have ht := sqrt_pos.mpr (by norm_num : (0:ℝ)<2)
  have ph : 1<h := by linarith only [ht,fast]
  have hp := zero_lt_one.trans ph
  have sq := sq_sqrt (by norm_num : (0:ℝ)≤2)
  have disc : 0<(h-1)^2-4*h := by
    nlinarith only [sq,mul_pos (sub_pos.mpr fast) (show 0<h-3+2*sqrt 2 by linarith only [fast,ht])]
  have pD : 0<D := sqrt_pos.mpr disc; have DD : D^2=(h-1)^2-4*h := sq_sqrt disc.le
  have small : D<h-1 := by
    by_contra! no; have good : 0≤D+(h-1) := by linarith only [ph,pD]
    nlinarith only [DD,hp,mul_nonneg (sub_nonneg.mpr no) good]
  have den : 0<2*h := by positivity
  have hl : 1/h<l := by
    apply (div_lt_div_iff₀ hp den).mpr; nlinarith only [mul_pos hp (sub_pos.mpr small)]
  have lu : l<u := (div_lt_div_iff_of_pos_right den).mpr (by linarith only [pD])
  have uh : u<1 := (div_lt_one den).mpr (by linarith only [small])
  have near x (hx : 1/h<x) : 0<h*x-1 := by nlinarith only [(div_lt_iff₀ hp).mp hx]
  have fact x : (1-x)*(h*x-1)-1=h*(x-l)*(u-x) := by
    dsimp only [l,u]; field_simp [hp.ne']; linear_combination -DD
  have crit x (hx : 1/h<x) : deriv R x=exp ((h-1)*x)*(h-1)*((1-x)*(h*x-1)-1)/(h*(h*x-1)^2) := by
    have expD := ((hasDerivAt_id x).const_mul (h-1)).exp
    have num := expD.mul ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x))
    have denom := (((hasDerivAt_id x).const_mul h).sub_const 1).const_mul h
    rw [show deriv R x=_ from (num.div denom (mul_pos hp (near x hx)).ne').deriv]
    dsimp only [id_eq,Pi.mul_apply,Pi.sub_apply,Function.comp_apply]
    field_simp [hp.ne',(near x hx).ne']; ring
  have rise : StrictMonoOn R (Icc l u) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    · intro x hx; have nz := (mul_pos hp (near x (hl.trans_le hx.1))).ne'
      dsimp only [R]; fun_prop (disch := assumption)
    · intro x hx; rw [interior_Icc] at hx; rw [crit x (hl.trans hx.1),fact]
      have a := sub_pos.mpr hx.1; have b := sub_pos.mpr hx.2; have c := near x (hl.trans hx.1)
      have h1 := sub_pos.mpr ph; positivity
  have fall a b (a0 : 1/h≤a) (side : b≤l ∨ u≤a) : StrictAntiOn R (Ioo a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo ..)
    · intro x hx; have p := (mul_pos hp (near x (a0.trans_lt hx.1))).ne'; dsimp only [R]
      fun_prop (disch := assumption)
    · intro x hx; have hI : x∈Ioo a b := interior_subset hx
      have gt := a0.trans_lt hI.1; rw [crit x gt,fact]
      have neg : h*(x-l)*(u-x)<0 := by
        rcases side with q|q
        · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp (sub_neg.mpr (hI.2.trans_le q)))
            (sub_pos.mpr ((hI.2.trans_le q).trans lu))
        · exact mul_neg_of_pos_of_neg (mul_pos hp (sub_pos.mpr (lu.trans (q.trans_lt hI.1))))
            (sub_neg.mpr (q.trans_lt hI.1))
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (exp_pos _) (sub_pos.mpr ph)) neg)
        (mul_pos hp (sq_pos_of_pos (near x gt)))
  let f := fun (g x : ℝ) => exp (-x)*(1-x)-g*h*exp (-h*x)*(h*x-1)
  have fD g x : deriv (F g) x=f g x := by
    have a := (hasDerivAt_id x).mul ((hasDerivAt_id x).neg.exp)
    have b := ((hasDerivAt_id x).const_mul (g*h)).mul (((hasDerivAt_id x).const_mul (-h)).exp)
    rw [show deriv (F g) x=_ from (a.add b).deriv]; dsimp only [f,id_eq,Pi.neg_apply]; ring
  have rel g x (hx : 1/h<x) : f g x=exp (-h*x)*(h*(h*x-1))*(R x-g) := by
    dsimp only [R,f]
    have prod : exp (-h*x)*exp ((h-1)*x)=exp (-x) := by rw [←exp_add]; congr 1; ring
    let q := h*(h*x-1); have den : q≠0 := (mul_pos hp (near x hx)).ne'
    change _=exp (-h*x)*q*(exp ((h-1)*x)*(1-x)/q-g)
    have cancel : q*(exp ((h-1)*x)*(1-x)/q)=exp ((h-1)*x)*(1-x) := mul_div_cancel₀ _ den
    calc _ = exp (-h*x)*(exp ((h-1)*x)*(1-x)-q*g) := by
            dsimp only [q]; linear_combination -(1-x)*prod
         _ = _ := by linear_combination -exp (-h*x)*cancel
  have pc x (hx : 1/h<x) : 0<exp (-h*x)*(h*(h*x-1)) := mul_pos (exp_pos _) (mul_pos hp (near x hx))
  refine ⟨hl,lu,uh,rise ⟨le_rfl,lu.le⟩ ⟨lu.le,le_rfl⟩ lu,?_⟩
  intro g pg; constructor
  · rintro ⟨_,⟨x,⟨hx,e⟩,_⟩,_⟩; rw [fD,rel g x (hl.trans hx.1)] at e
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pc _ (hl.trans hx.1)).ne')
    rw [←eq]; exact ⟨rise ⟨le_rfl,lu.le⟩ ⟨hx.1.le,hx.2.le⟩ hx.1,
      rise ⟨hx.1.le,hx.2.le⟩ ⟨lu.le,le_rfl⟩ hx.2⟩
  · rintro ⟨left,right⟩
    have cont : Continuous (f g) := by dsimp only [f]; fun_prop
    have lneg : f g l<0 := by
      rw [rel _ _ hl]; exact mul_neg_of_pos_of_neg (pc _ hl) (sub_neg.mpr left)
    have upos : 0<f g u := by
      rw [rel _ _ (hl.trans lu)]; exact mul_pos (pc _ (hl.trans lu)) (sub_pos.mpr right)
    have beginPos : 0<f g (1/h) := by
      dsimp only [f]; rw [show h*(1/h)=1 by field_simp,sub_self,mul_zero,sub_zero]
      exact mul_pos (exp_pos _) (sub_pos.mpr ((div_lt_one hp).mpr ph))
    have endNeg : f g 1<0 := by
      dsimp only [f]; rw [sub_self,mul_zero,zero_sub,mul_one,mul_one,neg_neg_iff_pos]
      exact mul_pos (mul_pos (mul_pos pg hp) (exp_pos _)) (sub_pos.mpr ph)
    have root a b (hab : a<b) (ha : f g a<0 ∧ 0<f g b ∨ 0<f g a ∧ f g b<0) :
        ∃ x∈Ioo a b,deriv (F g) x=0 := by
      have w : ∃ x∈Icc a b,f g x=0  := by
        rcases ha with q|q
        · exact intermediate_value_Icc hab.le cont.continuousOn ⟨q.1.le,q.2.le⟩
        · exact intermediate_value_Icc' hab.le cont.continuousOn ⟨q.2.le,q.1.le⟩
      obtain ⟨x,hx,e⟩ := w
      refine ⟨x,⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩,(fD g x).trans e⟩ <;>
        rintro rfl <;> rcases ha with h|h <;> linarith only [e,h.1,h.2]
    have lift a b (start : 1/h≤a) (inj : InjOn R (Ioo a b))
        (existsRoot : ∃ x∈Ioo a b,deriv (F g) x=0) : ∃! x,x∈Ioo a b ∧ deriv (F g) x=0 := by
      have value x (hx : x∈Ioo a b) (z : deriv (F g) x=0) : R x=g := by
        have gt := start.trans_lt hx.1; rw [fD,rel _ _ gt] at z
        exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (pc x gt).ne')
      obtain ⟨x,hx,z⟩ := existsRoot; refine ⟨x,⟨hx,z⟩,?_⟩
      rintro y ⟨hy,v⟩; exact inj hy hx ((value _ hy v).trans (value _ hx z).symm)
    refine ⟨lift _ _ le_rfl (fall _ _ le_rfl (Or.inl le_rfl)).injOn
      (root _ _ hl (Or.inr ⟨beginPos,lneg⟩)),?_,?_⟩
    · apply lift _ _ hl.le (rise.injOn.mono Ioo_subset_Icc_self) (root _ _ lu (Or.inl ⟨lneg,upos⟩))
    · apply lift _ _ (hl.trans lu).le (fall _ _ (hl.trans lu).le (Or.inr le_rfl)).injOn
        (root _ _ uh (Or.inr ⟨upos,endNeg⟩))

end MathlibExt.Probability
