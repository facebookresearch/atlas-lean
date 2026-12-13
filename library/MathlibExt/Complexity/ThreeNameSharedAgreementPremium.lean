/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **The least triple-agreement premium stops favoring an unchanged name above eight elevenths.**
Two three-name sources are equally likely. Compare choosing one shared source for every
draw with choosing afresh each time. Write their probabilities as mean masses plus or
minus half-differences $(x,y,-x-y)$, with $0\le y\le x$ after reordering and exchanging
sources. Fix a pair-agreement premium $s^2/2$, $0<s\le4/5$. Among all such source pairs,
the triple-agreement premium is minimized exactly when the two larger absolute contrasts
use their least possible mean masses and $2x+y$ equals the smaller of $s$ and
$(2+\sqrt{4+3s^2})/6$. In particular one name stays unchanged in a minimizing pair
exactly when $s\le8/11$. The minimum is attained, allowing zero probabilities. The
objective below divides the triple premium by three. The regression enumerates pairs
and triples from actual catalogues with the same pair premium.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, provides independent finite draws. The extremal
shared-source agreement premiums and their transition are derived here. -/
theorem three_name_shared_agreement_premium (s : ℝ) (ps : 0 < s) (cap : s ≤ 4 / 5) :
    let K := (2+Real.sqrt (4+3*s^2))/6
    let best := min s K
    let g := fun u : ℝ => (4*u^3-4*u^2-s^2*u+4*s^2)/12
    let ok := fun x y a b c : ℝ => 0≤y ∧ y≤x ∧ x≤a ∧ y≤b ∧ x+y≤c ∧ a+b+c=1 ∧
      (2*x+y)^2+3*y^2=s^2
    let cost := fun x y a b c : ℝ => a*x^2+b*y^2+c*(x+y)^2
    (∀ x y a b c,ok x y a b c → g best≤cost x y a b c ∧
      (cost x y a b c=g best ↔ 2*x+y=best ∧ a=x ∧ c=x+y)) ∧
      (∃ x y a b c,ok x y a b c ∧ cost x y a b c=g best) ∧
      (∀ x y a b c,ok x y a b c → cost x y a b c=g best → (y=0 ↔ s≤8/11)) := by
  intro K best g ok cost
  have rad := Real.sq_sqrt (show 0≤4+3*s^2 by positivity)
  have pos : 0<K := by dsimp only [K]; positivity
  have root : 12*K^2-8*K=s^2 := by dsimp only [K]; nlinarith only [rad]
  have pK : 2/3<K := by
    dsimp only [K]; nlinarith only [rad,Real.sqrt_nonneg (4+3*s^2),sq_pos_of_pos ps]
  have threshold : s≤K ↔ s≤8/11 := by
    have id : s*(11*s-8)=(s-K)*(12*(s+K)-8) := by linear_combination root
    have P : 0<12*(s+K)-8 := by linarith only [ps,pK]
    constructor <;> intro le
    · by_contra! h; nlinarith only [id,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) P.le,
        mul_pos ps (show 0<11*s-8 by linarith only [h])]
    · by_contra! bad; nlinarith only [id,mul_pos (sub_pos.mpr bad) P,
        mul_nonpos_of_nonneg_of_nonpos ps.le (show 11*s-8≤0 by linarith only [le])]
  have bestpos : 0<best := lt_min ps pos
  have lower : 3*s^2<4*best^2 := by
    rcases le_total s K with l|l
    · dsimp only [best]; rw [min_eq_left l]; nlinarith only [sq_pos_of_pos ps]
    · dsimp only [best]; rw [min_eq_right l]
      have upper : K<3/4 := by dsimp only [K]; nlinarith only [rad,Real.sqrt_nonneg (4+3*s^2),
        (sq_le_sq₀ ps.le (by norm_num : (0:ℝ)≤4/5)).mpr cap]
      nlinarith only [root,mul_pos pos (sub_pos.mpr upper)]
  have bottom u (pu : 0≤u) (us : u≤s) : g best≤g u ∧ (g u=g best ↔ u=best) := by
    by_cases l : K≤s
    · dsimp only [best]; rw [min_eq_right l]; have diff : 12*(g u-g K)=(u-K)^2*(4*u+8*K-4) := by
        dsimp only [g]; linear_combination (u-K)*root
      have c : 0<4*u+8*K-4 := by linarith only [pu,pK]
      constructor
      · nlinarith only [diff,mul_nonneg (sq_nonneg (u-K)) c.le]
      · constructor
        · intro e; rw [e,sub_self,mul_zero,eq_comm,mul_eq_zero] at diff
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp (diff.resolve_right c.ne'))
        · rintro rfl; rfl
    · have le := le_of_lt (lt_of_not_ge l); have bound := threshold.mp le
      have strictBound : s<8/11 := by
        by_contra! bad; have z := le_antisymm bound bad
        have id : (s-K)*(12*(s+K)-8)=s*(11*s-8) := by linear_combination -root
        rw [z] at id
        nlinarith only [id,mul_neg_of_neg_of_pos (sub_neg.mpr (lt_of_not_ge l))
           (show 0<12*(s+K)-8 by linarith only [pK,ps]),z]
      dsimp only [best]; rw [min_eq_left le]; rcases us.eq_or_lt with rfl|lt; · simp
      have convex : 4*(u^2+u*s+s^2)-4*(u+s)-s^2<0 := by
        have ux := mul_nonneg pu (sub_nonneg.mpr us)
        by_cases big : 0≤8*s-4
        · nlinarith only [ux,mul_nonneg big (sub_nonneg.mpr us),
            mul_neg_of_pos_of_neg ps (show 11*s-8<0 by linarith only [strictBound])]
        · nlinarith only [ux,mul_nonpos_of_nonneg_of_nonpos pu (le_of_not_ge big),
            mul_neg_of_pos_of_neg ps (show 3*s-4<0 by linarith)]
      have diff : 12*(g u-g s)=(u-s)*(4*(u^2+u*s+s^2)-4*(u+s)-s^2) := by dsimp only [g]; ring
      have strict : g s<g u := by
        nlinarith only [diff,mul_pos_of_neg_of_neg (sub_neg.mpr lt) convex]
      exact ⟨strict.le,iff_of_false strict.ne' lt.ne⟩
  have rule x y a b c (good : ok x y a b c) : g best≤cost x y a b c ∧
      (cost x y a b c=g best ↔ 2*x+y=best ∧ a=x ∧ c=x+y) := by
    obtain ⟨py,yx,xa,yb,zc,sum,sz⟩ := good; let u := 2*x+y
    have pu : 0≤u := by dsimp only [u]; linarith only [py,yx]
    have us : u≤s := (sq_le_sq₀ pu ps.le).mp (by nlinarith only [sz,sq_nonneg y])
    have diff : cost x y a b c-g u=(a-x)*(x^2-y^2)+(c-(x+y))*((x+y)^2-y^2) := by
      dsimp only [cost,g,u]; linear_combination y^2*sum+(4-(2*x+y))/12*sz
    have e1 := mul_nonneg (sub_nonneg.mpr xa) (sub_nonneg.mpr (pow_le_pow_left₀ py yx 2))
    have e2 := mul_nonneg (sub_nonneg.mpr zc)
      (sub_nonneg.mpr (pow_le_pow_left₀ py (by linarith : y≤x+y) 2))
    obtain ⟨bound,eq⟩ := bottom u pu us; refine ⟨by linarith only [bound,diff,e1,e2],?_⟩
    constructor
    · intro h; have ueq := eq.mp (by linarith only [h,bound,diff,e1,e2]); have xy : y<x := by
        by_contra! le; have same := le_antisymm le yx; rw [←ueq] at lower
        dsimp only [u] at lower; rw [same] at lower sz; nlinarith only [lower,sz]
      have e := (pow_lt_pow_left₀ xy py (by decide : 2≠0))
      have f := pow_lt_pow_left₀ (show y<x+y by linarith only [xy,py]) py (by decide : 2≠0)
      refine ⟨ueq,le_antisymm ?_ xa,le_antisymm ?_ zc⟩
      · by_contra! lt; nlinarith only [h,bound,diff,e2,mul_pos (sub_pos.mpr lt) (sub_pos.mpr e)]
      · by_contra! lt; nlinarith only [h,bound,diff,e1,mul_pos (sub_pos.mpr lt) (sub_pos.mpr f)]
    · rintro ⟨uu,rfl,rfl⟩; rw [←uu]; dsimp only [u] at diff; linarith only [diff]
  refine ⟨rule,?_,?_⟩
  · let y := Real.sqrt ((s^2-best^2)/3); let x := (best-y)/2
    have le : best≤s := min_le_left _ _; have sy := Real.sq_sqrt (show 0≤(s^2-best^2)/3 by
      nlinarith only [pow_le_pow_left₀ bestpos.le le 2]); change y^2=_ at sy
    have py : 0≤y := Real.sqrt_nonneg _
    have small : 3*y≤best :=
      (sq_le_sq₀ (by positivity) bestpos.le).mp (by nlinarith only [sy,lower])
    have xx : 2*x+y=best := by dsimp only [x]; ring
    have space : best+y≤1 := by
      apply (sq_le_sq₀ (add_nonneg bestpos.le py) zero_le_one).mp
      nlinarith only [sq_nonneg (best-3*y),sy,pow_le_pow_left₀ ps.le cap 2]
    have valid : ok x y x (1-best) (x+y) := by
      refine ⟨py,by dsimp only [x]; linarith only [small],le_rfl,by linarith only [space],
        le_rfl,by linarith only [xx],?_⟩
      rw [xx]; linarith only [sy]
    exact ⟨x,y,x,1-best,x+y,valid,(rule _ _ _ _ _ valid).2.mpr ⟨xx,rfl,rfl⟩⟩
  · intro x y a b c good h; obtain ⟨e,_,_⟩ := (rule _ _ _ _ _ good).2.mp h
    obtain ⟨py,xy,_,_,_,_,sq⟩ := good; rw [e] at sq
    constructor
    · rintro rfl; have eq : best=s := (sq_eq_sq₀ bestpos.le ps.le).mp (by linarith only [sq])
      exact threshold.mp (eq ▸ min_le_right s K)
    · intro p; rw [show best=s from min_eq_left (threshold.mpr p)] at sq
      nlinarith only [sq,sq_nonneg y]

end MathlibExt.Probability
