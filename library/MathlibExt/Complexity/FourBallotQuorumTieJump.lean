/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **The turnout maximizing an eligible tie jumps discontinuously in a four-ballot quorum.**
Four voters turn out independently with common absence-to-presence odds $x\ge0$; a present
voter votes yes with probability $0<p<1/2$, independently. A tie counts only when at least
two cast ballots. There is a unique critical $t\in(0,1/2)$ with $t(2-t)^3=1$. Below $t$,
the unique tie-maximizing absence odds are $1-p$; above $t$, compulsory turnout $x=0$ is
uniquely worst. At $p=t$ only these two separated choices maximize. The excluded zero-turnout
limit has zero eligible ties. The regression enumerates the three ballot states per voter
at two minority rates rather than evaluating a derivative or a stationary-point formula.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate draws.
The worst-turnout switch and its equality cases are derived here. -/
theorem four_ballot_quorum_tie_jump :
    let tag := fun p : ℝ => p*(2-p)^3
    let risk := fun p x : ℝ => (12*p*(1-p)*x^2+6*(p*(1-p))^2)/(1+x)^4
    ∃ t∈Ioo (0:ℝ) (1/2), (∀ u∈Ioo (0:ℝ) (1/2),tag u=1 ↔ u=t) ∧
      ∀ p∈Ioo (0:ℝ) (1/2),∀ x≥0,(∀ y≥0,risk p y≤risk p x) ↔
        (x=0 ∧ t≤p) ∨ (x=1-p ∧ p≤t) := by
  intro tag risk
  have mono : StrictMonoOn tag (Icc (0:ℝ) (1/2)) := by
    intro x hx y hy xy; let X := 1/2-x; let Y := 1/2-y
    have Y0 : 0≤Y := sub_nonneg.mpr hy.2
    have less : Y<X := by dsimp only [Y,X]; linarith only [xy]
    have H u : tag u=27/16-(9/2)*(1/2-u)^2-4*(1/2-u)^3-(1/2-u)^4 := by dsimp only [tag]; ring
    rw [H,H]; change 27/16-(9/2)*X^2-4*X^3-X^4 < 27/16-(9/2)*Y^2-4*Y^3-Y^4
    linarith only [pow_lt_pow_left₀ less Y0 (by decide : 2≠0),
      pow_le_pow_left₀ Y0 less.le 3,pow_le_pow_left₀ Y0 less.le 4]
  have cont : Continuous tag := by dsimp only [tag]; fun_prop
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1/2) cont.continuousOn
    (show (1:ℝ)∈Icc (tag 0) (tag (1/2)) by norm_num [tag])
  have ti : t∈Ioo (0:ℝ) (1/2) := by
    refine ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩ <;> rintro rfl <;> norm_num [tag] at e
  refine ⟨t,ti,?_,?_⟩
  · intro u hu; rw [←e]; exact mono.injOn.eq_iff ⟨hu.1.le,hu.2.le⟩ ht
  · intro p hp x hx
    let C := fun p : ℝ => p*(1-p)/2
    let f := fun p x : ℝ => (x^2+C p)/(1+x)^4
    have scale b u : risk b u=12*b*(1-b)*f b u := by dsimp only [risk,f,C]; ring
    have pos b (hb : b∈Ioo (0:ℝ) (1/2)) : 0<1-b := by linarith only [hb.2]
    have order y z : risk p y≤risk p z ↔ f p y≤f p z := by
      rw [scale,scale,mul_le_mul_iff_right₀ (mul_pos (mul_pos (by norm_num) hp.1) (pos _ hp))]
    have zero b : f b 0=C b := by simp [f]
    have small b (hb : b∈Ioo (0:ℝ) (1/2)) (lo : tag b≤1) y (py : 0≤y) :
        f b y≤f b (1-b) ∧ (f b y=f b (1-b) ↔ y=1-b ∨ (y=0 ∧ tag b=1)) := by
      let q := 1-b; have pq : 0<q := pos b hb
      let A := q^2*y^2+(4+2*q)*q^2*y+(1-tag b)
      have pa : 0≤A := by dsimp only [A]; positivity [sub_nonneg.mpr lo]
      have den := pow_pos (add_pos_of_pos_of_nonneg zero_lt_one py) 4
      have denQ := pow_pos (add_pos zero_lt_one pq) 3
      have vq : f b q=q/(2*(1+q)^3) := by
        dsimp only [f,C]; apply (div_eq_div_iff (pow_pos (add_pos zero_lt_one pq) 4).ne'
          (mul_pos (by norm_num) denQ).ne').mpr
        dsimp only [q]; ring
      have law : (f b q-f b y)*(2*q*(1+q)^3*(1+y)^4)=(y-q)^2*A := by
        rw [vq]; dsimp only [f,A,C,tag]; field_simp [den.ne',denQ.ne']; dsimp only [q]; ring
      have weight : 0<2*q*(1+q)^3*(1+y)^4 := by positivity
      have safe : f b y≤f b q := by
        apply sub_nonneg.mp; apply (mul_nonneg_iff_of_pos_right weight).mp
        rw [law]; exact mul_nonneg (sq_nonneg _) pa
      refine ⟨safe,?_⟩; constructor
      · intro eq; change f b y=f b q at eq; rw [eq,sub_self,zero_mul,eq_comm,mul_eq_zero] at law
        rcases law with a|a; · exact Or.inl (sub_eq_zero.mp (sq_eq_zero_iff.mp a))
        dsimp only [A] at a; right
        have term := mul_nonneg (sq_nonneg q) (sq_nonneg y)
        have coef : 0<(4+2*q)*q^2 := by positivity
        have zy : y=0 := by
          by_contra! ne; nlinarith only [mul_pos coef (lt_of_le_of_ne py ne.symm),term,a,lo]
        exact ⟨zy,by rw [zy] at a; linarith only [a]⟩
      · rintro (rfl|⟨rfl,eq⟩); · rfl
        have zz : A=0 := by dsimp only [A]; rw [eq]; ring
        rw [zz,mul_zero,mul_eq_zero] at law
        exact (sub_eq_zero.mp (law.resolve_right weight.ne')).symm
    have best p (hp : p∈Ioo (0:ℝ) (1/2)) (lt : t<p) y (hy : 0<y) : f p y<C p := by
      have gap : C t<C p := by
        dsimp only [C]
        nlinarith only [mul_pos (sub_pos.mpr lt) (show 0<1-t-p by linarith only [ti.2,hp.2])]
      have base := (small t ti e.le y hy.le).1
      have eq := (small t ti e.le 0 le_rfl).2.mpr (Or.inr ⟨rfl,e⟩); rw [←eq,zero] at base
      have den := pow_pos (add_pos zero_lt_one hy) 4
      have large : 1<(1+y)^4 := one_lt_pow₀ (by linarith only [hy]) (by decide)
      apply (div_lt_iff₀ den).mpr; dsimp only [f] at base
      nlinarith only [(div_le_iff₀ den).mp base,mul_pos (sub_pos.mpr gap) (sub_pos.mpr large)]
    rcases le_or_gt p t with le|gt
    · have low := (mono.le_iff_le ⟨hp.1.le,hp.2.le⟩ ht).mpr le; rw [e] at low
      have functor := small p hp low
      constructor
      · intro opt; have P := (order _ _).mp (opt (1-p) (pos _ hp).le)
        rcases (functor x hx).2.mp (le_antisymm (functor x hx).1 P) with z|⟨z,k⟩
        · exact Or.inr ⟨z,le⟩
        · have same := mono.injOn ⟨hp.1.le,hp.2.le⟩ ht (k.trans e.symm); exact Or.inl ⟨z,same.ge⟩
      · rintro (⟨rfl,rev⟩|⟨rfl,_⟩) y hy
        · obtain rfl := le_antisymm le rev
          rw [order,(small _ ti e.le 0 le_rfl).2.mpr (Or.inr ⟨rfl,e⟩)]
          exact (small _ ti e.le _ hy).1
        · exact (order _ _).mpr ((functor y hy).1)
    · constructor
      · intro opt; have l := (order _ _).mp (opt 0 le_rfl); rw [zero] at l
        by_cases z : x=0; · exact Or.inl ⟨z,gt.le⟩
        exact False.elim ((best _ hp gt x (lt_of_le_of_ne hx (Ne.symm z))).not_ge l)
      · rintro (⟨rfl,_⟩|⟨_,le⟩) y hy
        · rw [order,zero]; rcases eq_or_lt_of_le hy with eq|lt; · rw [←eq,zero]
          exact (best _ hp gt _ lt).le
        · exact False.elim (gt.not_ge le)

end MathlibExt.Probability
