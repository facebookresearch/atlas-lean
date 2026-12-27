/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Tie censoring can favor a fair recheck lottery or always rechecking the second reader.**
Two independent binary readers have yes odds $D(x)D(a)$ and $D(x)/D(a)$, where
$D(x)=(1+x)/(1-x)$, $0<a<1$ is known, and $-1<x<1$ is unknown. Keep every disagreement
but keep negative and positive ties with separate unknown chances $f,g$. Relative to the
negative/positive disagreement cell, divide both tie ratios by $D(a)$. Observing
$1/D(u),D(l)$ then leaves exactly $l\le x\le u$. On a disagreement, recheck the first
reader with probability $(1+k)/2$ and otherwise the second, without seeing the orientation;
the fresh vote has the selected reader's original bias. Minimize the worst absolute excess
of twice the chance the reader repeats its own report over one. If $l<0<u$, equal choice
is the unique optimum. If $0<l<u$, the unique lottery clips an explicit endpoint balance
at $k=-1$; it chooses only the second reader exactly when
$(1+a^2)(l+u)\le2a(1+lu)$. Both assertions include the stated uncertainty endpoints.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent finite readings. The
attainable censor interval and minimax recheck rule are local. -/
theorem tie_censored_recheck_lottery (a l u : ℝ) (pa : 0 < a) (ua : a < 1)
    (ll : -1 < l) (lu : l < u) (uu : u < 1) :
    let D := fun x : ℝ => (1+x)/(1-x)
    let B := fun x : ℝ => a*(1-x^2)/(1-a^2*x^2)
    let C := fun x : ℝ => (1-a^2)*x/(1-a^2*x^2)
    let H := fun k x : ℝ => B x+k*C x
    let good := fun k v : ℝ => ∀ x∈Icc l u, |H k x|≤v
    let K := max (-1) (-(B l+B u)/(C l+C u))
    (∀ x∈Ioo (-1:ℝ) 1, (∃ f∈Icc (0:ℝ) 1,∃ g∈Icc (0:ℝ) 1,
      f/D x=1/D u ∧ g*D x=D l) ↔ x∈Icc l u) ∧
      (∀ x∈Ioo (-1:ℝ) 1,∀ k : ℝ,H k x=
        (1+k)/2*((x+a)/(1+a*x))-(1-k)/2*((x-a)/(1-a*x))) ∧
      (l<0 → 0<u → H 0 0=a ∧ ∀ k∈Icc (-1:ℝ) 1, good k a ↔ k=0) ∧
      (0<l → K∈Icc (-1:ℝ) 1 ∧ (K= -1 ↔ (1+a^2)*(l+u)≤2*a*(1+l*u)) ∧
        ∀ k∈Icc (-1:ℝ) 1, good k (H K l) ↔ k=K) := by
  intro D B C H good K
  have lp : l∈Ioo (-1:ℝ) 1 := ⟨ll,lu.trans uu⟩
  have up : u∈Ioo (-1:ℝ) 1 := ⟨ll.trans lu,uu⟩
  have dp x (p : x∈Ioo (-1:ℝ) 1) : 0<D x :=
    div_pos (by linarith only [p.1]) (sub_pos.mpr p.2)
  have order {x y : ℝ} (px : x∈Ioo (-1:ℝ) 1) (py : y∈Ioo (-1:ℝ) 1) : D x≤D y ↔ x≤y := by
    dsimp only [D]; rw [div_le_div_iff₀ (sub_pos.mpr px.2) (sub_pos.mpr py.2)]
    constructor <;> intro h <;> linarith only [h]
  have unit : 0<1-a^2 := by nlinarith only [mul_pos (sub_pos.mpr ua) (show 0<1+a by linarith)]
  have ds x (p : x∈Ioo (-1:ℝ) 1) : 0<1-a^2*x^2 := by
    have h := mul_pos (show 0<1+x by linarith only [p.1]) (sub_pos.mpr p.2)
    nlinarith only [h,mul_nonneg unit.le (sq_nonneg x)]
  have bp x (p : x∈Ioo (-1:ℝ) 1) : 0<B x := by
    apply div_pos _ (ds x p); apply mul_pos pa; nlinarith only
      [mul_pos (show 0<1+x by linarith only [p.1]) (sub_pos.mpr p.2)]
  have identity k x (p : x∈Ioo (-1:ℝ) 1) : (H k x-a)*(1-a^2*x^2)=(1-a^2)*x*(k-a*x) := by
    dsimp only [H,B,C]; field_simp [(ds x p).ne']; ring
  refine ⟨?_,?_,?_,?_⟩
  · intro x px; constructor
    · rintro ⟨f,pf,g,pg,F,G⟩
      have ratio := (div_eq_div_iff (dp x px).ne' (dp u up).ne').mp F
      exact ⟨(order lp px).mp (by nlinarith only [G,mul_le_mul_of_nonneg_right pg.2 (dp x px).le]),
        (order px up).mp (by nlinarith only [ratio,mul_le_mul_of_nonneg_right pf.2 (dp u up).le])⟩
    · rintro ⟨left,right⟩
      refine ⟨D x/D u,⟨(div_pos (dp x px) (dp u up)).le,(div_le_one (dp u up)).mpr
        ((order px up).mpr right)⟩,D l/D x,⟨(div_pos (dp l lp) (dp x px)).le,
        (div_le_one (dp x px)).mpr ((order lp px).mpr left)⟩,?_,div_mul_cancel₀ _ (dp x px).ne'⟩
      field_simp [(dp x px).ne',(dp u up).ne']
  · intro x px k
    have h := ds x px; have fac : (1+a*x)*(1-a*x)=1-a^2*x^2 := by ring
    have nz : (1+a*x)*(1-a*x)≠0 := fac ▸ h.ne'
    dsimp only [H,B,C]; field_simp [h.ne',left_ne_zero_of_mul nz,right_ne_zero_of_mul nz]; ring
  · intro neg pos; have atZero : H 0 0=a := by simp [H,B,C]
    refine ⟨atZero,?_⟩; intro k _; constructor
    · intro ok; by_contra nz
      have violate x (xx : x∈Icc l u) (p : 0<x*(k-a*x)) : False := by
        have b := (abs_le.mp (ok x xx)).2
        have z := ds x ⟨ll.trans_le xx.1,xx.2.trans_lt uu⟩
        nlinarith only [identity k x ⟨ll.trans_le xx.1,xx.2.trans_lt uu⟩,
          mul_pos unit p,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr b) z.le]
      rcases lt_or_gt_of_ne nz with kn|kp
      · let y := min (-l) (-k/2); have yp : 0<y := lt_min (neg_pos.mpr neg) (by linarith only [kn])
        have yl : y≤ -l := min_le_left _ _; have yk : y≤ -k/2 := min_le_right _ _
        apply violate (-y) ⟨by linarith,by linarith⟩; apply mul_pos_of_neg_of_neg (by linarith)
        nlinarith only [mul_lt_mul_of_pos_right ua yp,yk,kn]
      · let y := min u (k/2); have yp : 0<y := lt_min pos (half_pos kp)
        have yk : y≤k/2 := min_le_right _ _
        apply violate y ⟨neg.le.trans yp.le,min_le_left _ _⟩; apply mul_pos yp
        nlinarith only [mul_lt_mul_of_pos_right ua yp,yk,kp]
    · rintro rfl x xx; have dx := ds x ⟨ll.trans_le xx.1,xx.2.trans_lt uu⟩
      have b := bp x ⟨ll.trans_le xx.1,xx.2.trans_lt uu⟩
      simp only [H,zero_mul,add_zero,abs_of_pos b]; dsimp only [B]; apply (div_le_iff₀ dx).mpr
      nlinarith only [mul_nonneg (mul_nonneg pa.le unit.le) (sq_nonneg x)]
  · intro pos
    have ab x (inBand : x∈Icc l u) := ds x (show x∈Ioo (-1:ℝ) 1 from
      ⟨ll.trans_le inBand.1,inBand.2.trans_lt uu⟩)
    have cp x (p : 0<x) (xx : x∈Ioo (-1:ℝ) 1) : 0<C x := div_pos (mul_pos unit p) (ds x xx)
    have cl := cp l pos lp; have cu := cp u (pos.trans lu) up
    have dd := add_pos cl cu; let raw := -(B l+B u)/(C l+C u)
    have eq : raw*(C l+C u)= -(B l+B u) := div_mul_cancel₀ _ dd.ne'
    have rawneg : raw<0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr (add_pos (bp l lp) (bp u up))) dd
    have kl : -1≤K := le_max_left _ _; have kr : raw≤K := le_max_right _ _
    have ku : K≤0 := max_le (by norm_num) rawneg.le
    have agg : 0≤H K l+H K u := by
      dsimp only [H]; nlinarith only [eq,mul_le_mul_of_nonneg_right kr dd.le]
    have lower k (kn : k≤0) {x y : ℝ} (xl : x∈Icc l u) (yl : y∈Icc l u) (xy : x≤y) :
        H k y≤H k x := by
      have xx := ab x xl; have yy := ab y yl
      have px := pos.trans_le xl.1; have py := pos.trans_le yl.1
      have b : B y≤B x := by
        apply (div_le_div_iff₀ yy xx).mpr
        nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg pa.le unit.le) (sub_nonneg.mpr xy))
          (add_nonneg px.le py.le)]
      have c : C x≤C y := by
        apply (div_le_div_iff₀ xx yy).mpr
        nlinarith only [mul_nonneg (mul_nonneg unit.le (sub_nonneg.mpr xy))
          (show 0≤1+a^2*x*y by positivity)]
      exact add_le_add b (mul_le_mul_of_nonpos_left c kn)
    have biasMinus x (xx : x∈Ioo (-1:ℝ) 1) (xp : 0<x) : B x-C x=(a-x)/(1-a*x) := by
      have ddx := ds x xx; have less := mul_lt_mul_of_pos_right ua xp
      have low : 0<1-a*x := by linarith only [less,xx.2]
      dsimp only [B,C]; field_simp [ddx.ne',low.ne']; ring
    have dl : 0<1-a*l := by nlinarith only [mul_lt_mul_of_pos_right ua pos,lp.2]
    have du : 0<1-a*u := by nlinarith only [mul_lt_mul_of_pos_right ua (pos.trans lu),up.2]
    refine ⟨⟨kl,ku.trans (by norm_num)⟩,?_,?_⟩
    · change max (-1:ℝ) raw= -1 ↔ _; rw [max_eq_left_iff]; dsimp only [raw]
      rw [div_le_iff₀ dd]; have e : B l-C l+(B u-C u)=(a-l)/(1-a*l)+(a-u)/(1-a*u) := by
        rw [biasMinus l lp pos,biasMinus u up (pos.trans lu)]
      have scaled : (B l-C l+(B u-C u))*((1-a*l)*(1-a*u))=
          2*a*(1+l*u)-(1+a^2)*(l+u) := by rw [e]; field_simp [dl.ne',du.ne']; ring
      have sign : 0≤(B l-C l+(B u-C u))*((1-a*l)*(1-a*u)) ↔ 0≤B l-C l+(B u-C u) :=
        mul_nonneg_iff_of_pos_right (mul_pos dl du)
      rw [scaled] at sign; constructor <;> intro v
      · have h := sign.mpr (show 0≤B l-C l+(B u-C u) by linarith only [v]); linarith only [h]
      · have h := sign.mp (show 0≤2*a*(1+l*u)-(1+a^2)*(l+u) by linarith only [v]); linarith only [h]
    · intro k choice; constructor
      · intro all; have el := (abs_le.mp (all l ⟨le_rfl,lu.le⟩)).2
        have eu := (abs_le.mp (all u ⟨lu.le,le_rfl⟩)).1
        dsimp only [H] at el eu
        have upper : k≤K := by by_contra! v; linarith only [el,mul_lt_mul_of_pos_right v cl]
        by_contra ne; have lt := lt_of_le_of_ne upper ne
        have which : K=raw := by
          rcases le_total (-1:ℝ) raw with p|p
          · exact max_eq_right p
          · have top : K= -1 := max_eq_left p
            exact False.elim ((not_lt_of_ge choice.1) (lt.trans_eq top))
        rw [which] at lt el eu; nlinarith only [eu,eq,mul_lt_mul_of_pos_right lt cu]
      · rintro rfl x xx; apply abs_le.mpr
        have bottom := lower K ku xx ⟨lu.le,le_rfl⟩ xx.2
        exact ⟨by linarith only [agg,bottom],lower K ku ⟨le_rfl,lu.le⟩ xx xx.1⟩

end MathlibExt.Probability
