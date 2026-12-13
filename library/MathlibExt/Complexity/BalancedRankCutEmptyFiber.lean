/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Balanced two-cut reports leave an exact interval of swap biases and empty fractions.**
Each of three ordered names is present independently with probability in $(0,1)$. Discard
empty rosters. Independently of the realized nonempty roster, exchange the tags of the
least and greatest present names with probability $(1-w)/2$, where $0<w\le1$.
Read each tagged marginal at both interior cuts. Suppose
the means of the two cumulative readings at the cuts are $m$ and $1-m$, respectively,
and their half-differences are both $d$, with $0<d<m<1/2$. Then precisely $d/m<w\le1$
is possible. For $h=d/w$, the two prefix absence probabilities must be
$x=(1-m-h)/(1-m+h)$ and $y=(m-h)/(m+h)$; the empty probability is exactly $xy$.
Every listed choice works, and increasing the direction bias strictly increases the empty
fraction. The regression counts nonempty rosters under two different presence laws.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate
sampling. The compatible empty fractions and direction biases for balanced cut reports are
derived here. -/
theorem balanced_rank_cut_empty_fiber (m d : ℝ) (pd : 0 < d) (dm : d < m) (small : m < 1 / 2) :
    let arm := fun c h : ℝ => (c-h)/(c+h)
    let f := fun z t : ℝ => (1-t)/(1-z)
    let g := fun z t : ℝ => z/t*f z t
    let cut := fun z w t mu => (f z t+g z t)/2=mu ∧ w*(f z t-g z t)/2=d
    let fit := fun w x y z => 0<z ∧ z<y ∧ y<x ∧ x<1 ∧ cut z w x m ∧ cut z w y (1-m)
    let empty := fun w => arm (1-m) (d/w)*arm m (d/w)
    (∀ w∈Ioc (0:ℝ) 1,∀ x y z,fit w x y z ↔
      d/m<w ∧ x=arm (1-m) (d/w) ∧ y=arm m (d/w) ∧ z=empty w) ∧
      ∀ u∈Ioc (d/m) 1,∀ v∈Ioc (d/m) 1,u<v → empty u<empty v := by
  intro arm f g cut fit empty; have pm := pd.trans dm
  have mc : m<1-m := by linarith only [small]
  have armpos c h (ph : 0<h) (hc : h<c) : arm c h∈Ioo (0:ℝ) 1 := by
    exact ⟨div_pos (sub_pos.mpr hc) (add_pos (ph.trans hc) ph),
      (div_lt_one (add_pos (ph.trans hc) ph)).mpr (by linarith only [ph])⟩
  have inv z t w mu (p : 0<z ∧ z<t ∧ t<1) (pw : 0<w) : cut z w t mu ↔
      t*(1-(mu-d/w))=1-(mu+d/w) ∧ z*(mu+d/w)=t*(mu-d/w) := by
    have pt := p.1.trans p.2.1; have dz := sub_pos.mpr (p.2.1.trans p.2.2)
    have prod : t*g z t=z*f z t := by dsimp only [g]; field_simp [pt.ne']
    have F : f z t*(1-z)=1-t := div_mul_cancel₀ _ dz.ne'
    have e := div_mul_cancel₀ d pw.ne'; constructor
    · rintro ⟨a,b⟩
      have u : f z t=mu+d/w := by apply mul_right_cancel₀ pw.ne'; linear_combination w*a+b-e
      have v : g z t=mu-d/w := by apply mul_right_cancel₀ pw.ne'; linear_combination w*a-b+e
      rw [←u,←v]; exact ⟨by linear_combination F-prod,prod.symm⟩
    · rintro ⟨a,b⟩; have u : f z t=mu+d/w := by
        apply mul_right_cancel₀ dz.ne'; linear_combination F-a+b
      have v : g z t=mu-d/w := by
        apply mul_left_cancel₀ pt.ne'; linear_combination prod+z*u+b
      exact ⟨by linear_combination (u+v)/2,by linear_combination w*(u-v)/2+e⟩
  constructor
  · intro w hw x y z; let h := d/w; have ph : 0<h := div_pos pd hw.1
    have lim : d/m<w ↔ h<m := by
      dsimp only [h]; rw [div_lt_iff₀ pm,div_lt_iff₀ hw.1,mul_comm w m]
    have H := add_pos (pm.trans mc) ph; have M := add_pos pm ph
    constructor
    · rintro ⟨pz,zy,yx,x1,c1,c2⟩
      obtain ⟨X,Z⟩ := (inv _ _ _ _ ⟨pz,zy.trans yx,x1⟩ hw.1).mp c1
      obtain ⟨Y,_⟩ := (inv _ _ _ _ ⟨pz,zy,yx.trans x1⟩ hw.1).mp c2
      have xx : x=arm (1-m) h := (eq_div_iff H.ne').mpr (by linear_combination X)
      have yy : y=arm m h := (eq_div_iff M.ne').mpr (by linear_combination Y)
      have py := pz.trans zy; have less : h<m := by
        have e := (eq_div_iff M.ne').mp yy
        linarith only [e,mul_pos py M]
      refine ⟨lim.mpr less,xx,yy,?_⟩; change z=arm (1-m) h*arm m h; rw [←xx]
      dsimp only [arm]; field_simp [M.ne']; linear_combination Z
    · rintro ⟨lt,rfl,rfl,rfl⟩; have less := lim.mp lt
      let x := arm (1-m) h; let y := arm m h
      have px := armpos _ _ ph (less.trans mc); have py := armpos _ _ ph less
      have yx : y<x := (div_lt_div_iff₀ M H).mpr (by nlinarith only [mul_pos ph (sub_pos.mpr mc)])
      have zy : x*y<y := by simpa using mul_lt_mul_of_pos_right px.2 py.1
      have zp := mul_pos px.1 py.1; have X := div_mul_cancel₀ (1-m-h) H.ne'
      have Y := div_mul_cancel₀ (m-h) M.ne'
      change x*(1-m+h)=1-m-h at X; change y*(m+h)=m-h at Y
      refine ⟨zp,zy,yx,px.2,(inv _ _ _ _ ⟨zp,zy.trans yx,px.2⟩ hw.1).mpr ⟨?_,?_⟩,
        (inv _ _ _ _ ⟨zp,zy,py.2⟩ hw.1).mpr ⟨?_,?_⟩⟩
      · change x*(1-(m-h))=1-(m+h); linear_combination X
      · change x*y*(m+h)=x*(m-h); linear_combination x*Y
      · change y*(1-(1-m-h))=1-(1-m+h); linear_combination Y
      · change x*y*(1-m+h)=y*(1-m-h); linear_combination y*X
  · intro u hu v hv uv; have pu := (div_pos pd pm).trans hu.1; have pv := pu.trans uv
    have H := div_lt_div_of_pos_left pd pu uv
    have low : d/u<m := (div_lt_iff₀ pu).mpr (by
      linarith only [(div_lt_iff₀ pm).mp hu.1,mul_comm u m])
    have ph := div_pos pd pv; have l := div_pos pd pu
    have inc c (pc : 0<c) : arm c (d/u)<arm c (d/v) := by
      apply (div_lt_div_iff₀ (add_pos pc l) (add_pos pc ph)).mpr
      nlinarith only [mul_pos pc (sub_pos.mpr H)]
    exact mul_lt_mul_of_pos_of_nonneg' (inc _ (pm.trans mc)) (inc _ pm).le
      (armpos _ _ l low).1 (armpos _ _ ph ((H.trans low).trans mc)).1.le

end MathlibExt.Probability
