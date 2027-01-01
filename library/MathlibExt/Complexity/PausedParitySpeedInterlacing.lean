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

private theorem pauseMixFiber (r w : ℝ) (pr : r ∈ Ioo (0 : ℝ) 1) (pw : w ∈ Ioo (0 : ℝ) 1) :
    let e := w*(1+r)/(2-w*(1-r))
    let W := fun u s : ℝ => 2*(u*(1-s))/(2*(u*(1-s))+(1-u*(1-s))*(1+r))
    e∈Ioo (0:ℝ) 1 ∧ ∀ u∈Ioo (0:ℝ) 1, (∃ s∈Ioo (0:ℝ) 1,W u s=w) ↔ e<u := by
  intro e W; have d : 0<2-w*(1-r) := by nlinarith only [pw.2,mul_pos pw.1 pr.1]
  have ep : 0<e := div_pos (mul_pos pw.1 (by linarith only [pr.1])) d
  have e1 : e<1 := (div_lt_one d).mpr (by nlinarith only [pw.2])
  have eq : e*(2-w*(1-r))=w*(1+r) := div_mul_cancel₀ _ d.ne'
  refine ⟨⟨ep,e1⟩,?_⟩; intro u pu; constructor
  · rintro ⟨s,ps,hit⟩; have h := mul_pos pu.1 (sub_pos.mpr ps.2)
    have l : u*(1-s)<u := by nlinarith only [mul_pos pu.1 ps.1]
    have pos : 0<2*(u*(1-s))+(1-u*(1-s))*(1+r) := by
      positivity [sub_pos.mpr (l.trans pu.2),pr.1]
    have z := (div_eq_iff pos.ne').mp hit
    have v : u*(1-s)=e := by apply mul_right_cancel₀ d.ne'; linear_combination z-eq
    exact v ▸ l
  · intro l; let s := 1-e/u; have frac := div_pos ep pu.1
    have small := (div_lt_one pu.1).mpr l
    have raw : u*(1-s)=e := by dsimp only [s]; field_simp [pu.1.ne']; ring
    refine ⟨s,⟨sub_pos.mpr small,sub_lt_self _ frac⟩,?_⟩
    dsimp only [W]; rw [raw]
    apply (div_eq_iff (by positivity [sub_pos.mpr e1,pr.1])).mpr
    linear_combination eq

/-- **Four repeat-agreement readings hide two clock speeds exactly when their modes interlace.**
At degree $j$, draw the first pause indicator from its stationary law with idle probability
$0<u<1$. With probability $0<s<1$ the repeat keeps that indicator; otherwise it redraws
independently from the same law. Draw two fresh independent signs of mean $r^j$ with
$0<r<1$, independently of both indicators. Each trial uses its sign when active and the
multiplier one when paused. Apply the same offset and positive gain at every degree to the
mean product of the two multipliers. Divide successive drops by the first drop to obtain
$D_j=w r^j+(1-w)(r^2)^j$ with $0<w<1$.
For prescribed $0<r<t<1$, both speeds can give the same first two nontrivial normalized drops
(four raw readings starting at zero) exactly if $t^2<r$. In every such match the next drop is
strictly larger for $t$. Even with speed and $w$ known, the possible stationary idle fractions
fill the open interval from $w(1+r)/(2-w(1-r))$ to one, not a single point.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, gives the attenuation of a parity at each degree.
The partially shared pause decision and normalized-drop comparison are derived here. -/
theorem paused_parity_speed_interlacing (r t : ℝ) (pr : 0 < r) (rt : r < t) (t1 : t < 1) :
    let D := fun x w (j : ℕ) => w*x^j+(1-w)*(x^2)^j
    let same := fun w v => D r w 1=D t v 1 ∧ D r w 2=D t v 2
    ((∃ w∈Ioo (0:ℝ) 1,∃ v∈Ioo (0:ℝ) 1,same w v) ↔ t^2<r) ∧
      (∀ w∈Ioo (0:ℝ) 1,∀ v∈Ioo (0:ℝ) 1,same w v → D r w 3<D t v 3) ∧
      ∀ w∈Ioo (0:ℝ) 1,let e := w*(1+r)/(2-w*(1-r))
        e∈Ioo (0:ℝ) 1 ∧ ∀ u∈Ioo (0:ℝ) 1,(∃ s∈Ioo (0:ℝ) 1,
          2*(u*(1-s))/(2*(u*(1-s))+(1-u*(1-s))*(1+r))=w) ↔ e<u := by
  intro D same; have pt := pr.trans rt; have r1 := rt.trans t1
  have square (x : ℝ) (p : 0<x) (l : x<1) : x^2<x := by nlinarith only [mul_pos p (sub_pos.mpr l)]
  have sr := square r pr r1
  have range x w (p : 0<x) (l : x<1) (h : w∈Ioo (0:ℝ) 1) :
      x^2<D x w 1 ∧ D x w 1<x := by
    dsimp only [D]; constructor
    · nlinarith only [mul_pos h.1 (sub_pos.mpr (square x p l))]
    · nlinarith only [mul_pos (sub_pos.mpr h.2) (sub_pos.mpr (square x p l))]
  have moment x w : D x w 2=(x+x^2)*D x w 1-x^3 := by dsimp only [D]; ring
  have next x w : D x w 3=(x+x^2)*D x w 2-x^3*D x w 1 := by dsimp only [D]; ring
  constructor
  · constructor
    · rintro ⟨w,pw,v,pv,h⟩; have z := (range t v pt t1 pv).1; rw [←h.1] at z
      exact z.trans (range r w pr r1 pw).2
    · intro braid; let m := (r^2+r*t+t^2)/(1+r+t)
      have den : 0<1+r+t := by linarith only [pr,pt]
      have em : m*(1+r+t)=r^2+r*t+t^2 := div_mul_cancel₀ _ den.ne'
      have lo : t^2<m := (lt_div_iff₀ den).mpr (by
        nlinarith only [mul_pos (add_pos pr pt) (sub_pos.mpr braid)])
      have hi : m<r := (div_lt_iff₀ den).mpr (by nlinarith only [braid])
      have build x (low : x^2<m) (up : m<x) : ∃ w∈Ioo (0:ℝ) 1,D x w 1=m := by
        have p := sub_pos.mpr (low.trans up); let w := (m-x^2)/(x-x^2)
        refine ⟨w,⟨div_pos (sub_pos.mpr low) p,(div_lt_one p).mpr (by linarith only [up])⟩,?_⟩
        dsimp only [D]; have eq : w*(x-x^2)=m-x^2 := div_mul_cancel₀ _ p.ne'; linear_combination eq
      obtain ⟨w,pw,ew⟩ := build r ((pow_lt_pow_left₀ rt pr.le (by decide : 2≠0)).trans lo) hi
      obtain ⟨v,pv,ev⟩ := build t lo (hi.trans rt)
      refine ⟨w,pw,v,pv,ew.trans ev.symm,?_⟩; rw [moment,moment t,ew,ev]
      linear_combination (r-t)*em
  · refine ⟨?_,fun w pw => pauseMixFiber r w ⟨pr,r1⟩ pw⟩
    intro w pw v pv h; obtain ⟨one,two⟩ := h
    have diff : r+r^2<t+t^2 := by nlinarith only [rt,pow_lt_pow_left₀ rt pr.le (by decide : 2≠0)]
    have var : 0<D r w 2-(D r w 1)^2 := by
      have id : D r w 2-(D r w 1)^2=w*(1-w)*(r-r^2)^2 := by dsimp only [D]; ring
      rw [id]; exact mul_pos (mul_pos pw.1 (sub_pos.mpr pw.2)) (sq_pos_of_pos (sub_pos.mpr sr))
    have m := (moment r w).symm.trans (two.trans (moment t v)); rw [←one] at m
    have id : D t v 3-D r w 3=((t+t^2)-(r+r^2))*(D r w 2-(D r w 1)^2) := by
      rw [next,next r,←one,←two]; linear_combination -(D r w 1)*m
    exact sub_pos.mp (id ▸ mul_pos (sub_pos.mpr diff) var)

end MathlibExt.Probability
