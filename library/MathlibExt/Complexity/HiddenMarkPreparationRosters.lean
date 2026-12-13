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

private theorem twoWaitingModes (a b A B w W : ℝ) (ab : b < a) (AB : B < A)
    (pw : w ∈ Ioo (0 : ℝ) 1) :
    let m := fun a b w (k : ℕ) => w*a^k+(1-w)*b^k
    (∀ k∈[1,2,3],m a b w k=m A B W k) → a=A ∧ b=B ∧ w=W := by
  intro m obs; have l := obs 1 (by simp); have q := obs 2 (by simp); have t := obs 3 (by simp)
  have recur x y p : m x y p 3-m x y p 2*m x y p 1=(x+y)*(m x y p 2-(m x y p 1)^2) := by
    dsimp only [m]; ring
  have nz : m a b w 2-(m a b w 1)^2≠0 := by
    have eq : m a b w 2-(m a b w 1)^2=w*(1-w)*(a-b)^2 := by dsimp only [m]; ring
    rw [eq]; positivity [pw.1,sub_pos.mpr pw.2,sub_pos.mpr ab]
  have e := recur A B W; rw [←l,←q,←t] at e
  have sum := mul_right_cancel₀ nz ((recur a b w).symm.trans e)
  have prod x y p : x*y=(x+y)*m x y p 1-m x y p 2 := by dsimp only [m]; ring
  have pp : a*b=A*B := by rw [prod a b w,prod A B W,sum,l,q]
  have z : (a-A)*(a-B)=0 := by linear_combination a*sum-pp
  rcases mul_eq_zero.mp z with u|u
  · have v := sub_eq_zero.mp u; have s : b=B := by linarith only [sum,u]
    rw [←v,←s] at l; dsimp only [m] at l
    exact ⟨v,s,mul_right_cancel₀ (sub_pos.mpr ab).ne' (by linear_combination l)⟩
  · exfalso; linarith only [ab,AB,sum,u]

/-- **Three anonymous first-return windows constrain, but need not fix, the label count.**
Each label has one of two positive masses $x<y<1$, both present. A marked label was chosen
from the source with probability $s\in[0,1]$, otherwise uniformly over names. Subsequent iid
draws, independent of the marked label and its preparation, follow the source until the mark
returns. The probabilities of still waiting after one,
two and three draws fix both masses and the mark's probability $0<h<1$ of lying at the lower
mass. For any proposed positive integer multiplicities $k,l$ with $kx+ly=1$, and $n=k+l$,
a seed preparation fits exactly when $1/(hx+(1-h)y)\le n\le h/x+(1-h)/y$. The preparation is
unique for each feasible roster, including at either endpoint. No mark identity or uniform
choice fraction is supplied. Algebraically only positivity and ordering are needed for the
reference masses; the three-window comparison only needs the rival masses ordered.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate draws.
The preparation and roster ambiguity in the anonymous return experiment are derived here. -/
theorem hidden_mark_preparation_rosters (x y h : ℝ) (px : 0 < x) (xy : x < y)
    (ph : h ∈ Ioo (0 : ℝ) 1) :
    let wait := fun x y h (j : ℕ) => h*(1-x)^j+(1-h)*(1-y)^j
    (∀ X Y H : ℝ,X<Y → (∀ j∈[1,2,3],wait x y h j=wait X Y H j) → x=X ∧ y=Y ∧ h=H) ∧
      ∀ k l : ℕ,0<k → 0<l → (k:ℝ)*x+l*y=1 → let n := (k:ℝ)+l
        let prep := fun s : ℝ => s*((k:ℝ)*x)+(1-s)*((k:ℝ)/n)
        ((∃ s∈Icc (0:ℝ) 1,prep s=h) ↔ 1/(h*x+(1-h)*y)≤n ∧ n≤h/x+(1-h)/y) ∧
          ∀ s S : ℝ,prep s=h → prep S=h → s=S := by
  intro wait; constructor
  · intro X Y H XY ob
    obtain ⟨u,v,t⟩ := twoWaitingModes (1-x) (1-y) (1-X) (1-Y) h H
      (by linarith only [xy]) (by linarith only [XY]) ph ob
    exact ⟨by linarith only [u],by linarith only [v],t⟩
  · intro k l pk pl tot n prep
    have k0 : 0<(k:ℝ) := by exact_mod_cast pk
    have l0 : 0<(l:ℝ) := by exact_mod_cast pl
    have n0 : 0<n := add_pos k0 l0; have py := px.trans xy
    have diff : (k:ℝ)*(y-x)=n*y-1 := by dsimp only [n]; linear_combination -tot
    have tilt : (k:ℝ)*x<(k:ℝ)/n := (lt_div_iff₀ n0).mpr (by
      dsimp only [n]; nlinarith only [mul_pos k0 (mul_pos l0 (sub_pos.mpr xy)),
        (congrArg ((k:ℝ)*·) tot)])
    let a := (k:ℝ)*x; let b := (k:ℝ)/n
    have convex : (∃ s∈Icc (0:ℝ) 1,prep s=h) ↔ a≤h ∧ h≤b := by
      constructor
      · rintro ⟨s,hs,e⟩; change s*a+(1-s)*b=h at e
        constructor <;> nlinarith only [e,mul_nonneg hs.1 (sub_nonneg.mpr tilt.le),
          mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr tilt.le)]
      · rintro ⟨lo,up⟩; let s := (b-h)/(b-a); have den : 0<b-a := sub_pos.mpr tilt
        refine ⟨s,⟨div_nonneg (sub_nonneg.mpr up) den.le,(div_le_one den).mpr (by linarith)⟩,?_⟩
        have eq : s*(b-a)=b-h := div_mul_cancel₀ _ den.ne'
        change s*a+(1-s)*b=h; linear_combination -eq
    have d0 := sub_pos.mpr xy
    have mean : 0<h*x+(1-h)*y := add_pos (mul_pos ph.1 px) (mul_pos (sub_pos.mpr ph.2) py)
    have upper : n≤h/x+(1-h)/y ↔ a≤h := by
      have eq : (h/x+(1-h)/y-n)*(x*y)=(h-a)*(y-x) := by
        dsimp only [a]; field_simp [px.ne',py.ne']; linear_combination x*diff
      calc
        _ ↔ 0≤(h/x+(1-h)/y-n)*(x*y) := by
          rw [mul_nonneg_iff_left_nonneg_of_pos (mul_pos px py),sub_nonneg]
        _ ↔ 0≤(h-a)*(y-x) := by rw [eq]
        _ ↔ _ := by rw [mul_nonneg_iff_left_nonneg_of_pos d0,sub_nonneg]
    have lower : 1/(h*x+(1-h)*y)≤n ↔ h≤b := by
      rw [div_le_iff₀ mean]; change 1≤n*(h*x+(1-h)*y) ↔ h≤(k:ℝ)/n
      rw [le_div_iff₀ n0]
      have e : n*(h*x+(1-h)*y)-1=((k:ℝ)-h*n)*(y-x) := by linear_combination -diff
      rw [←sub_nonneg,e,mul_nonneg_iff_left_nonneg_of_pos d0,sub_nonneg]
    refine ⟨by rw [convex,lower,upper,and_comm],?_⟩
    intro s S e E; dsimp only [prep] at e E
    apply mul_right_cancel₀ (sub_ne_zero.mpr tilt.ne); linear_combination e-E

end MathlibExt.Probability
