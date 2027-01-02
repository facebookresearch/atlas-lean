/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

/-- **Two trapezoidal error quantiles stop identifying the smaller width at a sharp threshold.**
For two independent uniform errors centred at zero, write the larger half-width as
$a>0$ and the smaller as $a r^2$ with $0<r\le1$. In units of $a$ the absolute error
of their sum has a trapezoidal
law: its CDF is linear up to $1-r^2$ and its remaining upper tail is quadratic. Observe
the radii at CDF levels $3/4$ and $15/16$. They identify $a$ in every case and identify
$r$ unless $r\le1/4$. In that regime every positive width ratio $r^2\le1/16$ gives the
same two readings. This includes the transition where the upper probe meets the corner.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 1.20, p. 29, describes a probability law by its density on
the cube. The two-quantile identification boundary for a continuous trapezoidal error law is
proved here. -/
theorem trapezoid_quantile_width (a b r s : ℝ) (pa : 0 < a) (pb : 0 < b)
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    let F := fun r x : ℝ => if x≤1-r^2 then x else 1-(1+r^2-x)^2/(4*r^2)
    let Q := fun r d : ℝ => if r≤d then 1-d^2 else 1+r^2-2*r*d
    let lo := fun r => Q r (1/2); let hi := fun r => Q r (1/4)
    (StrictMonoOn (F r) (Set.Icc 0 (1+r^2)) ∧
      ∀ d∈Set.Ioo (0:ℝ) 1,Q r d∈Set.Icc 0 (1+r^2) ∧ F r (Q r d)=1-d^2) ∧
      ((a*lo r=b*lo s ∧ a*hi r=b*hi s) ↔ a=b ∧ (r=s ∨ r≤1/4 ∧ s≤1/4)) := by
  intro F Q lo hi
  have mass d (dpos : d∈Set.Ioo (0:ℝ) 1) : F r (Q r d)=1-d^2 := by
    dsimp only [F,Q]; by_cases rd : r≤d
    · have eq := mul_nonneg (sub_nonneg.mpr rd) (add_pos hr.1 dpos.1).le
      rw [ite_eq_left rd,ite_eq_left (by nlinarith only [eq])]
    · have l := lt_of_not_ge rd
      rw [ite_eq_right rd,ite_eq_right (by nlinarith only [mul_pos hr.1 (sub_pos.mpr l)])]
      field_simp [hr.1.ne']; ring
  let x := fun r : ℝ => 1+r^2-r
  let y := fun r : ℝ => 1+r^2-r/2
  let low := fun r : ℝ => y r/(3/4)
  let high := fun r : ℝ => y r/x r
  let H := fun r : ℝ => hi r/lo r
  have pos z : 0<x z := by dsimp only [x]; nlinarith only [sq_nonneg (z-1/2)]
  have pl z : 0<lo z := by
    dsimp only [lo,Q]; split_ifs <;> dsimp only [x] at pos <;> nlinarith only [pos z]
  have flat z (h : z≤1/4) : H z=5/4 := by
    dsimp only [H,hi,lo,Q]; rw [ite_eq_left h,ite_eq_left (by linarith only [h])]; norm_num
  have mid z (h : 1/4≤z) (k : z≤1/2) : H z=low z := by
    dsimp only [H,hi,lo,Q,low,y]; rw [ite_eq_left k]; split_ifs with v
    · have eq := le_antisymm v h; rw [eq]; norm_num
    · ring
  have top z (h : 1/2≤z) : H z=high z := by
    dsimp only [H,hi,lo,Q,high,x,y]; rw [ite_eq_right (by linarith only [h] : ¬z≤1/4)]
    split_ifs with v
    · have eq := le_antisymm v h; rw [eq]; norm_num
    · ring
  have rise l h (lo : 1/4≤l) (lt : l<h) : low l<low h := by
    dsimp only [low,y]
    have v := mul_pos (sub_pos.mpr lt) (show 0<h+l-1/2 by linarith only [lo,lt])
    linarith only [v]
  have up l h (lo : 1/2≤l) (lt : l<h) (ub : h≤1) : high l<high h := by
    dsimp only [high]; apply (div_lt_div_iff₀ (pos l) (pos h)).mpr
    have lh : l*h<1 := by
      calc l*h ≤ l*1 := mul_le_mul_of_nonneg_left ub (by linarith only [lo])
           _ < 1 := by linarith only [lt,ub]
    dsimp only [x,y]; nlinarith only [mul_pos (sub_pos.mpr lt) (sub_pos.mpr lh)]
  have grow l h (start : 1/4≤l) (lt : l<h) (ub : h≤1) : H l<H h := by
    by_cases k : h≤1/2
    · rw [mid l start (lt.le.trans k),mid h (start.trans lt.le) k]; exact rise l h start lt
    by_cases j : 1/2≤l
    · rw [top l j,top h (j.trans lt.le)]; exact up l h j lt ub
    · have left : H l<H (1/2) := by
        rw [mid l start (le_of_not_ge j),mid (1/2) (by norm_num) le_rfl]
        exact rise _ _ start (lt_of_not_ge j)
      have right : H (1/2)<H h := by
        rw [top (1/2) le_rfl,top h (le_of_not_ge k)]; exact up _ _ le_rfl (lt_of_not_ge k) ub
      exact left.trans right
  have ordered l h (lt : l<h) (ub : h≤1) (eq : H l=H h) : h≤1/4 := by
    by_contra! no; by_cases k : 1/4≤l
    · exact (grow l h k lt ub).ne eq
    · rw [flat l (le_of_not_ge k),←flat (1/4) le_rfl] at eq
      exact (grow _ h le_rfl no ub).ne eq
  let tail := fun y : ℝ => 1-(1+r^2-y)^2/(4*r^2)
  have strict l h (v : l<h) (endp : h≤1+r^2) : tail l<tail h := by
    have sm : (1+r^2-h)^2<(1+r^2-l)^2 := by
      nlinarith only [mul_pos (sub_pos.mpr v) (show 0<2*(1+r^2)-l-h by linarith only [v,endp])]
    dsimp only [tail]
    exact sub_lt_sub_left (div_lt_div_of_pos_right sm (by have := hr.1; positivity)) _
  have corner : tail (1-r^2)=1-r^2 := by dsimp only [tail]; field_simp [hr.1.ne']; ring
  refine ⟨⟨?_,fun d hd => ⟨?_,mass d hd⟩⟩,⟨?_,?_⟩⟩
  · intro u hu v hv lt; dsimp only [F]
    by_cases e : v≤1-r^2
    · rw [ite_eq_left e,ite_eq_left (lt.le.trans e)]; exact lt
    by_cases k : u≤1-r^2
    · rw [ite_eq_left k,ite_eq_right e]; apply lt_of_le_of_lt k
      rw [←corner]; exact strict _ _ (lt_of_not_ge e) hv.2
    · rw [ite_eq_right k,ite_eq_right e]; exact strict _ _ lt hv.2
  · dsimp only [Q]; by_cases k : r≤d
    · rw [ite_eq_left k]; constructor
      · nlinarith only [mul_pos (sub_pos.mpr hd.2) (add_pos one_pos hd.1)]
      · nlinarith only [sq_nonneg d,sq_nonneg r]
    · rw [ite_eq_right k]; constructor
      · nlinarith only [sq_nonneg (r-d),mul_pos (sub_pos.mpr hd.2) (add_pos one_pos hd.1)]
      · nlinarith only [mul_pos hr.1 hd.1]
  · rintro ⟨v,w⟩; have eq : H r=H s := by
      dsimp only [H]; apply (div_eq_div_iff (pl r).ne' (pl s).ne').mpr
      apply mul_left_cancel₀ (mul_pos pa pb).ne'; linear_combination b*(lo s*w-hi s*v)
    by_cases same : r=s
    · rw [same] at v; exact ⟨mul_right_cancel₀ (pl s).ne' v,Or.inl same⟩
    · have cut : r≤1/4 ∧ s≤1/4 := by
        rcases lt_or_gt_of_ne same with l|l
        · have v' := ordered r s l hs.2 eq; exact ⟨l.le.trans v',v'⟩
        · have v' := ordered s r l hr.2 eq.symm; exact ⟨v',l.le.trans v'⟩
      dsimp only [lo,Q] at v
      rw [ite_eq_left (by linarith only [cut.1] : r≤1/2),
        ite_eq_left (by linarith only [cut.2] : s≤1/2)] at v
      exact ⟨by linarith only [v],Or.inr cut⟩
  · rintro ⟨rfl,h|⟨r1,s1⟩⟩
    · rw [h]; exact ⟨rfl,rfl⟩
    · dsimp only [lo,hi,Q]
      rw [ite_eq_left r1,ite_eq_left s1,ite_eq_left (by linarith only [r1] : r≤1/2),
        ite_eq_left (by linarith only [s1] : s≤1/2)]; exact ⟨rfl,rfl⟩

end MathlibExt.Probability
