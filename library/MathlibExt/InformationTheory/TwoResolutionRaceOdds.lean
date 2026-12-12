/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Two clock resolutions identify unequal rates from untied race labels.**
Round the times of two independent exponential clocks with positive rates $\lambda,\mu$ down to
bins of known width $h>0$ and discard ties. Let $x=e^{\lambda h}-1$ and $y=e^{\mu h}-1$. The odds
favoring the first clock are $U=x/y$. At width $2h$ the odds become $V=x(2+x)/(y(2+y))$. When
$\lambda\ne\mu$, the two strict-win odds identify $y=2(V/U-1)/(U-V/U)$ and $x=Uy$, hence
$\lambda=\log(1+x)/h$ and $\mu=\log(1+y)/h$, and the ratio $V/U$ lies strictly between $1$ and $U$.
Equal rates instead give $U=V=V/U=1$ for every common rate. The width must be known: halving $h$
and doubling both rates gives the same odds.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330 (exponential observations at two rates).
Proved here: the strict-bin race odds and inversion from two resolutions.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_resolution_race_odds (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    let win := fun u v : ℝ => let a := 1/(1+u); let b := 1/(1+v)
      ∑' j : ℕ,(1-a)*b*(a*b)^j
    let odds := fun a b => win a b/win b a
    let U := odds x y; let V := odds (x*(2+x)) (y*(2+y)); let K := V/U
    U=x/y ∧ V=x*(2+x)/(y*(2+y)) ∧ (U=1 ↔ x=y) ∧ (x=y → V=1) ∧
      (x≠y → 2*(K-1)/(U-K)=y ∧ U*(2*(K-1)/(U-K))=x ∧
        ((1<K ∧ K<U) ∨ (U<K ∧ K<1))) := by
  intro win odds U V K
  have calcWin (u v : ℝ) (up : 0<u) (vp : 0<v) : win u v=u/(u+v+u*v) := by
    let a := 1/(1+u); let b := 1/(1+v)
    have aa : a∈Set.Ioo (0:ℝ) 1 := ⟨by dsimp [a]; positivity,
      (div_lt_one (by positivity : 0<1+u)).mpr (by linarith)⟩
    have bb : b∈Set.Ioo (0:ℝ) 1 := ⟨by dsimp [b]; positivity,
      (div_lt_one (by positivity : 0<1+v)).mpr (by linarith)⟩
    have lt : a*b<1 := (mul_lt_mul_of_pos_right aa.2 bb.1).trans_le (by simpa using bb.2.le)
    have gs := (hasSum_geometric_of_lt_one (mul_pos aa.1 bb.1).le lt).mul_left ((1-a)*b)
    change (∑' j : ℕ,(1-a)*b*(a*b)^j)=_; rw [gs.tsum_eq]; dsimp only [a,b]
    have pos : 0<u+v+u*v := by positivity
    have nz : 1-1/(1+u)*(1/(1+v))=(u+v+u*v)/((1+u)*(1+v)) := by field_simp; ring
    rw [nz]; field_simp; ring
  have oddsEq (u v : ℝ) (up : 0<u) (vp : 0<v) : odds u v=u/v := by
    dsimp only [odds]; rw [calcWin u v up vp,calcWin v u vp up]
    have pos : 0<u+v+u*v := by positivity
    rw [show v+u+v*u=u+v+u*v by ring]; field_simp
  have hU := oddsEq x y hx hy
  have hV := oddsEq (x*(2+x)) (y*(2+y)) (by positivity) (by positivity)
  have hu : U=x/y := hU; have hv : V=x*(2+x)/(y*(2+y)) := hV
  have two : 0<2+y := by positivity
  have cut : K=(2+x)/(2+y) := by dsimp only [K]; rw [hu,hv]; field_simp
  refine ⟨hu,hv,by rw [hu,div_eq_one_iff_eq hy.ne'],?_,?_⟩
  · rintro rfl; rw [hv,div_self (by positivity)]
  · intro ne
    have d : U-K=2*(x-y)/(y*(2+y)) := by rw [hu,cut]; field_simp; ring
    have n : K-1=(x-y)/(2+y) := by rw [cut]; field_simp; ring
    have nz := sub_ne_zero.mpr ne
    have inv : 2*(K-1)/(U-K)=y := by rw [n,d]; field_simp
    refine ⟨inv,by rw [inv,hu]; field_simp,?_⟩
    rcases lt_or_gt_of_ne ne with l|g
    · right; constructor
      · apply sub_neg.mp; rw [d]; exact div_neg_of_neg_of_pos (by linarith) (mul_pos hy two)
      · apply sub_neg.mp; rw [n]; exact div_neg_of_neg_of_pos (sub_neg.mpr l) two
    · left; constructor
      · apply sub_pos.mp; rw [n]; exact div_pos (sub_pos.mpr g) two
      · apply sub_pos.mp; rw [d]; exact div_pos (by linarith) (mul_pos hy two)

end InformationTheory
