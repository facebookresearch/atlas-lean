/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Real Set

/-- **Three discordance rates recover the common shock in a pair of lifetimes.**
Each component must survive both its private clock and a common clock. The three clocks are
independent, with constant one-period survival factors. At times one, two and three only the
chance that exactly one component is alive is reported. If the common survival factor $s$ is
strictly positive and both private survival factors are strictly between zero and one, the readings
determine the common factor and the unordered private factors.
No simultaneous-death indicator or separate marginal histogram is needed.
The two algebraic branches for the joint survival are separated by the positive private risks.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330 (constant exponential rates).
Proved here: reconstruction from three unlabeled survival discordances under a shared shock.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem discordant_survival_shock_inverse (a b s : ℝ) (ha : a ∈ Ioo 0 1)
    (hb : b ∈ Ioo 0 1) (sp : 0 < s) :
    let D := fun (n : ℕ) (a b s : ℝ) => (s*a)^n+(s*b)^n-2*(s*a*b)^n
    let H := D 1 a b s/2; let K := D 2 a b s/2; let L := D 3 a b s/2
    let t := K/(2*H)-H; let J := t+sqrt ((3*H*t^2+3*H*K-2*H^3-L)/(3*H))
    let gap := sqrt (K-2*H*J-H^2); let u := H+J-gap; let v := H+J+gap
    0<H ∧ t<J ∧ J=s*a*b ∧ u=min (s*a) (s*b) ∧ v=max (s*a) (s*b) ∧
      u*v/J=s ∧ J/v=min a b ∧ J/u=max a b := by
  intro D H K L t J gap u v
  let w := s*a*b; let e := (s*a-s*b)/2
  have al : w<s*a := by
    dsimp only [w]; nlinarith only [mul_pos (mul_pos sp ha.1) (sub_pos.mpr hb.2)]
  have bl : w<s*b := by
    dsimp only [w]; nlinarith only [mul_pos (mul_pos sp hb.1) (sub_pos.mpr ha.2)]
  have mean : H+w=(s*a+s*b)/2 := by dsimp only [H,w,D]; ring
  have hp : 0<H := by linarith only [mean,al,bl]
  have second : K=2*H*w+H^2+e^2 := by dsimp only [K,H,w,e,D]; ring
  have third : L= -3*H*w^2+(3*K-6*H^2)*w+3*H*K-2*H^3 := by dsimp only [L,K,H,w,D]; ring
  have center : 2*H*t=K-2*H^2 := by dsimp only [t]; field_simp
  have wh : t<w := by
    apply lt_of_mul_lt_mul_left (a:=2*H) _ (by positivity)
    rw [center,second]; have p := mul_pos (sub_pos.mpr al) (sub_pos.mpr bl)
    dsimp only [e]; nlinarith only [p,congrArg (fun z : ℝ => z^2) mean,mean,
      congrArg (fun z : ℝ => z*w) mean]
  have sq : (3*H*t^2+3*H*K-2*H^3-L)/(3*H)=(w-t)^2 :=
    (div_eq_iff (by positivity)).mpr (by rw [third]; linear_combination 3*w*center)
  have joint : J=w := by dsimp only [J]; rw [sq,sqrt_sq (sub_nonneg.mpr wh.le)]; ring
  have diff : gap=|e| := by
    dsimp only [gap]; rw [joint,second,show 2*H*w+H^2+e^2-2*H*w-H^2=e^2 by ring,sqrt_sq_eq_abs]
  have low : u=min (s*a) (s*b) ∧ v=max (s*a) (s*b) := by
    dsimp only [u,v]; rw [joint,mean,diff]; dsimp only [e]; by_cases h : s*a≤s*b
    · rw [abs_of_nonpos (by linarith only [h]),min_eq_left h,max_eq_right h]; constructor <;> ring
    · rw [abs_of_nonneg (by linarith only [lt_of_not_ge h]),min_eq_right (le_of_not_ge h),
        max_eq_left (le_of_not_ge h)]; constructor <;> ring
  refine ⟨hp,joint ▸ wh,joint,low.1,low.2,?_⟩; rw [joint,low.1,low.2]; dsimp only [w]
  rcases le_total a b with l|l
  · have z := mul_le_mul_of_nonneg_left l sp.le
    rw [min_eq_left z,max_eq_right z,min_eq_left l,max_eq_right l]
    field_simp [ha.1.ne',hb.1.ne']; norm_num
  · have z := mul_le_mul_of_nonneg_left l sp.le
    rw [min_eq_right z,max_eq_left z,min_eq_right l,max_eq_left l]
    field_simp [ha.1.ne',hb.1.ne']; norm_num

end InformationTheory
