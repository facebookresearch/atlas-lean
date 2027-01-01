/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Three active laws, not just two endpoints, fix the center of a ternary tilt arc.**
Consider root probabilities proportional to $(r,\sqrt{22},1/r)$ with
$1\le(r+1/r)/2\le7$. Squared Hellinger loss decreases with the affinity, the inner
product of root probabilities. The unique law maximizing the worst affinity has masses
$(11/30,4/15,11/30)$. The neutral tilt and both extreme tilts attain its worst value;
all other tilts are strictly closer. A different center improves both extremes at
the cost of the neutral law, so optimizing over the two extreme tilts alone
gives the wrong optimum.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, specifies finite full-support probability
spaces. The minimax Hellinger center for a ternary tilted family is proved here. -/
theorem ternary_tilt_hellinger_center :
    let c := sqrt 22; let d := sqrt 24; let n := sqrt 60
    let D := fun x : ℝ => sqrt (4*x^2+20)
    let A := fun (u v w x e : ℝ) => (u*(x+e)+c*v+w*(x-e))/D x
    let H := 6*c/(n*d)
    (∀ x∈Icc (1:ℝ) 7,∀ e : ℝ,e^2=x^2-1 → H≤A (c/n) (4/n) (c/n) x e ∧
      (A (c/n) (4/n) (c/n) x e=H ↔ x=1 ∨ x=7)) ∧
      (∀ u v w : ℝ,u^2+v^2+w^2=1 →
        ((∀ x∈Icc (1:ℝ) 7,∀ e : ℝ,e^2=x^2-1 → H≤A u v w x e) ↔ (u,v,w)=(c/n,4/n,c/n))) ∧
      ∃ u v : ℝ,0<u ∧ 0<v ∧ 2*u^2+v^2=1 ∧ A u v u 1 0<H ∧ ∀ e,A u v u 7 e>H := by
  intro c d n D A H
  have pc : 0<c := by dsimp only [c]; positivity
  have pd : 0<d := by dsimp only [d]; positivity
  have pn : 0<n := by dsimp only [n]; positivity
  have cc : c^2=22 := sq_sqrt (by norm_num); have dd : d^2=24 := sq_sqrt (by norm_num)
  have nn : n^2=60 := sq_sqrt (by norm_num)
  have pos x : 0<D x := sqrt_pos.mpr (by positivity)
  have ds x : (D x)^2=4*x^2+20 := sq_sqrt (by positivity)
  have one : D 1=d := by dsimp only [D,d]; norm_num
  have seven : D 7=3*d := by
    apply (sq_eq_sq₀ (pos _).le (by positivity)).mp; nlinarith only [ds 7,dd]
  have best x (hx : x∈Icc (1:ℝ) 7) (e : ℝ) : H≤A (c/n) (4/n) (c/n) x e ∧
      (A (c/n) (4/n) (c/n) x e=H ↔ x=1 ∨ x=7) := by
    have value : A (c/n) (4/n) (c/n) x e=(c/n)*((2*x+4)/D x) := by dsimp only [A]; ring
    have edge : H=(c/n)*(6/d) := by dsimp only [H]; ring
    rw [value,edge,mul_le_mul_iff_right₀ (div_pos pc pn),mul_right_inj' (div_pos pc pn).ne',
      div_le_div_iff₀ pd (pos _),div_eq_div_iff (pos _).ne' pd.ne']
    have id : ((2*x+4)*d)^2-(6*D x)^2=48*(x-1)*(7-x) := by
      linear_combination (2*x+4)^2*dd-36*(ds x)
    have ph : 0≤(2*x+4)*d := mul_nonneg (by linarith only [hx.1]) pd.le
    have pl : 0≤6*D x := by have h := pos x; positivity
    refine ⟨(sq_le_sq₀ pl ph).mp (by
      nlinarith only [id,mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]),?_⟩
    rw [←sq_eq_sq₀ ph pl,←sub_eq_zero,id,mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero]
    simp [eq_comm]
  refine ⟨fun x h e _ => best x h e,?_,?_⟩
  · intro u v w norm; constructor
    · intro all; let E := sqrt 48; have sE : E^2=48 := sq_sqrt (by norm_num)
      have m := all 1 (by norm_num) 0 (by norm_num)
      have lo := all 7 (by norm_num) E (by norm_num; exact sE)
      have hi := all 7 (by norm_num) (-E) (by rw [neg_sq]; norm_num; exact sE)
      dsimp only [A,H] at m lo hi; rw [one,div_le_div_iff₀ (mul_pos pn pd) pd] at m
      rw [seven,div_le_div_iff₀ (mul_pos pn pd) (mul_pos (by norm_num) pd)] at lo hi
      have center : 6*c≤n*(u+c*v+w) := by apply (mul_le_mul_iff_left₀ pd).mp; linear_combination m
      have edge : 18*c≤n*(7*u+c*v+7*w) := by
        apply (mul_le_mul_iff_left₀ pd).mp; linear_combination (lo+hi)/2
      have support : 60≤n*(c*u+4*v+c*w) := by
        apply (mul_le_mul_iff_left₀ pc).mp
        nlinarith only [center,edge,cc,show n*c^2*(u+w)=22*n*(u+w) by rw [cc]; ring]
      have S : (n*u-c)^2+(n*v-4)^2+(n*w-c)^2≤0 := by
        nlinarith only [support,cc,nn,show n^2*(u^2+v^2+w^2)=60 by rw [norm,nn]; ring]
      have eqU : n*u=c := by
        nlinarith only [S,sq_nonneg (n*u-c),sq_nonneg (n*v-4),sq_nonneg (n*w-c)]
      have eqV : n*v=4 := by
        nlinarith only [S,sq_nonneg (n*u-c),sq_nonneg (n*v-4),sq_nonneg (n*w-c)]
      have eqW : n*w=c := by
        nlinarith only [S,sq_nonneg (n*u-c),sq_nonneg (n*v-4),sq_nonneg (n*w-c)]
      simp only [Prod.mk.injEq,eq_div_iff pn.ne']; exact ⟨by linarith,by linarith,by linarith⟩
    · intro eq; obtain ⟨rfl,rfl,rfl⟩ := (show _ ∧ _ ∧ _ by simpa only [Prod.mk.injEq] using eq)
      exact fun x hx e _ => (best _ hx e).1
  · let t := sqrt 120; have pp : 0<t := sqrt_pos.mpr (by norm_num)
    have tt : t^2=120 := sq_sqrt (by norm_num)
    have lo : 6*n<c*t := (sq_lt_sq₀ (by positivity) (by positivity)).mp (by
      rw [mul_pow,mul_pow,cc,tt,nn]; norm_num)
    have hi : 3*(c*t)<20*n := (sq_lt_sq₀ (by positivity) (by positivity)).mp (by
      rw [mul_pow,mul_pow,mul_pow,cc,tt,nn]; norm_num)
    refine ⟨7/t,c/t,by positivity,by positivity,?_,?_,?_⟩
    · field_simp; linear_combination cc-tt
    · dsimp only [A,H]; rw [one]; field_simp [pp.ne',pd.ne',pn.ne']; rw [cc]; linarith only [lo,hi]
    · intro e; dsimp only [A,H]; rw [seven]
      field_simp [pp.ne',pd.ne',pn.ne']; rw [cc]; linarith only [lo,hi]

end MathlibExt.Probability
