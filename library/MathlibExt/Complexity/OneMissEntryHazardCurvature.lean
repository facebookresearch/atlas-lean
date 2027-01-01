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

/-- **Two probes miss the effect of selective entry into a waiting-time survey; three detect it.**
Given a fixed propensity $q$, misses are independent Bernoulli($q$) trials. Entrants mix
$\mathrm{Beta}(b,c-b)$ and that law conditioned on one preliminary miss with respective
weights $w$ and $1-w$, where $0<b<c$ and $0<w<1$. Put $e=bc/(wb+(1-w)c)$, so $b<e<c$.
After $t$ elapsed misses the continuation ratio is $(t+b)(t+e+1)/((t+c+1)(t+e))$.
The moment formula extends this ratio from integer durations to real $t≥0$. Every two distinct such
probes also fit direct entry with strictly positive beta shapes. No three distinct probes
fit direct entry, even if its two parameters are chosen after seeing all the readings.
The first four consecutive reciprocal hit hazards identify the pole of the entry correction
from the ratio of their successive second differences.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, specifies iid coordinates on a finite alphabet
with positive masses. The delayed entry hazard test is proved here. -/
theorem one_miss_entry_hazard_curvature (b e c : ℝ) (pb : 0 < b) (be : b < e) (ec : e < c) :
    let F := fun t : ℝ => 1/(1-(t+b)*(t+e+1)/((t+c+1)*(t+e)))
    let u := e+(e-b)/(c-b)
    (∀ x y : ℝ,0≤x → x<y → ∃ A B : ℝ,0<A ∧ A<B ∧ F x=(x+B)/A ∧ F y=(y+B)/A) ∧
      (∀ x y z : ℝ,0≤x → x<y → y<z → (F z-F y)/(z-y)<(F y-F x)/(y-x)) ∧
        (F 2-2*F 1+F 0)/(F 3-2*F 2+F 1)=(u+3)/u := by
  intro F u; let d := c-b; have pe := pb.trans be; have pc := pe.trans ec
  have pd : 0<d := sub_pos.mpr (be.trans ec)
  have eu : e<u := lt_add_of_pos_right _ (div_pos (sub_pos.mpr be) pd)
  have uc : u<c+1 := by
    dsimp only [u]; have f : (e-b)/(c-b)<1 := (div_lt_one pd).mpr (by linarith only [ec])
    linarith only [f,ec]
  have pu := pe.trans eu; let k := (c+1-u)*(u-e); have pk : 0<k :=
    mul_pos (sub_pos.mpr uc) (sub_pos.mpr eu)
  have idu : d*u=d*e+(e-b) := by
    dsimp only [u]; rw [mul_add,mul_div_cancel₀ _ pd.ne']
  have split t (pt : 0≤t) : F t=(t+c+1+e-u-k/(t+u))/d := by
    have h : (t+c+1)*(t+e)-(t+b)*(t+e+1)=d*(t+u) := by
      dsimp only [d] at idu ⊢; linear_combination -idu
    have v : 0<t+u := add_pos_of_nonneg_of_pos pt pu
    have w : 0<(t+c+1)*(t+e) := by positivity
    dsimp only [F]; rw [one_sub_div w.ne', h,one_div_div]
    apply (div_eq_div_iff (mul_pos pd v).ne' pd.ne').mpr
    have eq : k/(t+u)*(t+u)=k := div_mul_cancel₀ _ v.ne'
    dsimp only [k] at eq ⊢; linear_combination d*eq
  let S := fun x y : ℝ => (1+k/((u+x)*(u+y)))/d
  have slope x y (px : 0≤x) (py : 0≤y) : F y-F x=(y-x)*S x y := by
    rw [split _ px,split _ py]; dsimp only [S]
    field_simp [(add_pos_of_nonneg_of_pos px pu).ne',(add_pos_of_nonneg_of_pos py pu).ne',
      (add_pos_of_pos_of_nonneg pu px).ne',(add_pos_of_pos_of_nonneg pu py).ne',pd.ne']; ring
  have sdec x y z (hx : 0≤x) (xy : x<y) (yz : y<z) : S y z<S x y := by
    have hy := hx.trans xy.le; have hz := hy.trans yz.le
    dsimp only [S]; apply (div_lt_div_iff_of_pos_right pd).mpr; apply add_lt_add_right
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_pos (mul_pos pk (add_pos_of_pos_of_nonneg pu hy))
      (sub_pos.mpr (xy.trans yz))]
  have s0 : 1<F 0 := by
    dsimp only [F]; norm_num only [zero_add]; have den : 0<(c+1)*e := by positivity
    have pos : 0<1-b*(e+1)/((c+1)*e) := by
      apply sub_pos.mpr; apply (div_lt_one den).mpr
      nlinarith only [mul_pos pe (sub_pos.mpr (be.trans ec)),be]
    apply (lt_div_iff₀ pos).mpr; rw [one_mul]
    exact sub_lt_self _ (div_pos (mul_pos pb (add_pos pe zero_lt_one)) den)
  refine ⟨?_,?_,?_⟩
  · intro x y hx xy; have hy := hx.trans xy.le
    let s := S x y; have ps : 0<s := by dsimp only [s,S]; positivity
    let v := F x-x*s; have pv : 1<v := by
      rcases eq_or_lt_of_le hx with eq|gt
      · subst x; simpa only [v,zero_mul,sub_zero] using s0
      · have h := slope 0 x le_rfl hx; rw [sub_zero] at h
        have less := sdec 0 x y le_rfl gt xy
        dsimp only [v,s]; nlinarith only [h,s0,mul_lt_mul_of_pos_left less gt]
    refine ⟨1/s,v/s,one_div_pos.mpr ps,(div_lt_div_iff_of_pos_right ps).mpr pv,?_,?_⟩
    · dsimp only [v]; field_simp [ps.ne']; ring
    · have h := slope _ _ hx hy; change F y-F x=(y-x)*s at h
      dsimp only [v]; field_simp [ps.ne']; nlinarith only [h,mul_pos ps ps]
  · intro x y z hx xy yz; rw [slope _ _ (hx.trans xy.le) (hx.trans (xy.trans yz).le),
      slope _ _ hx (hx.trans xy.le),mul_div_cancel_left₀ _ (sub_ne_zero.mpr yz.ne'),
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr xy.ne')]; exact sdec _ _ _ hx xy yz
  · let diff := fun t : ℝ => -2*k/(d*(u+t)*(u+t+1)*(u+t+2))
    have calcD t (pt : 0≤t) : F (t+2)-2*F (t+1)+F t=diff t := by
      have p1 : 0≤t+1 := by positivity
      have p2 : 0≤t+2 := by positivity
      have a := slope t (t+1) pt p1; have b := slope (t+1) (t+2) p1 p2
      dsimp only [diff,S] at *
      rw [show t+1-t=1 by ring,one_mul] at a; rw [show t+2-(t+1)=1 by ring,one_mul] at b
      rw [show F (t+2)-2*F (t+1)+F t=(F (t+2)-F (t+1))-(F (t+1)-F t) by ring,b,a]
      have v : 0<u+t := add_pos_of_pos_of_nonneg pu pt
      field_simp [show 0<u+(t+1) by positivity,show 0<u+(t+2) by positivity]; ring
    have a := calcD 0 le_rfl; have b := calcD 1 (by norm_num)
    norm_num only [zero_add,one_add_one_eq_two] at a b
    rw [a,b]; dsimp only [diff]
    field_simp [pd.ne',pk.ne',pu.ne',show 0<u+1 by positivity,show 0<u+2 by positivity]; ring

end MathlibExt.Probability
