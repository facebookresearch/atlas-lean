/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Replication changes the minimax linear calibration rule at an explicit noise level.**
Estimate a bounded signal from a reading with unknown gain in $[l,h]$, $0<l<h$. For a
linear correction $a$, the squared bias at the worst signal magnitude has factor $K>0$ and
the averaged noise variance is $V>0$. The worst gain is always an endpoint. With high noise
the best correction shrinks toward zero using the low endpoint. Once $2V\le Kl(h-l)$ the
coefficient stays fixed at $2/(l+h)$: equally large errors at the two gains cannot be removed
by further replication. The risk still drops with noise but retains a positive bias floor.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (linear estimation with additive noise).
Proved here: the noise transition and minimax coefficient under unknown multiplicative gain.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem uncertain_gain_minimax_transition (l h K V : ℝ) (lp : 0 < l) (lh : l < h)
    (kp : 0 < K) (vp : 0 < V) :
    let R := fun a g : ℝ => V*a^2+K*(a*g-1)^2
    let W := fun a => max (R a l) (R a h); let m := 2/(l+h)
    let b := K*l/(V+K*l^2); let opt := min b m
    (∀ a : ℝ,∀ g∈Set.Icc l h,R a g≤W a) ∧ (∀ a : ℝ,W opt≤W a ∧ (W opt=W a ↔ a=opt)) ∧
      (2*V≤K*l*(h-l) ↔ opt=m) ∧ (2*V≤K*l*(h-l) →
        W opt=(4*V+K*(h-l)^2)/(l+h)^2) ∧ (K*l*(h-l)≤2*V → W opt=K*V/(V+K*l^2)) := by
  intro R W m b opt
  have hp := lp.trans lh; have sp := add_pos lp hp; have dl : 0<V+K*l^2 := by positivity
  have dh : 0<V+K*h^2 := by positivity
  have mp : 0<m := div_pos (by norm_num) sp
  have bp : 0<b := div_pos (mul_pos kp lp) dl
  have ch a : R a l-R a h=K*a*(h-l)*(2-(l+h)*a) := by dsimp only [R]; ring
  have low a (az : 0≤a) (am : a≤m) : W a=R a l := by
    apply max_eq_left; apply sub_nonneg.mp; rw [ch]
    have bd : a*(l+h)≤2 := (le_div_iff₀ sp).mp am
    exact mul_nonneg (mul_nonneg (mul_nonneg kp.le az) (sub_nonneg.mpr lh.le))
      (by linarith only [bd])
  have bm : m≤b ↔ 2*V≤K*l*(h-l) := by
    dsimp only [m,b]; rw [div_le_div_iff₀ sp dl]
    constructor <;> intro z <;> linarith only [z]
  have bh : K*h/(V+K*h^2)<m := by
    dsimp only [m]; rw [div_lt_div_iff₀ dh sp]
    nlinarith only [mul_pos (mul_pos kp hp) (sub_pos.mpr lh),vp]
  have square (g a : ℝ) (pos : 0<V+K*g^2) : R a g=K*V/(V+K*g^2)+(V+K*g^2)*(a-K*g/(V+K*g^2))^2 := by
    dsimp only [R]; field_simp; ring
  have strict a (ne : a≠opt) : W opt<W a := by
    rcases le_total b m with left|right
    · have eq : opt=b := min_eq_left left; rw [eq] at ne ⊢; rw [low b bp.le left]
      apply lt_of_lt_of_le _ (le_max_left _ _); rw [square l b dl,square l a dl]
      change _+_*(b-b)^2<_+_*(a-b)^2
      nlinarith only [mul_pos dl (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    · have eq : opt=m := min_eq_right right; rw [eq] at ne ⊢
      rcases lt_or_gt_of_ne ne with lt|gt
      · rw [low m mp.le le_rfl]; apply lt_of_lt_of_le _ (le_max_left _ _)
        rw [square l m dl,square l a dl]
        have z := mul_pos (sub_pos.mpr lt) (show 0<2*b-a-m by linarith only [lt,right])
        change _+_*(m-b)^2<_+_*(a-b)^2
        nlinarith only [mul_pos dl z]
      · have equal : R m l=R m h := by dsimp only [R,m]; field_simp; ring
        rw [low m mp.le le_rfl,equal]; apply lt_of_lt_of_le _ (le_max_right _ _)
        rw [square h m dh,square h a dh]
        let d := K*h/(V+K*h^2)
        have z := mul_pos (sub_pos.mpr gt) (show 0<a+m-2*d by linarith only [gt,bh])
        change _+_*(m-d)^2<_+_*(a-d)^2; nlinarith only [mul_pos dh z]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a g hg; let u := (h-g)/(h-l); let v := (g-l)/(h-l)
    have un : 0≤u := div_nonneg (sub_nonneg.mpr hg.2) (sub_pos.mpr lh).le
    have vn : 0≤v := div_nonneg (sub_nonneg.mpr hg.1) (sub_pos.mpr lh).le
    have uv : u+v=1 := by dsimp only [u,v]; field_simp; ring
    have diff : u*R a l+v*R a h-R a g=K*a^2*(g-l)*(h-g) := by dsimp only [u,v,R]; field_simp; ring
    have le := mul_nonneg (mul_nonneg (mul_nonneg kp.le (sq_nonneg a)) (sub_nonneg.mpr hg.1))
      (sub_nonneg.mpr hg.2)
    nlinarith only [diff,le,mul_le_mul_of_nonneg_left (show R a l≤W a from le_max_left _ _) un,
      mul_le_mul_of_nonneg_left (show R a h≤W a from le_max_right _ _) vn,
      congrArg (fun z : ℝ => z*W a) uv]
  · intro a; by_cases eq : a=opt
    · rw [eq]; simp
    · exact ⟨(strict a eq).le,iff_of_false (strict a eq).ne eq⟩
  · dsimp only [opt]; rw [min_eq_right_iff,bm]
  · intro z; rw [show opt=m from min_eq_right (bm.mpr z),low m mp.le le_rfl]
    dsimp only [R,m]; field_simp; ring
  · intro z; have le : b≤m := by dsimp only [b,m]; rw [div_le_div_iff₀ dl sp]; linarith only [z]
    rw [show opt=b from min_eq_left le,low b bp.le le,square l b dl]; dsimp only [b]; ring

end InformationTheory
