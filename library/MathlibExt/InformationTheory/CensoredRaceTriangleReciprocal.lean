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

/-- **Censored race triangles have an invisible reciprocal clock setting at one anchor only.**
For independent exponential timers report a direction only if the later time is more than
$c>1$ times the earlier. A pair with true rate odds $u$ has reported directional odds
$F_c(u)=u(1+cu)/(u+c)$. On a triangle of true odds $t,u,tu$, read the multiplicative
inconsistency $1-F_c(tu)/(F_c(t)F_c(u))$ with an unknown common positive gain for that
anchor $t>1$. Two distinct sampled ratios above one are enough: any competing cutoff must
be the original cutoff or its reciprocal scaled by $t$. In the latter case a positive gain
matches the entire sweep, not merely those two ratios. Two distinct anchors remove that
ambiguity even if their gains are unrelated. The cutoff and its competitor both exceed one.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.21, p. 334, considers exponential observations.
Proved here: the one-anchor alias and two-anchor criterion for censored race inconsistency.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem censored_race_triangle_reciprocal (c C : ℝ) (cuts : 1 < c ∧ 1 < C) :
    let F := fun s u : ℝ => u*(1+s*u)/(u+s)
    let D := fun t s u : ℝ => 1-F s (t*u)/(F s t*F s u)
    let same := fun t u v : ℝ => ∃ G>0,D t c u=G*D t C u ∧ D t c v=G*D t C v
    (∀ t>1,∀ u>1,∀ v>u,(same t u v ↔ c=C ∨ c*C=t) ∧
      (same t u v → ∃ G>0,∀ z>1,D t c z=G*D t C z)) ∧
      ∀ t>1,∀ T>t,∀ u>1,∀ v>u,(same t u v ∧ same T u v ↔ c=C) := by
  intro F D same; obtain ⟨cp,Cp⟩ := cuts
  let X := fun t s : ℝ => s+t/s
  let Y := fun t u : ℝ => t*u+1/u
  let norm := fun t u : ℝ => (t-1)*(u-1)*(t*u-1)/u
  let gain := fun t s : ℝ => (s-1)/(1+t*s)
  have positive t s (tp : 1<t) (sp : 1<s) : 0<gain t s := div_pos (sub_pos.mpr sp) (by positivity)
  have np t u (tp : 1<t) (up : 1<u) : 0<norm t u := by
    have h:=one_lt_mul_of_lt_of_le tp up.le; exact div_pos
      (mul_pos (mul_pos (sub_pos.mpr tp) (sub_pos.mpr up)) (sub_pos.mpr h)) (zero_lt_one.trans up)
  have den t s u (tp : 1<t) (sp : 1<s) (up : 1<u) : 0<X t s+Y t u := by dsimp [X,Y]; positivity
  have formula t s u (tp : 1<t) (sp : 1<s) (up : 1<u) :
      D t s u=norm t u*(gain t s/(X t s+Y t u)) := by
    have t0:=zero_lt_one.trans tp; have s0:=zero_lt_one.trans sp; have u0:=zero_lt_one.trans up
    have d0 := den t s u tp sp up; dsimp only [X,Y] at d0
    dsimp only [D,F,norm,gain,X,Y]; field_simp [d0.ne']; ring
  have classify t (tp : 1<t) u (up : 1<u) v (uv : u<v) :
      (same t u v ↔ c=C ∨ c*C=t) ∧ (same t u v → ∃ G>0,∀ z>1,D t c z=G*D t C z) := by
    have vp:=up.trans uv; have u0:=zero_lt_one.trans up; have v0:=zero_lt_one.trans vp
    have eqX : X t c=X t C ↔ c=C ∨ c*C=t := by
      have c0:=zero_lt_one.trans cp; have C0:=zero_lt_one.trans Cp; dsimp only [X]; constructor
      · intro e; field_simp [c0.ne',C0.ne'] at e
        have z : (c-C)*(c*C-t)=0 := by linear_combination e
        exact (mul_eq_zero.mp z).imp sub_eq_zero.mp sub_eq_zero.mp
      · rintro (rfl|e); · rfl
        field_simp [c0.ne',C0.ne']; linear_combination (c-C)*e
    have all (e : X t c=X t C) : ∃ G>0,∀ z>1,D t c z=G*D t C z := by
      refine ⟨gain t c/gain t C,div_pos (positive _ _ tp cp) (positive _ _ tp Cp),?_⟩
      intro z zp; rw [formula _ _ _ tp cp zp,formula _ _ _ tp Cp zp,e]
      field_simp [(positive _ _ tp Cp).ne',(den _ _ _ tp Cp zp).ne']
    have pin (reads : same t u v) : X t c=X t C := by
      obtain ⟨G,Gp,a,b⟩ := reads
      have cancel z (zp : 1<z) (e : D t c z=G*D t C z) :
          gain t c*(X t C+Y t z)=(G*gain t C)*(X t c+Y t z) := by
        rw [formula _ _ _ tp cp zp,formula _ _ _ tp Cp zp,←mul_assoc,mul_comm G, mul_assoc] at e
        have f := mul_left_cancel₀ (np t z tp zp).ne' e
        rw [←mul_div_assoc] at f
        exact (div_eq_div_iff (den _ _ _ tp cp zp).ne' (den _ _ _ tp Cp zp).ne').mp f
      have eu:=cancel u up a; have ev:=cancel v vp b
      have sep : Y t u≠Y t v := by
        intro eq; dsimp only [Y] at eq; field_simp [u0.ne',v0.ne'] at eq
        have gt : 1<t*u*v := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le tp up.le) vp.le
        have z : (u-v)*(t*u*v-1)=0 := by linear_combination eq
        exact (mul_ne_zero (sub_ne_zero.mpr uv.ne) (sub_pos.mpr gt).ne') z
      have g : gain t c=G*gain t C := by
        apply mul_right_cancel₀ (sub_ne_zero.mpr sep); linear_combination eu-ev
      rw [←g] at eu; apply mul_left_cancel₀ (positive _ _ tp cp).ne'; linear_combination -eu
    refine ⟨⟨fun h => eqX.mp (pin h),?_⟩,fun h => all (pin h)⟩
    intro e; obtain ⟨G,gp,h⟩ := all (eqX.mpr e); exact ⟨G,gp,h u up,h v vp⟩
  refine ⟨classify,?_⟩; intro t tp T tT u up v uv
  rw [(classify t tp u up v uv).1,(classify T (tp.trans tT) u up v uv).1]
  constructor
  · rintro ⟨h|h,j|j⟩ <;> first | assumption | exact (tT.ne (h.symm.trans j)).elim
  · intro e; exact ⟨Or.inl e,Or.inl e⟩

end InformationTheory
