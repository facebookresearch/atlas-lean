/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace InformationTheory

private noncomputable def cellLoss (a b h y : ℝ) : ℝ :=
  a^3 + (1-a-b)^3 + b^3 + 12*(1-h)*(a*(a/2-y)^2 + b*(1-b/2-y)^2)

private theorem outer_parts {a b h y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b ≤ 1)
    (hne : 0 < a + b) :
    let s := a+b
    let t := 4*a*b/s^2
    let c := (a*(a/2)+b*(1-b/2))/s
    0 ≤ t ∧ t ≤ 1 ∧ (t=0 ↔ a=0 ∨ b=0) ∧ (t=1 ↔ a=b) ∧
      cellLoss a b h y = (1-t)*(1/4 + 3*(s-1/2)^2) +
        t*(1-8*h/9 + h*(2-3*s/4)*(s-2/3)^2) + 12*(1-h)*s*(y-c)^2 ∧
      0 < 2-3*s/4 := by
  dsimp only
  have hp : 0 < (a+b)^2 := sq_pos_of_pos hne
  refine ⟨div_nonneg (by positivity) hp.le, (div_le_one hp).2 (by nlinarith [sq_nonneg (a-b)]),
    ?_, ?_, ?_, by linarith⟩
  · rw [div_eq_zero_iff]; simp [hne.ne', mul_eq_zero]
  · rw [div_eq_one_iff_eq hp.ne']; constructor
    · intro e
      by_contra h
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h)]
    · rintro rfl; ring
  · unfold cellLoss; field_simp [hne.ne']; ring

/-- **When a missing outer label collapses a three-cell quantizer.**
A uniform point of $[0,1]$ is assigned to three intervals in order. The outer intervals have
lengths $a,b\ge0$ with $a+b\le1$. The middle report always arrives. An outer report names its
side with probability $0<h<1$; otherwise it reports only that the point is in an outer cell.
Known cells use their midpoints; $y$ is any real reconstruction for the unnamed report. The
least mean squared error, multiplied by twelve, is $\min(1/4,1-8h/9)$. Equality requires
one outer interval of length zero and the other of length $1/2$ when $h<27/32$, or three
equal cells when $h>27/32$. At the boundary both families, and only those, minimize the loss.
In each case $y$ must be the mean of the unnamed report.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, §24.1, pp. 477–479, for scalar reconstruction with quadratic distortion.
Proved here: the outer-label erasure transition and all equality cases, including collapse.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem outer_label_erasure_cell_collapse {a b h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a + b ≤ 1) (hl : 0 < h) (hu : h < 1) (y : ℝ) :
    let loss := a^3 + (1-a-b)^3 + b^3 + 12*(1-h)*(a*(a/2-y)^2 + b*(1-b/2-y)^2)
    let v : ℝ := min (1/4) (1-8*h/9)
    v ≤ loss ∧ (loss = v ↔ y=(a*(a/2)+b*(1-b/2))/(a+b) ∧
      ((h ≤ 27/32 ∧ (a=0 ∨ b=0) ∧ a+b=1/2) ∨ (27/32 ≤ h ∧ a=1/3 ∧ b=1/3))) := by
  dsimp only
  by_cases hz : a+b=0
  · obtain rfl : a=0 := by linarith
    obtain rfl : b=0 := by linarith
    have hm : min (1/4:ℝ) (1-8*h/9) ≤ 1/4 := min_le_left _ _
    norm_num; linarith only [hm]
  let s := a+b
  let t := 4*a*b/s^2
  let c := (a*(a/2)+b*(1-b/2))/s
  let v : ℝ := min (1/4) (1-8*h/9)
  have sp : 0 < s := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hz)
  obtain ⟨ht,tu,t0,t1,eqn,coef⟩ := outer_parts (h:=h) (y:=y) ha hb hs sp
  change cellLoss a b h y = (1-t)*(1/4+3*(s-1/2)^2) +
    t*(1-8*h/9+h*(2-3*s/4)*(s-2/3)^2) + 12*(1-h)*s*(y-c)^2 at eqn
  change 0 ≤ t at ht; change t ≤ 1 at tu; change 0 < 2-3*s/4 at coef
  have hB : 0 ≤ 1/4-v := sub_nonneg.mpr (min_le_left _ _)
  have hS : 0 ≤ 1-8*h/9-v := sub_nonneg.mpr (min_le_right _ _)
  have hA : 0 ≤ 1/4-v+3*(s-1/2)^2 := by positivity
  have hD : 0 ≤ 1-8*h/9-v+h*(2-3*s/4)*(s-2/3)^2 := by positivity
  have e : cellLoss a b h y - v = (1-t)*(1/4-v+3*(s-1/2)^2) +
      t*(1-8*h/9-v+h*(2-3*s/4)*(s-2/3)^2) + 12*(1-h)*s*(y-c)^2 := by rw [eqn]; ring
  have eA := mul_nonneg (sub_nonneg.mpr tu) hA
  have eD := mul_nonneg ht hD
  have kp : 0 < 12*(1-h)*s := by positivity
  have eY := mul_nonneg kp.le (sq_nonneg (y-c))
  change v ≤ cellLoss a b h y ∧ (cellLoss a b h y = v ↔ _)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro he
    have y0 : 12*(1-h)*s*(y-c)^2=0 := by linarith
    have yc : y=c := by simpa [kp.ne', sub_eq_zero] using y0
    have A0 : (1-t)*(1/4-v+3*(s-1/2)^2)=0 := by linarith
    have D0 : t*(1-8*h/9-v+h*(2-3*s/4)*(s-2/3)^2)=0 := by linarith
    have aa (nt : t ≠ 1) : s=1/2 ∧ h≤27/32 := by
      have z := (mul_eq_zero.mp A0).resolve_left (sub_ne_zero.mpr (Ne.symm nt))
      have ss : (s-1/2)^2=0 := by linarith [sq_nonneg (s-1/2)]
      have vv : v=1/4 := by linarith
      exact ⟨by simpa [sub_eq_zero] using ss, by linarith⟩
    have dd (nt : t ≠ 0) : s=2/3 ∧ 27/32≤h := by
      have z := (mul_eq_zero.mp D0).resolve_left nt
      have pos := mul_pos hl coef
      have sq := sq_nonneg (s-2/3)
      have zz : h*(2-3*s/4)*(s-2/3)^2=0 := by linarith [mul_nonneg pos.le sq]
      have ss : s=2/3 := by simpa [pos.ne', sub_eq_zero] using zz
      exact ⟨ss, by linarith⟩
    refine ⟨yc, ?_⟩
    by_cases tzero : t=0
    · obtain ⟨v1,v2⟩ := aa (by linarith)
      exact Or.inl ⟨v2,t0.mp tzero,v1⟩
    · obtain ⟨v1,v2⟩ := dd tzero
      have tone : t=1 := by by_contra bad; linarith [(aa bad).1]
      have ab := t1.mp tone
      dsimp [s] at v1
      exact Or.inr ⟨v2,by linarith,by linarith⟩
  · rintro ⟨yc, hcase⟩
    change y=c at yc
    rw [eqn,yc,sub_self]; rcases hcase with ⟨hh,ab,ss⟩ | ⟨hh,ha',hb'⟩
    · have tt : t=0 := t0.mpr ab
      change s=1/2 at ss
      rw [tt,ss]; dsimp only [v]; rw [min_eq_left (by linarith : (1:ℝ)/4≤1-8*h/9)]; ring
    · have tt : t=1 := t1.mpr (ha'.trans hb'.symm)
      have ss : s=2/3 := by dsimp [s]; linarith
      rw [tt,ss]; dsimp only [v]; rw [min_eq_right (by linarith : 1-8*h/9≤(1:ℝ)/4)]; ring

end InformationTheory
