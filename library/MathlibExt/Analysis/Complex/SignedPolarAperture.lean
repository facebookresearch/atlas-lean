/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Images of disks under the signed polar map

For the signed polar map $(r,\theta)\mapsto r(\cos\theta+i\sin\theta)$, a nonzero target
fixes the absolute radius and the angle modulo $\pi$. This gives the least angular displacement
from any chosen angle and determines exactly which centered target disks fit inside the image
of a Euclidean parameter disk centered on the zero-radius axis.
-/

public section

open Set Metric Real

namespace SignedPolarAperture

local notation "P" => Complex.polarCoord.symm
local notation "gap" => (fun (c : ℝ) (z : ℂ) => ‖((Complex.arg z - c : ℝ) : AddCircle π)‖)
local notation "cost" => (fun (c : ℝ) (p : ℝ × ℝ) => (Prod.fst p) ^ 2 + (Prod.snd p - c) ^ 2)

private theorem coords (r t : ℝ) : (P (r, t)).re = r * cos t ∧ (P (r, t)).im = r * sin t := by
  simp [Complex.polarCoord_symm_apply, -Complex.ofReal_cos, -Complex.ofReal_sin]

private theorem angle_eq (u v : ℝ) : (u : AddCircle π) = (v : AddCircle π) ↔ sin (u - v) = 0 := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff, sin_eq_zero_iff]
  simp only [zsmul_eq_mul]

private theorem fiber {z : ℂ} (hz : z ≠ 0) (t : ℝ) :
    (∃ r : ℝ, P (r, t) = z) ↔ (t : AddCircle π) = (z.arg : AddCircle π) := by
  rw [angle_eq]; constructor
  · rintro ⟨r, he⟩
    have hc := (coords r t).1; have hs := (coords r t).2; rw [he] at hc hs
    apply (mul_eq_zero.mp (show ‖z‖ * sin (t - z.arg) = 0 by
      rw [sin_sub]; calc
        _ = sin t * (‖z‖ * cos z.arg) - cos t * (‖z‖ * sin z.arg) := by ring
        _ = 0 := by rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, hc, hs]; ring
      )).resolve_left
    exact norm_ne_zero_iff.mpr hz
  · intro hs
    let d := t - z.arg
    have hd : sin d = 0 := hs
    have hsq : cos d ^ 2 = 1 := by simpa [hd] using sin_sq_add_cos_sq d
    refine ⟨‖z‖ * cos d, Complex.ext ?_ ?_⟩
    · rw [(coords _ _).1, ← Complex.norm_mul_cos_arg z, show t = z.arg + d by dsimp [d]; ring,
        cos_add, hd]; linear_combination ‖z‖ * cos z.arg * hsq
    · rw [(coords _ _).2, ← Complex.norm_mul_sin_arg z, show t = z.arg + d by dsimp [d]; ring,
        sin_add, hd]; linear_combination ‖z‖ * sin z.arg * hsq

/-- **Least angular displacement in a signed polar fiber.**
Let $c\in\mathbb R$ be the center angle, let $z\ne0$, and let
$P(r,\theta)=r(\cos\theta+i\sin\theta)$ allow real radii of either sign.
The least $|\theta-c|$ among all representations $P(r,\theta)=z$ equals the distance of
$\arg z-c$ from $\pi\mathbb Z$, measured by its quotient norm in $\mathbb R/\pi\mathbb Z$.
The least displacement is attained.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.5, Exercise
8.5.8(d), p. 59, asks for surjectivity and an infinite fiber over every target, including zero.
The least-displacement formula for nonzero targets is derived here. -/
theorem least_angle (c : ℝ) {z : ℂ} (hz : z ≠ 0) :
    IsLeast ((fun p : ℝ × ℝ => |p.2 - c|) '' {p | P p = z}) (gap c z) := by
  let k := round (π⁻¹ * (z.arg - c))
  let t := z.arg - (k : ℝ) * π
  have ht : sin (t - z.arg) = 0 := by
    rw [show t - z.arg = -((k : ℝ) * π) by dsimp [t]; ring, sin_neg, sin_int_mul_pi, neg_zero]
  obtain ⟨r, hr⟩ := (fiber hz t).mpr ((angle_eq ..).mpr ht)
  refine ⟨⟨(r, t), hr, ?_⟩, ?_⟩
  · change |t - c| = ‖((z.arg - c : ℝ) : AddCircle π)‖
    rw [AddCircle.norm_eq]; congr 1; dsimp [t, k]; ring
  · rintro _ ⟨⟨r, t⟩, hp, rfl⟩
    have he := (fiber hz t).mp ⟨r, hp⟩
    change ‖((z.arg - c : ℝ) : AddCircle π)‖ ≤ |t - c|
    rw [AddCircle.coe_sub, ← he, ← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm (m := t - c)

private theorem radius_sq {p : ℝ × ℝ} {z : ℂ} (he : P p = z) : p.1 ^ 2 = ‖z‖ ^ 2 := by
  rw [← he, Complex.norm_polarCoord_symm, sq_abs]

/-- **Exact image test for Euclidean disks at the zero-radius polar axis.**
Fix a center angle $c\in\mathbb R$ and a radius $R>0$. Consider the open and closed Euclidean
parameter disks of radius $R$ about $(0,c)$. Both signed polar images contain zero.
A nonzero $z$ lies in the open disk's image
exactly when $\|z\|^2+\delta^2<R^2$, where $\delta$ is the distance from $\arg z-c$ to
$\pi\mathbb Z$. For the closed disk the inequality is nonstrict.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.5, Exercise
8.5.8(e), p. 59, poses the failure of openness and suggests testing a small rectangle. These
exact Euclidean disk images are derived here. -/
theorem disk_images (c : ℝ) {R : ℝ} (hR : 0 < R) (z : ℂ) :
    (z ∈ P '' {p | cost c p < R ^ 2} ↔ z = 0 ∨ ‖z‖ ^ 2 + (gap c z) ^ 2 < R ^ 2) ∧
    (z ∈ P '' {p | cost c p ≤ R ^ 2} ↔ z = 0 ∨ ‖z‖ ^ 2 + (gap c z) ^ 2 ≤ R ^ 2) := by
  by_cases hz : z = 0
  · subst z; simp only [true_or, iff_true]; have he : P (0, c) = 0 := by simp
    exact ⟨⟨(0, c), by change 0 ^ 2 + (c - c) ^ 2 < R ^ 2; nlinarith, he⟩,
      ⟨(0, c), by change 0 ^ 2 + (c - c) ^ 2 ≤ R ^ 2; nlinarith, he⟩⟩
  simp only [hz, false_or]
  obtain ⟨p, hp, hmin⟩ := (least_angle c hz).1
  have hcost : cost c p = ‖z‖ ^ 2 + (gap c z) ^ 2 := by
    change |p.2 - c| = ‖((z.arg - c : ℝ) : AddCircle π)‖ at hmin
    dsimp only; rw [radius_sq hp, ← hmin, sq_abs]
  have lb (q : ℝ × ℝ) (hq : P q = z) : ‖z‖ ^ 2 + (gap c z) ^ 2 ≤ cost c q := by
    have h := (least_angle c hz).2 (show |q.2 - c| ∈ _ from ⟨q, hq, rfl⟩)
    dsimp only; rw [radius_sq hq, ← sq_abs (q.2 - c)]
    exact add_le_add_right (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _ ) |>.mpr h) _
  exact ⟨⟨fun ⟨q, hq, he⟩ => (lb q he).trans_lt hq, fun h => ⟨p, hcost.trans_lt h, hp⟩⟩,
    ⟨fun ⟨q, hq, he⟩ => (lb q he).trans hq, fun h => ⟨p, hcost.trans_le h, hp⟩⟩⟩

/-- **Sharp aperture for a polar disk to cover a centered target disk.**
Fix a center angle $c\in\mathbb R$ and radii $R,s>0$. Under the signed polar map, the image
of the open Euclidean parameter disk of radius $R$ about $(0,c)$ contains the entire open
target disk of radius $s$ about zero if and only if $s^2+(\pi/2)^2\le R^2$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.5, Exercise
8.5.8(e), p. 59, asks why signed polar coordinates do not give an open map. The sharp radius
test for open Euclidean disks is derived here. -/
theorem covers_disk_iff (c : ℝ) {s R : ℝ} (hs : 0 < s) (hR : 0 < R) :
    ball (0 : ℂ) s ⊆ P '' {p | cost c p < R ^ 2} ↔ s ^ 2 + (π / 2) ^ 2 ≤ R ^ 2 := by
  constructor
  · intro h
    have sub : Ioo 0 s ⊆ {t : ℝ | t ^ 2 + (π / 2) ^ 2 ≤ R ^ 2} := by
      intro t ht
      let z := P (t, c + π / 2)
      have hn : ‖z‖ = t := (Complex.norm_polarCoord_symm _).trans (abs_of_pos ht.1)
      have hz : z ≠ 0 := norm_pos_iff.mp (hn.trans_gt ht.1)
      have ha := (fiber hz (c + π / 2)).mp ⟨t, rfl⟩
      have hg : gap c z = π / 2 := by
        change ‖((z.arg - c : ℝ) : AddCircle π)‖ = π / 2
        rw [AddCircle.coe_sub, ← ha, ← AddCircle.coe_sub, add_sub_cancel_left,
          AddCircle.norm_half_period_eq, abs_of_pos pi_pos]
      have hball : z ∈ ball (0 : ℂ) s := by simpa [mem_ball, hn] using ht.2
      have he := ((disk_images c hR z).1.mp (h hball)).resolve_left hz
      rw [hn, hg] at he; exact he.le
    have hmem : s ∈ closure (Ioo 0 s) := by rw [closure_Ioo hs.ne]; exact right_mem_Icc.mpr hs.le
    exact closure_minimal sub (isClosed_le (by fun_prop) continuous_const) hmem
  · intro h z hz; apply (disk_images c hR z).1.mpr; right
    have hn : ‖z‖ < s := by simpa [mem_ball] using hz
    have hg : gap c z ≤ π / 2 := by simpa [abs_of_pos pi_pos] using
      (AddCircle.norm_le_half_period π (x := ((z.arg - c : ℝ) : AddCircle π)) pi_pos.ne')
    linarith only [h, (sq_lt_sq₀ (norm_nonneg _) hs.le).mpr hn,
      (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ π / 2)).mpr hg]

end SignedPolarAperture
