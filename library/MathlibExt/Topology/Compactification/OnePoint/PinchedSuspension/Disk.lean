/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.OnePoint.PinchedSuspension.Models
public import MathlibExt.Topology.ConwayKnotShared
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Presenting the closed round disk by horizontal chords
-/

public noncomputable section
open Set Topology
open scoped unitInterval
open MathlibExt.Topology.ConwayKnotShared.KnotTheory (disk2)
namespace PinchedSuspension

def bottom : disk2 := ⟨(0,-1), by norm_num⟩
def top : disk2 := ⟨(0,1), by norm_num⟩

private def v (t : I) : ℝ := 2 * t.val - 1
private def width (t : I) : ℝ := Real.sqrt (1 - (v t)^2)
private lemma v_bounds (t : I) : -1 ≤ v t ∧ v t ≤ 1 := by
  unfold v; constructor <;> linarith [t.property.1,t.property.2]
private lemma vsq (t : I) : (v t)^2 ≤ 1 := by
  have h := v_bounds t
  nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (by linarith [h.1] : 0 ≤ v t + 1)]
private lemma width_sq (t : I) : (width t)^2 = 1 - (v t)^2 := Real.sq_sqrt (sub_nonneg.mpr (vsq t))
private lemma width_zero (t : I) : width t = 0 ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro e; have hh := width_sq t; rw [e,zero_pow (by decide : 2 ≠ 0)] at hh
    unfold v at hh; have h : t.val = 0 ∨ t.val = 1 := by
      have : t.val * (t.val - 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h; exacts [.inl h, .inr (sub_eq_zero.mp h)]
    exact h.imp (fun e => Subtype.ext e) (fun e => Subtype.ext e)
  · rintro (rfl | rfl) <;> norm_num [width, v]

private def atHeight (y : ℝ) (h : -1 ≤ y ∧ y ≤ 1) : I :=
  ⟨(y + 1) / 2, by constructor <;> linarith [h.1,h.2]⟩
private lemma v_at (y h) : v (atHeight y h) = y := by unfold v atHeight; dsimp; ring

def chord : C(I × I, disk2) where
  toFun z := ⟨(v z.1 * width z.2, v z.2), by
    change (v z.1 * width z.2)^2 + (v z.2)^2 ≤ 1; rw [mul_pow]
    nlinarith [mul_nonneg (sub_nonneg.mpr (vsq z.1)) (sq_nonneg (width z.2)), width_sq z.2]⟩
  continuous_toFun := by unfold width v; fun_prop

lemma chord_bottom (u : I) : chord (u,0) = bottom := by
  apply Subtype.ext; norm_num [chord,bottom,width,v]
lemma chord_top (u : I) : chord (u,1) = top := by apply Subtype.ext; norm_num [chord,top,width,v]

lemma chord_surj : Function.Surjective chord := by
  rintro ⟨⟨x,y⟩, h⟩; change x^2 + y^2 ≤ 1 at h
  have hy : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith [sq_nonneg x]
  let t := atHeight y hy; have vt : v t = y := v_at ..
  have w2 := width_sq t; rw [vt] at w2; have wp : 0 ≤ width t := Real.sqrt_nonneg _
  by_cases hz : width t = 0
  · have hx : x = 0 := by rw [hz] at w2; nlinarith
    refine ⟨(0,t), Subtype.ext (Prod.ext ?_ vt)⟩
    change v 0 * width t = x; simp [hz,hx]
  · have wpos : 0 < width t := lt_of_le_of_ne wp (Ne.symm hz)
    have xb : -width t ≤ x ∧ x ≤ width t := by constructor <;> nlinarith
    have bound : -1 ≤ x / width t ∧ x / width t ≤ 1 :=
      ⟨(le_div_iff₀ wpos).mpr (by linarith [xb.1]), (div_le_iff₀ wpos).mpr (by linarith [xb.2])⟩
    refine ⟨(atHeight _ bound,t), Subtype.ext (Prod.ext ?_ vt)⟩
    change v (atHeight _ bound) * width t = x; rw [v_at, div_mul_cancel₀ _ hz]

/-- **The horizontal chords of a closed disk present it as an interval suspension.**
In the closed round disk, the horizontal chord at height $2t-1$ is parametrized linearly from
left to right. The square of parameters maps onto the disk by a quotient map. The two end
edges $t=0$ and $t=1$ each map to a single distinct point; every interior chord is injective.

Source: Derived here for the strip compactification posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.5x(3), printed p. 102. -/
lemma chord_presentation : IsQuotientMap chord ∧ ends chord := by
  refine ⟨IsQuotientMap.of_surjective_continuous chord_surj chord.continuous, ?_⟩
  rintro ⟨x,t⟩ ⟨y,u⟩; constructor
  · intro e; have ht := congrArg (fun p : disk2 => p.val.2) e
    change v t = v u at ht; have eq : t = u := Subtype.ext (by unfold v at ht; linarith)
    subst u; by_cases hz : width t = 0
    · exact .inr ⟨rfl,(width_zero t).mp hz⟩
    · have he := congrArg (fun p : disk2 => p.val.1) e
      change v x * width t = v y * width t at he
      have h := mul_right_cancel₀ hz he
      have hxy : x = y := Subtype.ext (by unfold v at h; linarith)
      exact Or.inl (Prod.ext hxy rfl)
  · rintro (e | ⟨h,h0 | h1⟩)
    · exact congrArg _ e
    · change t = u at h; change t = 0 at h0; subst u; subst t; rw [chord_bottom, chord_bottom]
    · change t = u at h; change t = 1 at h1; subst u; subst t; rw [chord_top, chord_top]

end PinchedSuspension
