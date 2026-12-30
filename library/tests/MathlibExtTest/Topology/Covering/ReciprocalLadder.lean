/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Covering.ReciprocalLadder

/-! # Local real phases on the rails, with an obstruction to gluing them

For a genuine gap, the circle detector has a real lift on each contractible half; the two
transition integers differ on the two ends of the gap. No global continuous lift exists.
-/

open RungLadder Topology Set Function
open scoped unitInterval
noncomputable section
namespace RailPhaseTest

variable {R : Set I} {a b : I} (ha : a ∈ R) (hb : b ∈ R) (hab : a < b)
variable (gap : ∀ x ∈ R, x ≤ a ∨ b ≤ x)

private abbrev T := AddCircle (1 : ℝ)

private def u (x : I) := max 0 (min 1 (((x : ℝ) - a) / (b - a : ℝ)))

include hab in
private lemma u0 {x : I} (hx : x ≤ a) : u (a := a) (b := b) x = 0 := by
  apply max_eq_left; exact (min_le_right ..).trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hx) (sub_nonneg.mpr hab.le))

include hab in
private lemma u1 {x : I} (hx : b ≤ x) : u (a := a) (b := b) x = 1 := by
  have : 1 ≤ ((x : ℝ) - a) / (b - a : ℝ) :=
    (one_le_div (sub_pos.mpr (show (a : ℝ) < b from hab))).mpr
      (by linarith [show (b : ℝ) ≤ x from hx])
  simp [u, min_eq_left this]

include hab gap in
private lemma integer_on_rung {x : I} (hx : x ∈ R) : ((u (a := a) (b := b) x : ℝ) : T) = 0 := by
  rcases gap x hx with hl | hr
  · rw [u0 hab hl]; rfl
  · rw [u1 hab hr]; exact AddCircle.coe_period 1

-- Both local lifts and the exact transition numbers at the midpoints are witnessed together.
example : ∃ (L : C(Lower R, ℝ)) (U : C(Upper R, ℝ)),
    (∀ z, (L z : T) = detector hab gap z.val) ∧ (∀ z, (U z : T) = detector hab gap z.val) ∧
    ∀ (t : I) (ht : t ≠ 0) (ht' : t ≠ 1),
      U ⟨rung a ha t, ht⟩ - L ⟨rung a ha t, ht'⟩ = 0 ∧
      U ⟨rung b hb t, ht⟩ - L ⟨rung b hb t, ht'⟩ = 1 := by
  let L : C(Lower R, ℝ) := .const _ 0
  let U : C(Upper R, ℝ) := ⟨fun z ↦ u (a := a) (b := b) z.val.val.1, by unfold u; fun_prop⟩
  refine ⟨L, U, ?_, ?_, ?_⟩
  · intro z; rw [detector_apply]; split_ifs with h
    · rfl
    · rcases z.val.property with eq | eq | hr
      · rw [eq] at h; norm_num at h
      · exact (z.property eq).elim
      · exact (integer_on_rung hab gap hr).symm
  · intro z; rw [detector_apply]; split_ifs with h
    · rcases z.val.property with eq | eq | hr
      · exact (z.property eq).elim
      · rw [eq] at h; norm_num at h
      · exact integer_on_rung hab gap hr
    · rfl
  · intro t h₀ h₁; change u (a := a) (b := b) a - 0 = 0 ∧ u (a := a) (b := b) b - 0 = 1
    simp [u0 (a := a) (b := b) hab le_rfl, u1 (a := a) (b := b) hab le_rfl]

example : ¬∃ F : C(Space R, ℝ), ∀ z, (F z : T) = detector hab gap z := by
  rintro ⟨F, hF⟩; let γ := rectangle ha hb; let d := detector hab gap
  let p := γ.map d.continuous
  have lift : ((↑) : ℝ → T) ∘ F.comp γ = p := funext fun t ↦ hF (γ t)
  have e := AddCircle.windingNumber_eq_div p (F.comp γ) lift
  change (AddCircle.windingNumber (FundamentalGroup.fromPath (.mk p)) : ℝ) =
    (F (γ 1) - F (γ 0)) / 1 at e
  rw [γ.target, γ.source, sub_self, zero_div] at e
  have one : AddCircle.windingNumber (FundamentalGroup.fromPath (.mk p)) = 1 :=
    rectangle_winding ha hb hab gap
  rw [one] at e; norm_num at e

-- The tested gap really occurs in Hatcher's example: the last two rungs are 1/2 and 1.

private abbrev half : I := ⟨1 / 2, by constructor <;> norm_num⟩
example : ∃ x : Space reciprocalRungs, ∃ γ : Path x x, ¬γ.Homotopic (Path.refl x) := by
  have ha : half ∈ reciprocalRungs := by
    rw [mem_reciprocalRungs_iff]
    exact .inr ⟨1, by norm_num⟩
  have hb : (1 : I) ∈ reciprocalRungs := by
    rw [mem_reciprocalRungs_iff]
    exact .inr ⟨0, by norm_num⟩
  have gap : ∀ x ∈ reciprocalRungs, x ≤ half ∨ 1 ≤ x := by
    intro x hx
    rw [mem_reciprocalRungs_iff] at hx
    rcases hx with rfl | ⟨n, eq⟩
    · left; exact half.property.1
    · cases n with
      | zero => right; change 1 ≤ (x : ℝ); rw [eq]; norm_num
      | succ n =>
        left; change (x : ℝ) ≤ 1 / 2; rw [eq]; apply one_div_le_one_div_of_le (by norm_num)
        push_cast; linarith [n.cast_nonneg (α := ℝ)]
  have lt : half < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  exact ⟨_, rectangle ha hb, rectangle_not_null ha hb lt gap⟩
end RailPhaseTest
