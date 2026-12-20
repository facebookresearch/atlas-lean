/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Astrophysics.ChandrasekharMass.HydrostaticStar
public import PhyslibExt.Astrophysics.ChandrasekharMass.HydrostaticBalance

/-!
# A regular polytrope is a hydrostatic star

Rescaled regular index-three profiles are exactly the Newtonian hydrostatic
`P = K ρ^(4/3)` stars.

## i. Overview

A regular index-three profile `θ` with first zero `z`, rescaled to `ρ(r) = ρc θ(r/a)³` and
`P(r) = K ρc^(4/3) θ(r/a)⁴` with `a = PhyslibExt.Astrophysics.WhiteDwarf.lengthScale K G ρc`,
is a hydrostatic star (`PhyslibExt.Astrophysics.WhiteDwarf.IsHydrostaticStar`) of radius
`a z` and central density `ρc`. Together with uniqueness
(`PhyslibExt.Astrophysics.WhiteDwarf.IsHydrostaticStar.unique`), every hydrostatic star of
central density `ρc` is this rescaled profile.

## ii. Key results

- `PhyslibExt.Astrophysics.WhiteDwarf.isHydrostaticStar_of_regularProfile` : the rescaled
  profile is a hydrostatic star.
- `PhyslibExt.Astrophysics.WhiteDwarf.classify` : every hydrostatic star with that central
  density is the rescaled profile.

## iii. Table of contents

- A. The rescaled profile is a hydrostatic star
- B. Classification of hydrostatic stars

## iv. References

- O. R. Pols, *Stellar Structure and Evolution* (2011), §4.1 and equation (3.37).
- S. Chandrasekhar, *An Introduction to the Study of Stellar Structure* (1939), Chapter IV.
-/

@[expose] public section

open Set Real Filter MeasureTheory
open scoped Topology
open PhyslibExt.Astrophysics.WhiteDwarf LaneEmden3

namespace PhyslibExt.Astrophysics.WhiteDwarf

/-! ## A. The rescaled profile is a hydrostatic star -/

/-- **A regular polytrope is a hydrostatic star** (Chandrasekhar 1939, Chapter IV). For
positive `K`, `G`, `ρc`, a regular index-three profile `θ` with first zero `z`, rescaled to
`ρ(r) = ρc θ(r/a)³` and `P(r) = K ρc^(4/3) θ(r/a)⁴` with `a = lengthScale K G ρc`, is a
hydrostatic star of radius `a z` whose central density is `ρc`. -/
theorem isHydrostaticStar_of_regularProfile {θ : ℝ → ℝ} {z K G ρc : ℝ}
    (h : IsRegularProfile θ z) (hK : 0 < K) (hG : 0 < G) (hρ : 0 < ρc) :
    IsHydrostaticStar K G (lengthScale K G ρc * z)
        (fun r => ρc * θ (r / lengthScale K G ρc) ^ 3)
        (fun r => K * ρc ^ (4 / 3 : ℝ) * θ (r / lengthScale K G ρc) ^ 4) ∧
      (fun r => ρc * θ (r / lengthScale K G ρc) ^ 3) 0 = ρc := by
  have hapos : 0 < lengthScale K G ρc := lengthScale_pos hK hG hρ
  have hbal := fun b (hb : b ∈ Ioo 0 z) => hydrostaticBalance h hK hG hρ hb
  generalize lengthScale K G ρc = a at hapos hbal ⊢
  have hz := h.radius_pos
  have hθc : ContinuousOn θ (Icc 0 z) := h.differentiableOn.continuousOn
  have hθnn : ∀ x ∈ Icc 0 z, 0 ≤ θ x := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with e | lt
    · rw [e, h.surface]
    · exact (h.positive x ⟨hx.1, lt⟩).le
  have hcancel : ∀ r, a * (r / a) = r := fun r => by field_simp
  have hmem : MapsTo (fun r => r / a) (Icc 0 (a * z)) (Icc 0 z) := by
    intro r hr
    refine ⟨div_nonneg hr.1 hapos.le, (div_le_iff₀ hapos).mpr ?_⟩
    rw [mul_comm]; exact hr.2
  have hmemI : ∀ r ∈ Ioo 0 (a * z), r / a ∈ Ioo 0 z := by
    intro r hr
    refine ⟨div_pos hr.1 hapos, (div_lt_iff₀ hapos).mpr ?_⟩
    rw [mul_comm]; exact hr.2
  have hder : ∀ r ∈ Ioo 0 (a * z),
      HasDerivAt (fun r => K * ρc ^ (4 / 3 : ℝ) * θ (r / a) ^ 4)
        (-G * enclosedMass θ a ρc (r / a) * (ρc * θ (r / a) ^ 3) / r ^ 2) r := by
    intro r hr
    have hb := hbal (r / a) (hmemI r hr)
    dsimp only at hb
    rwa [hcancel] at hb
  refine ⟨⟨hK, hG, mul_pos hapos hz, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact continuousOn_const.mul ((hθc.comp (continuousOn_id.div_const a) hmem).pow 3)
  · intro r hr
    have hr' : r / a ∈ Ico 0 z := by
      refine ⟨div_nonneg hr.1 hapos.le, (div_lt_iff₀ hapos).mpr ?_⟩
      rw [mul_comm]; exact hr.2
    exact mul_pos hρ (pow_pos (h.positive _ hr') 3)
  · rw [mul_div_cancel_left₀ z hapos.ne', h.surface]
    ring
  · intro r hr
    show K * ρc ^ (4 / 3 : ℝ) * θ (r / a) ^ 4 = K * (ρc * θ (r / a) ^ 3) ^ ((4 : ℝ) / 3)
    have h0 := hθnn _ (hmem hr)
    rw [mul_rpow hρ.le (pow_nonneg h0 3), ← rpow_natCast (θ (r / a)) 3, ← rpow_mul h0,
      ← rpow_natCast (θ (r / a)) 4]
    norm_num
    ring
  · intro r hr
    exact (hder r hr).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [(hder r hr).deriv]
    rw [mass_eq_enclosedMass hapos.ne' hr.1.le fun _ _ => rfl]
  · change ρc * θ (0 / a) ^ 3 = ρc
    rw [zero_div, h.center, one_pow, mul_one]

/-! ## B. Classification of hydrostatic stars -/

/-- Every hydrostatic star of central density `ρc` is the rescaled regular profile: its
radius is `lengthScale K G ρc * z` and its density is `ρc θ(r / lengthScale K G ρc)³` on
`[0, R]`. -/
lemma classify {θ : ℝ → ℝ} {z K G R ρc : ℝ} {ρ P : ℝ → ℝ} (h : IsRegularProfile θ z)
    (hρ : 0 < ρc) (hstar : IsHydrostaticStar K G R ρ P) (hc : ρ 0 = ρc) :
    R = lengthScale K G ρc * z ∧
      EqOn ρ (fun r => ρc * θ (r / lengthScale K G ρc) ^ 3) (Icc 0 R) := by
  obtain ⟨hs, hc'⟩ := isHydrostaticStar_of_regularProfile h hstar.K_pos hstar.G_pos hρ
  obtain ⟨hR, hEq, _⟩ := hstar.unique hs (hc.trans hc'.symm)
  exact ⟨hR, hEq⟩

end PhyslibExt.Astrophysics.WhiteDwarf
