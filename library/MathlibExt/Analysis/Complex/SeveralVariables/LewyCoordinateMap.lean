/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Equiv.PartialEquiv
public import MathlibExt.Analysis.InnerProductSpace.CayleyTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Lewy coordinate map

The last coordinate carries the scalar Cayley change of variable. Its denominator
also rescales each of the horizontal coordinates.
-/

@[expose] public section

namespace MathlibExt.SeveralComplexVariables

open Complex

private theorem lewy_add_I {Z : ℂ} (h : Z ≠ 1) :
    I * (1 + Z) / (1 - Z) + I = 2 * I / (1 - Z) := by
  field_simp [sub_ne_zero.mpr h.symm]
  ring

private theorem one_sub_lewy_inv {w : ℂ} (h : w ≠ -I) :
    1 - (w - I) / (w + I) = 2 * I / (w + I) := by
  have hw : w + I ≠ 0 := fun e => h (eq_neg_of_add_eq_zero_left e)
  field_simp
  ring

/-- **Lewy coordinate map.** In dimension $n=m+2 \ge 2$, write a point as
$(Z',Z_n)$ with $m+1$ horizontal coordinates. On $Z_n \ne 1$ the map is
$$
(z,w) = \left(\frac{Z'}{1-Z_n},\ i\frac{1+Z_n}{1-Z_n}\right).
$$
Division of the horizontal vector is coordinatewise. The target is $w \ne -i$.
The inverse on that set sends $(z,w)$ to $(2iz/(w+i),(w-i)/(w+i))$.

Source: [Jiří Lebl, *Tasty Bits of Several Complex Variables* (version 4.5, §2.3,
Example 2.3.7, p. 69, change of variables, and p. 70, Figure 2.7 and the preceding
description of the Lewy hypersurface)][lebl2026scv] (not read; unverified). -/
noncomputable def lewyCoordinateMap (m : ℕ) :
    PartialEquiv ((Fin (m + 1) → ℂ) × ℂ) ((Fin (m + 1) → ℂ) × ℂ) where
  toFun Z := (fun j => Z.1 j / (1 - Z.2), I * (1 + Z.2) / (1 - Z.2))
  invFun z := (fun j => 2 * I * z.1 j / (z.2 + I), (z.2 - I) / (z.2 + I))
  source := {Z | Z.2 ≠ 1}
  target := {z | z.2 ≠ -I}
  map_source' := by
    intro Z hZ
    change Z.2 ≠ 1 at hZ
    change I * (1 + Z.2) / (1 - Z.2) ≠ -I
    rw [Ne, eq_neg_iff_add_eq_zero, lewy_add_I hZ]
    exact div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (sub_ne_zero.mpr hZ.symm)
  map_target' := by
    intro z hz
    change z.2 ≠ -I at hz
    have h : z.2 + I ≠ 0 := fun e => hz (eq_neg_of_add_eq_zero_left e)
    change (z.2 - I) / (z.2 + I) ≠ 1
    apply Ne.symm
    rw [← sub_ne_zero, one_sub_lewy_inv hz]
    exact div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) h
  left_inv' := by
    intro Z hZ
    change Z.2 ≠ 1 at hZ
    have h := sub_ne_zero.mpr hZ.symm
    apply Prod.ext
    · funext j
      dsimp
      rw [lewy_add_I hZ]
      field_simp [I_ne_zero]
    · dsimp
      rw [lewy_add_I hZ]
      field_simp [I_ne_zero]
      ring
  right_inv' := by
    intro z hz
    change z.2 ≠ -I at hz
    have h : z.2 + I ≠ 0 := fun e => hz (eq_neg_of_add_eq_zero_left e)
    apply Prod.ext
    · funext j
      dsimp
      rw [one_sub_lewy_inv hz]
      field_simp [I_ne_zero]
    · dsimp
      rw [one_sub_lewy_inv hz]
      field_simp [I_ne_zero]
      ring

variable {m : ℕ}

/-- At a point with $Z_n \ne 1$ the Lewy image has $w \ne -i$ and the inverse
recovers every coordinate of the point. These are `PartialEquiv.map_source` and
`PartialEquiv.left_inv` for the Lewy map. -/
theorem lewyCoordinateMap_left_inv (Z : (Fin (m + 1) → ℂ) × ℂ) (hZ : Z.2 ≠ 1) :
    (lewyCoordinateMap m Z).2 ≠ -I ∧ (lewyCoordinateMap m).symm (lewyCoordinateMap m Z) = Z :=
  ⟨(lewyCoordinateMap m).map_source hZ, (lewyCoordinateMap m).left_inv hZ⟩

/-- At a point with $w \ne -i$ the inverse Lewy image has $Z_n \ne 1$ and the forward
map recovers every coordinate of the point. These are `PartialEquiv.map_target` and
`PartialEquiv.right_inv` for the Lewy map. -/
theorem lewyCoordinateMap_right_inv (z : (Fin (m + 1) → ℂ) × ℂ) (hz : z.2 ≠ -I) :
    ((lewyCoordinateMap m).symm z).2 ≠ 1 ∧ lewyCoordinateMap m ((lewyCoordinateMap m).symm z) = z :=
  ⟨(lewyCoordinateMap m).map_target hz, (lewyCoordinateMap m).right_inv hz⟩

open MathlibExt.Analysis.InnerProductSpace.CayleyTransform.ContinuousLinearMap

/-- On a complex inner product space, the Cayley transform of the scalar operator
$w \,\mathrm{id}$ given by the last Lewy coordinate is $Z_n \,\mathrm{id}$,
where $Z_n \ne 1$ and $w \ne -i$. This evaluation of `cayleyTransform` uses
`ringInverse_smul_one` and the last coordinate of `lewyCoordinateMap_left_inv`. -/
theorem cayleyTransform_lewyCoordinateMap_snd (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Z : (Fin (m + 1) → ℂ) × ℂ) (hZ : Z.2 ≠ 1) :
    (lewyCoordinateMap m Z).2 ≠ -I ∧
      cayleyTransform ((lewyCoordinateMap m Z).2 • (1 : H →L[ℂ] H)) = Z.2 • (1 : H →L[ℂ] H) := by
  obtain ⟨hw, hinv⟩ := lewyCoordinateMap_left_inv Z hZ
  refine ⟨hw, ?_⟩
  rw [cayleyTransform, ← sub_smul, ← add_smul, ringInverse_smul_one, smul_mul_smul,
    mul_one, ← div_eq_mul_inv]
  exact congrArg (fun x => x.2 • (1 : H →L[ℂ] H)) hinv

end MathlibExt.SeveralComplexVariables
