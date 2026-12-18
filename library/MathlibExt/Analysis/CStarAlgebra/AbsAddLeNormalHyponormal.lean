/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital

/-!
# The operator triangle inequality for commuting normal and hyponormal operators

For bounded operators `A` and `B` on a complex Hilbert space with `A B = B A`, `A` normal and `B`
hyponormal (`B B⋆ ≤ B⋆ B`), the absolute values satisfy `|A + B| ≤ |A| + |B|`, where
`|T| = CFC.abs T = √(T⋆ T)`. The triangle inequality fails for general operators; the proof
bounds the real part of `B⋆`-cross terms by `|B|` using hyponormality.

## Main results

* `ContinuousLinearMap.abs_add_le_of_commute_of_isStarNormal_of_hyponormal`
-/

@[expose] public section

private lemma hyponormal_real_part_le_abs
    {𝒜 : Type*} [NonUnitalCStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    (T : 𝒜) (hT : T * star T ≤ star T * T) :
    T + star T ≤ 2 • CFC.abs T := by
  let D : 𝒜 := T - star T
  have hDstar : star D = -D := by
    simp [D]
  have hDnonneg : 0 ≤ star D * D := star_mul_self_nonneg D
  rw [hDstar, neg_mul] at hDnonneg
  have hDsquare : D * D ≤ 0 := neg_nonneg.mp hDnonneg
  have hsum : T * star T + star T * T ≤ star T * T + star T * T :=
    add_le_add_left hT _
  have hsquares :
      (T + star T) * (T + star T) ≤
        (2 • CFC.abs T) * (2 • CFC.abs T) := by
    calc
      (T + star T) * (T + star T) =
          D * D + 2 • (T * star T + star T * T) := by
            simp only [D]
            noncomm_ring
      _ ≤ 0 + 2 • (T * star T + star T * T) := by
            exact add_le_add_left hDsquare _
      _ ≤ 0 + 2 • (star T * T + star T * T) := by
            exact add_le_add_right (nsmul_le_nsmul_right hsum 2) 0
      _ = (2 • CFC.abs T) * (2 • CFC.abs T) := by
            rw [← CFC.abs_mul_abs T]
            noncomm_ring
  have habs : CFC.abs (T + star T) ≤ 2 • CFC.abs T := by
    calc
      CFC.abs (T + star T) =
          CFC.sqrt ((T + star T) * (T + star T)) := by
            rw [CFC.abs, IsSelfAdjoint.add_star_self T |>.star_eq]
      _ ≤ CFC.sqrt ((2 • CFC.abs T) * (2 • CFC.abs T)) :=
        CFC.sqrt_le_sqrt _ _ hsquares
      _ = 2 • CFC.abs T := by
        exact CFC.sqrt_mul_self _ (nsmul_nonneg (CFC.abs_nonneg T) 2)
  have hself : IsSelfAdjoint (T + star T) := IsSelfAdjoint.add_star_self T
  have hleabs : T + star T ≤ CFC.abs (T + star T) := by
    apply sub_nonneg.mp
    rw [CFC.abs_sub_self (T + star T) hself]
    exact nsmul_nonneg (CFC.negPart_nonneg (T + star T)) 2
  exact hleabs.trans habs

namespace ContinuousLinearMap

/-- If `A * B = B * A`, `A` is normal and `B * star B ≤ star B * B`, then
`CFC.abs (A + B) ≤ CFC.abs A + CFC.abs B`. -/
theorem abs_add_le_of_commute_of_isStarNormal_of_hyponormal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : H →L[ℂ] H)
    (hAB : A * B = B * A)
    (hA : IsStarNormal A)
    (hB : B * star B ≤ star B * B) :
    CFC.abs (A + B) ≤ CFC.abs A + CFC.abs B := by
  have hABc : Commute A B := hAB
  have hstarAB : Commute (star A) B := hA.commute_star_left hABc
  have hAstarB : Commute A (star B) := hstarAB.star_right
  have hstarAstarB : Commute (star A) (star B) := hABc.star_star
  let T : H →L[ℂ] H := star A * B
  have hThypo : T * star T ≤ star T * T := by
    have hconj : star A * (B * star B) * A ≤ star A * (star B * B) * A :=
      star_left_conjugate_le_conjugate hB A
    have hA_BstarB : Commute A (star B * B) := hAstarB.mul_right hABc
    have hAAstar_starB : Commute (A * star A) (star B) :=
      hAstarB.mul_left hstarAstarB
    have hright :
        star A * (star B * B) * A = star T * T := by
      calc
        star A * (star B * B) * A = star A * ((star B * B) * A) := by
          rw [mul_assoc]
        _ = star A * (A * (star B * B)) := by rw [hA_BstarB.symm.eq]
        _ = (star A * A) * (star B * B) := by rw [mul_assoc]
        _ = (A * star A) * (star B * B) := by rw [hA.star_comm_self.eq]
        _ = ((A * star A) * star B) * B := by rw [← mul_assoc]
        _ = (star B * (A * star A)) * B := by rw [hAAstar_starB.eq]
        _ = star T * T := by simp [T, mul_assoc]
    simpa only [T, star_mul, star_star, mul_assoc, hright] using hconj
  have hcross0 := hyponormal_real_part_le_abs T hThypo
  have hcross :
      star A * B + star B * A ≤ 2 • (CFC.abs A * CFC.abs B) := by
    rw [hstarAB.cfcAbs_mul_eq hstarAstarB, CFC.abs_star A hA] at hcross0
    simpa only [T, star_mul, star_star] using hcross0
  have habscomm : Commute (CFC.abs A) (CFC.abs B) :=
    hABc.cfcAbs_cfcAbs hAstarB
  have hcross' :
      star A * B + star B * A ≤
        CFC.abs A * CFC.abs B + CFC.abs B * CFC.abs A := by
    simpa only [two_nsmul, habscomm.eq] using hcross
  have hsquare :
      star (A + B) * (A + B) ≤
        (CFC.abs A + CFC.abs B) * (CFC.abs A + CFC.abs B) := by
    calc
      star (A + B) * (A + B) =
          star A * A + (star A * B + star B * A) + star B * B := by
            simp only [star_add]
            noncomm_ring
      _ ≤ star A * A +
          (CFC.abs A * CFC.abs B + CFC.abs B * CFC.abs A) + star B * B := by
            rw [add_le_add_iff_right, add_le_add_iff_left]
            exact hcross'
      _ = (CFC.abs A + CFC.abs B) * (CFC.abs A + CFC.abs B) := by
            rw [← CFC.abs_mul_abs A, ← CFC.abs_mul_abs B]
            noncomm_ring
  calc
    CFC.abs (A + B) = CFC.sqrt (star (A + B) * (A + B)) := rfl
    _ ≤ CFC.sqrt
        ((CFC.abs A + CFC.abs B) * (CFC.abs A + CFC.abs B)) :=
      CFC.sqrt_le_sqrt _ _ hsquare
    _ = CFC.abs A + CFC.abs B := by
      exact CFC.sqrt_mul_self _
        (add_nonneg (CFC.abs_nonneg A) (CFC.abs_nonneg B))

end ContinuousLinearMap
