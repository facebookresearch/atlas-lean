/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.EReal.DedekindCut
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Order.Interval.Set.OrderIso
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Extending rational order automorphisms to the real line

An automorphism of the rationals transports both sides of every Dedekind cut. The induced order
automorphism of the extended reals fixes the two infinite endpoints, so it restricts to the
real line. Its values at rational points recover the original automorphism.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Set DedekindCut

private def mapCut (f : ℚ ≃o ℚ) (c : DedekindCut ℚ) : DedekindCut ℚ where
  extent := f '' c.left
  intent := f '' c.right
  upperPolar_extent := by
    change upperBounds (f '' c.left) = f '' c.right
    rw [f.upperBounds_image, upperBounds_left]
  lowerPolar_intent := by
    change lowerBounds (f '' c.right) = f '' c.left
    rw [f.lowerBounds_image, lowerBounds_right]

private def cutIso (f : ℚ ≃o ℚ) : DedekindCut ℚ ≃o DedekindCut ℚ where
  toFun := mapCut f
  invFun := mapCut f.symm
  left_inv c := DedekindCut.ext (f.symm_image_image c.left)
  right_inv c := DedekindCut.ext (f.image_symm_image c.left)
  map_rel_iff' {a b} := by
    change (f '' a.left ⊆ f '' b.left) ↔ a.left ⊆ b.left
    exact Set.image_subset_image_iff f.injective

private theorem mapCut_principal (f : ℚ ≃o ℚ) (q : ℚ) : mapCut f (principal q) = principal (f q) :=
  DedekindCut.ext (f.image_Iic q)

private noncomputable def extendedIso (f : ℚ ≃o ℚ) : EReal ≃o EReal :=
  EReal.dedekindCutOrderIso.symm.trans ((cutIso f).trans EReal.dedekindCutOrderIso)

private theorem extendedIso_rat (f : ℚ ≃o ℚ) (q : ℚ) :
    extendedIso f ((q : ℝ) : EReal) = ((f q : ℝ) : EReal) := by
  change EReal.dedekindCutOrderIso (mapCut f (EReal.dedekindCutOrderIso.symm _)) = _
  rw [← EReal.dedekindCutOrderIso_principal q, EReal.dedekindCutOrderIso.symm_apply_apply,
    mapCut_principal, EReal.dedekindCutOrderIso_principal]

private theorem finite_coe (f : EReal ≃o EReal) (x : ℝ) : ((f x).toReal : EReal) = f x := by
  apply EReal.coe_toReal
  · exact (f.strictMono (EReal.coe_lt_top x)).ne.trans_eq f.map_top
  · exact (f.strictMono (EReal.bot_lt_coe x)).ne'.trans_eq f.map_bot

private noncomputable def finitePart (f : EReal ≃o EReal) : ℝ ≃o ℝ where
  toFun x := (f x).toReal
  invFun x := (f.symm x).toReal
  left_inv x := by
    dsimp only
    rw [finite_coe, f.symm_apply_apply, EReal.toReal_coe]
  right_inv x := by
    dsimp only
    rw [finite_coe, f.apply_symm_apply, EReal.toReal_coe]
  map_rel_iff' {x y} := by
    change (f x).toReal ≤ (f y).toReal ↔ x ≤ y
    rw [← EReal.coe_le_coe_iff, finite_coe, finite_coe, f.le_iff_le, EReal.coe_le_coe_iff]

private theorem finitePart_rat (f : ℚ ≃o ℚ) (q : ℚ) : finitePart (extendedIso f) q = (f q : ℝ) := by
  change (extendedIso f ((q : ℝ) : EReal)).toReal = _
  rw [extendedIso_rat, EReal.toReal_coe]

private theorem eq_of_rat (e f : ℝ ≃o ℝ) (h : ∀ q : ℚ, e q = f q) : e = f :=
  DFunLike.coe_injective (Rat.denseRange_cast.equalizer e.continuous f.continuous (funext h))

/-- Extend order automorphisms of the rational line functorially to the real line. -/
public noncomputable def extendRational : (ℚ ≃o ℚ) →* (ℝ ≃o ℝ) where
  toFun f := finitePart (extendedIso f)
  map_one' := eq_of_rat _ _ fun q ↦ finitePart_rat 1 q
  map_mul' f g := eq_of_rat _ _ fun q ↦ by
    change finitePart (extendedIso (f * g)) (q : ℝ) =
      finitePart (extendedIso f) (finitePart (extendedIso g) (q : ℝ))
    rw [finitePart_rat, finitePart_rat, finitePart_rat]
    rfl

/-- The extended action agrees with the given action at every rational point. -/
public theorem extendRational_rat (f : ℚ ≃o ℚ) (q : ℚ) : extendRational f (q : ℝ) = (f q : ℝ) :=
  finitePart_rat f q

/-- Distinct rational automorphisms remain distinct after extension. -/
public theorem extendRational_injective : Function.Injective extendRational := by
  intro f g h
  ext q
  have he := DFunLike.congr_fun h (q : ℝ)
  simpa only [extendRational_rat, Rat.cast_inj] using he

end MathlibExt.GroupTheory.WiegoldNormalRank
