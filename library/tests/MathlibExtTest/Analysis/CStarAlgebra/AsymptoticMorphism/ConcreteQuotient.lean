/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CStarAlgebra.AsymptoticMorphism.AsymptoticAlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.NormNum

/-!
Concrete quotient-algebra and lift tests in the ordinary complex norm. The nonconstant
function exp(-t) vanishes in the asymptotic algebra, while the constant function 1 survives.
The lifts z + exp(-t) have nonzero zero orbits. A diagonal star homomorphism sends their
nonconstant representatives to the corresponding nonzero constant class in ℂ × ℂ.
The exponential limit proof follows the existing ConcreteNormalization consumer.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped BoundedContinuousFunction

noncomputable section

namespace ConcreteAsymptoticQuotient

attribute [local instance] AsymptoticAlgebra.cStarAlgebra

/-- The complex-valued bounded continuous function exp(-t) on [1,∞). -/
def decay : AsymptoticTime →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => (Real.exp (-(t : ℝ)) : ℂ))
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_subtype_val.neg))
    1 (fun t => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have ht : 0 ≤ (t : ℝ) := zero_le_one.trans t.property
      have h := Real.exp_le_exp.mpr (neg_nonpos.mpr ht)
      simpa only [Real.exp_zero] using h)

/-- The actual complex values exp(-t) tend to zero at the top of the time ray. -/
theorem decay_tendsto : Tendsto decay atTop (nhds 0) := by
  have h : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hray : Tendsto (fun t : AsymptoticTime => Real.exp (-(t : ℝ)))
      atTop (nhds 0) := (tendsto_comp_val_Ici_atTop (a := (1 : ℝ))).2 h
  change Tendsto (fun t : AsymptoticTime => (Real.exp (-(t : ℝ)) : ℂ)) atTop (nhds 0)
  exact (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hray

/-- The function exp(-t) is nonzero at every finite time. -/
theorem decay_ne_zero (t : AsymptoticTime) : decay t ≠ 0 := by
  intro h
  have hreal : Real.exp (-(t : ℝ)) = 0 := congrArg Complex.re h
  exact Real.exp_ne_zero _ hreal

example : decay ⟨1, le_rfl⟩ ≠ decay ⟨2, by norm_num⟩ := by
  intro h
  have hvalues : (Real.exp (-1) : ℂ) = (Real.exp (-2) : ℂ) := by
    simpa only [decay, BoundedContinuousFunction.coe_ofNormedAddCommGroup] using h
  have hreal : Real.exp (-1) = Real.exp (-2) := by
    simpa only [Complex.ofReal_re] using congrArg Complex.re hvalues
  have hargs : (-1 : ℝ) = -2 := Real.exp_injective hreal
  norm_num at hargs

example : AsymptoticAlgebra.quotientMap ℂ decay = 0 :=
  (AsymptoticAlgebra.quotientMap_eq_zero_iff decay).2 decay_tendsto

example : AsymptoticAlgebra.constantHom ℂ (1 : ℂ) ≠ 0 := by
  intro h
  exact one_ne_zero ((AsymptoticAlgebra.constantHom_eq_zero_iff ℂ 1).1 h)

private def shifted (a : ℂ) : AsymptoticTime →ᵇ ℂ :=
  BoundedContinuousFunction.const AsymptoticTime a + decay

private theorem shifted_quotient (a : ℂ) :
    AsymptoticAlgebra.quotientMap ℂ (shifted a) = AsymptoticAlgebra.constantHom ℂ a := by
  rw [AsymptoticAlgebra.constantHom_apply]
  apply (AsymptoticAlgebra.quotientMap_eq_iff _ _).2
  change Tendsto (fun t => a + decay t - a) atTop (nhds 0)
  simpa only [add_sub_cancel_left] using decay_tendsto

private def lifted : AsymptoticMorphism ℂ ℂ :=
  AsymptoticAlgebra.ofLift (AsymptoticAlgebra.constantHom ℂ) shifted shifted_quotient

example (t : AsymptoticTime) : lifted t 0 ≠ 0 := by
  change (0 : ℂ) + decay t ≠ 0
  simpa only [zero_add] using decay_ne_zero t

example : AsymptoticMorphism.StrictlyEquivalent
    (AsymptoticAlgebra.ofHom (AsymptoticAlgebra.constantHom ℂ)) lifted :=
  AsymptoticAlgebra.strictlyEquivalent_ofLift (AsymptoticAlgebra.constantHom ℂ)
    (fun a => Classical.choose
      (AsymptoticAlgebra.quotientMap_surjective ℂ (AsymptoticAlgebra.constantHom ℂ a)))
    shifted
    (fun a => Classical.choose_spec
      (AsymptoticAlgebra.quotientMap_surjective ℂ (AsymptoticAlgebra.constantHom ℂ a)))
    shifted_quotient

private def diagonal : ℂ →⋆ₙₐ[ℂ] (ℂ × ℂ) where
  toFun z := (z, z)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

example : AsymptoticAlgebra.map diagonal (AsymptoticAlgebra.quotientMap ℂ (shifted 1)) =
    AsymptoticAlgebra.quotientMap (ℂ × ℂ)
      (BoundedContinuousFunction.compNonUnitalStarAlgHom diagonal (shifted 1)) :=
  AsymptoticAlgebra.map_quotientMap diagonal (shifted 1)

example : AsymptoticAlgebra.map diagonal (AsymptoticAlgebra.quotientMap ℂ (shifted 1)) =
    AsymptoticAlgebra.constantHom (ℂ × ℂ) (1, 1) := by
  rw [shifted_quotient]
  exact DFunLike.congr_fun (AsymptoticAlgebra.map_comp_constantHom diagonal) (1 : ℂ)

end ConcreteAsymptoticQuotient
