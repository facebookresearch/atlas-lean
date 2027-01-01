/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CompletedModelCentre
public import MathlibExt.AlgebraicGeometry.VerticalRealAbsolute

import Mathlib.Tactic

/-!
# Divisorial points of normal models

Identify the model function field with the generic residue field of X.
Give a local parameter norm equal to the positive root determined by the
special stalk length. The resulting absolute value extends the base norm,
and the bounded local map gives the required centre after completion.
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.AdelicChernModels

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open ModelIntersectionDegrees RelativeDeterminantPairings

open DivisorialModels ValuedLineFibres ModelLineMetrics NonarchimedeanChernModels
open SchemeComponentIntersectionModels

variable [FourierMukai.HasDerivedPullbacks.{0}] [FourierMukai.HasDerivedPushforwards.{0}]
  [AffineDerivedCoefficientModules.HasDerivedScalarExtensions.{0}]
  [∀ R : CommRingCat.{0}, PreservesFiniteLimits (tilde.functor R)]
  [∀ R : CommRingCat.{0}, BoundedProjectiveDeterminants.ProjectiveSources R]

/-- **Divisorial points of a normal model.** Let $K$ be a complete nonarchimedean normed field,
$X$ an integral $K$-scheme, $L_1, \dots, L_d$ sheaves of modules on $X$, and $M$ a model of $X$ and
of powers of the $L_i$ over the ring of integers of $K$ (`ModelTuple`) whose local rings are all
integrally closed domains; assume that derived pullbacks and pushforwards of module sheaves and
derived extensions of scalars along ring maps exist, that `tilde` preserves finite limits, and
that determinant modules of finite projective modules over commutative rings are invertible.
Given the residue-field datum $V$ of $K$, special-fibre component data $S$ (`SpecialComponents`)
and a uniformizer $\varpi$ ($0 < \lVert \varpi \rVert < 1$, and $\lVert a \rVert$ an integer power
of $\lVert \varpi \rVert$ for every nonzero $a \in K$), witnessing that the norm of $K$ is discrete
(`DiscreteValuation`): a divisorial point (`DivisorialPoint`) attached to every irreducible
component $C$ of the special fibre of $M$. -/
public def divisorialPoints (K : Type) [NormedField K] [CompleteSpace K]
    (X : Over (Spec (.of K))) [IsIntegral X.left]
    (h : ∀ a b : K, ‖a+b‖ ≤ max ‖a‖ ‖b‖) (d : ℕ) (L : Fin d → X.left.Modules)
    (M : NonarchimedeanChernModels.ModelTuple K X h d L)
    (normal : ∀ y : M.scheme, IsDomain (M.scheme.presheaf.stalk y) ∧
      IsIntegrallyClosed (M.scheme.presheaf.stalk y))
    (V : NonarchimedeanChernModels.ValuationResidue K h)
    (S : NonarchimedeanChernModels.SpecialComponents M V)
    (v : NonarchimedeanChernModels.DiscreteValuation K) :
    ∀ C, NonarchimedeanChernModels.DivisorialPoint M V S v C := by
  intro C
  apply Classical.choice
  let T := S.components.frame C
  let x := genericPoint X.left
  have := model_integral M v (fun z ↦ (normal z).1)
  have := model_noetherian M V v
  have hd : IsDiscreteValuationRing (M.scheme.presheaf.stalk
      (specialProjection M V (T.inclusion T.genericPoint))) := vertical_dvr M V v normal T
  have hexp := component_exponent M V v T
  generalize hy : specialProjection M V (T.inclusion T.genericPoint) = y at hd hexp
  obtain ⟨E, hf, hs⟩ := generic_fraction M v y
  let f := E.toRingHom.comp (algebraMap (M.scheme.presheaf.stalk y) M.scheme.functionField)
  have hi : Function.Injective f := E.injective.comp (IsFractionRing.injective _ _)
  let σ := BerkovichAnalytification.scalarMap K X x
  let b := baseToStalk M.structureMap y
  have hb (a : integerRing K h) : f (b a) = σ a.val := fraction_scalars M y x f hf a
  have ha : b (baseParameter h v) ≠ 0 := by
    intro he
    have hn := hb (baseParameter h v)
    rw [he, map_zero] at hn
    exact (map_ne_zero σ).mpr (norm_pos_iff.mp v.positive) hn.symm
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (M.scheme.presheaf.stalk y)
  obtain ⟨e, he, hlen, u, hu⟩ := hexp t ht ha
  let r := Real.rpow ‖v.uniformizer‖ (e : ℝ)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos v.positive _
  have hr1 : r < 1 := Real.rpow_lt_one v.positive.le v.small (by positivity)
  obtain ⟨w, htri, hball, hunit, hpar⟩ := stalk_absolute y E r hr hr1
  have hw : w (f t) = r := hpar t ht
  have hπ : w (σ v.uniformizer) = ‖v.uniformizer‖ := by
    change w (σ (baseParameter h v).val) = _
    rw [← hb, hu, map_mul, map_pow, map_mul, map_pow, hunit _ u.isUnit, hw, one_mul]
    exact Real.rpow_inv_natCast_pow v.positive.le he.ne'
  have hext : ∀ a, w (σ a) = ‖a‖ := by
    refine extends_discrete_norm h V v σ w ?_ hπ
    intro a ha
    rw [← hb]
    exact hunit _ (ha.map b.hom)
  let p : NonArchPoint K X := ⟨⟨x, w, hext⟩, htri⟩
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp ht
  obtain ⟨c, z, hz, hred⟩ := completed_centre M p y f hf hball t hm (hw.trans_lt hr1)
  cases hred
  refine ⟨⟨p, genericPoint_spec X.left, c, z, hz, hy.symm, f, hs, hi, t, ht.ne_zero,
    hm, hunit, ?_⟩⟩
  change w (f t) = Real.rpow ‖v.uniformizer‖ ((componentLength T).toNat : ℝ)⁻¹
  rw [hlen, ENat.toNat_natCast]
  exact hw

end WantedExt.AlgebraicGeometry.AdelicChernModels
