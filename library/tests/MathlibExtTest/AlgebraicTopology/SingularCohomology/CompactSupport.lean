/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.CompactSupport
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Algebra.Category.Grp.EpiMono

/-! # Tests of the support condition for singular cochains -/

open CategoryTheory Limits TopologicalSpace AlgebraicTopology Opposite
open scoped Simplicial

universe u

-- Compactness makes the forget-support map bijective in each degree, not just on cohomology.
example (X : TopCat.{u}) [CompactSpace X] (G : AddCommGrpCat.{u}) (n : ℕ) :
    Function.Bijective ((CompactSupport.inclusion X G).f n) := by
  have := CompactSupport.isIso_inclusion_of_compactSpace X G
  exact ⟨(AddCommGrpCat.mono_iff_injective _).mp inferInstance,
    (AddCommGrpCat.epi_iff_surjective _).mp inferInstance⟩

-- A zero-cochain taking value one on every vertex of the discrete naturals is not compactly
-- supported. Its restriction to any compact complement still detects a vertex.
private noncomputable def constantOne : (singularIntegralChainFunctor.obj (TopCat.of ℕ)).X 0 ⟶
    singularIntegralCoefficients.{0} :=
  Sigma.desc (fun _ : (TopCat.toSSet.obj (TopCat.of ℕ)) _⦋0⦌ => 𝟙 _)

set_option backward.isDefEq.respectTransparency false in
example : constantOne ∉
    ((CompactSupport.inclusion (TopCat.of ℕ) singularIntegralCoefficients.{0}).f 0).hom.range := by
  intro h
  obtain ⟨K, hK⟩ := (CompactSupport.mem_range_inclusion_iff _ _ _ _).mp h
  have hfin : (K : Set ℕ).Finite := K.isCompact.finite_of_discrete
  obtain ⟨m, hm⟩ := hfin.exists_notMem
  let P := TopPair.ofSubset (X := TopCat.of ℕ) (K : Set ℕ)ᶜ
  let σ : (TopCat.toSSet.obj P.snd) _⦋0⦌ := (P.snd.toSSetObjEquiv _).symm
    (ContinuousMap.const _ (⟨m, hm⟩ : ↥((K : Set ℕ)ᶜ)))
  let f := TopCat.toSSet.map P.map
  have e := SSet.ι_chainComplexMap_f_assoc _ _ f singularIntegralCoefficients.{0} σ constantOne
  change (SSet.chainComplexMap f singularIntegralCoefficients.{0}).f 0 ≫ constantOne = 0 at hK
  rw [hK, comp_zero] at e
  change 0 = Sigma.ι (fun _ : (TopCat.toSSet.obj (TopCat.of ℕ)) _⦋0⦌ =>
    singularIntegralCoefficients.{0}) (f.app _ σ) ≫ Sigma.desc _ at e
  rw [Sigma.ι_comp_desc] at e
  have h₁ := ConcreteCategory.congr_hom e (ULift.up (1 : ℤ))
  exact zero_ne_one (congrArg ULift.down h₁ : (0 : ℤ) = 1)
