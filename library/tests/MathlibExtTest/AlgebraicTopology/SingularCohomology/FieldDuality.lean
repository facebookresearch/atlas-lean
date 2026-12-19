/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.FieldDuality
import Mathlib.Analysis.Complex.Basic

/-! # Tests for the simplex coordinates and field-coefficient duality -/

open AlgebraicTopology CategoryTheory Limits Opposite HomologicalComplex
open scoped Simplicial

-- The comparison preserves values on positive-dimensional simplices over a non-prime field.
example (X : TopCat.{0}) (σ : (TopCat.toSSet.obj X) _⦋2⦌)
    (φ : (singularIntegralChainFunctor.obj X).X 2 ⟶ AddCommGrpCat.of ℂ) :
    let S := TopCat.toSSet.obj X
    let ψ := (singularFieldCochainsIso ℂ X).hom.f 2 φ
    (S.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ ≫ ψ) 1 =
      (S.ιChainComplex (R := singularIntegralCoefficients) σ ≫ φ) (ULift.up 1) :=
  singularFieldCochainsIso_simplex ℂ X 2 σ φ

-- The vector-space isomorphism respects complex scalars, not just integer multiples.
example (X : TopCat.{0}) (n : ℕ) :
    let K := ((singularChainComplexFunctor (ModuleCat ℂ)).obj (ModuleCat.of ℂ ℂ)).obj X
    let e := singularFieldLinearDualIso ℂ X n
    ∀ a (z : K.homology n), (e.hom.hom (Complex.I • a)) z = Complex.I * (e.hom.hom a) z := by
  intro K e a z
  exact congrArg (fun v : Module.Dual ℂ (K.homology n) => v z) (e.hom.hom.map_smul Complex.I a)

-- Every sequence, not merely a finitely supported one, defines a class on the discrete naturals.
example (v : ℕ → ℚ) :
    let X := TopCat.of ℕ
    let R := ModuleCat.of ℚ ℚ
    let H := (singularHomologyFunctor (ModuleCat ℚ) 0).obj R
    let e := singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat ℚ) R X
    let d := (singularFieldCohomologyNatIso ℚ 0).app (op X)
    ∃ c, ∀ i : ℕ, ModuleCat.Hom.hom (d.hom c : H.obj X ⟶ R)
      (e.inv (Sigma.ι (fun _ : ℕ => R) i (1 : ℚ))) = v i := by
  intro X R H e d
  let f (i : ℕ) : R ⟶ R := ModuleCat.ofHom ((LinearMap.ringLmapEquivSelf ℚ ℚ ℚ).symm (v i))
  let g : H.obj X ⟶ R := e.hom ≫ Sigma.desc f
  refine ⟨d.inv g, fun i => ?_⟩
  have hd : d.hom (d.inv g) = g := ConcreteCategory.congr_hom d.inv_hom_id g
  rw [hd]
  have hh : Sigma.ι (fun _ : ℕ => R) i ≫ e.inv ≫ g = f i := by
    change Sigma.ι _ i ≫ e.inv ≫ e.hom ≫ Sigma.desc f = _
    rw [Iso.inv_hom_id_assoc, Sigma.ι_comp_desc]
  have hf : (f i).hom (1 : ℚ) = v i := by
    change (1 : ℚ) • v i = v i
    exact one_smul ℚ _
  exact (ConcreteCategory.congr_hom hh (1 : ℚ)).trans hf

-- The naturality square uses the ordinary pullback and precomposition on the linear dual.
example (X Y : TopCat.{0}) (f : X ⟶ Y) (n : ℕ) :
    let C := singularIntegralChainFunctor.op ⋙ homCochainComplexFunctor _ (AddCommGrpCat.of ℚ)
    let H := (singularHomologyFunctor (ModuleCat ℚ) n).obj (ModuleCat.of ℚ ℚ)
    let e := singularFieldCohomologyNatIso ℚ n
    ∀ a, e.hom.app (op X) (homologyMap (C.map f.op) n a) =
      (H.map f) ≫ (e.hom.app (op Y) a : H.obj Y ⟶ ModuleCat.of ℚ ℚ) := by
  intro C H e a
  exact ConcreteCategory.congr_hom (e.hom.naturality f.op) a
