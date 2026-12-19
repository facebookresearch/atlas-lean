/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.TensorCoefficients
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
import MathlibExt.AlgebraicTopology.SingularHomology.RelativeBaseCases
import Mathlib.Data.ZMod.Basic

/-! # Relative tensor coefficients on a two-point pair -/

open CategoryTheory Limits HomologicalComplex AlgebraicTopology RelativeTensor Opposite Convexity
open scoped Simplicial TensorProduct

private abbrev X := TopCat.of Bool
private abbrev P := TopPair.ofSubset (X := X) {false}
private abbrev G := AddCommGrpCat.of (ZMod 4)

private noncomputable def vertex (x : Bool) : (TopCat.toSSet.obj X) _⦋0⦌ :=
  (X.toSSetObjEquiv _).symm (ContinuousMap.const _ x)

-- Projection to the surviving vertex detects the coefficient, including its sign modulo four.
private lemma vertexDetector : ∃ d : ((relativeSingularChainFunctor _ G).obj P).X 0 ⟶ G,
    ∀ x g, d (simplex P G (vertex x) g) = if x then g else 0 := by
  classical
  let T := ((singularPairShortComplexFunctor AddCommGrpCat.{0} G).obj P).map (eval _ _ 0)
  have hT : T.ShortExact := (singularPairShortComplex_shortExact _ _ _).map_of_exact _
  have : Epi T.g := hT.epi_g
  let v (σ : (TopCat.toSSet.obj X) _⦋0⦌) : G ⟶ G :=
    if X.toSSetObjEquiv _ σ (StdSimplex.single 0) then 𝟙 _ else 0
  let f : T.X₂ ⟶ G := Sigma.desc v
  have hf (σ : (TopCat.toSSet.obj X) _⦋0⦌) :
      (TopCat.toSSet.obj X).ιChainComplex (R := G) σ ≫ f = v σ := Sigma.ι_comp_desc v σ
  have hz : T.f ≫ f = 0 := by
    let j := TopCat.toSSet.map P.map
    apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj P.snd) (R := G)
    intro σ
    erw [SSet.ι_chainComplexMap_f_assoc _ _ j G σ f, hf, comp_zero]
    have he := (P.snd.toSSetObjEquiv _ σ (StdSimplex.single 0)).property
    change ((P.snd.toSSetObjEquiv _ σ (StdSimplex.single 0)).val) = false at he
    change (if (P.snd.toSSetObjEquiv _ σ (StdSimplex.single 0)).val then _ else _) = _
    rw [he]; rfl
  refine ⟨hT.exact.desc f hz, fun x g => ?_⟩
  have h := ConcreteCategory.congr_hom (hT.exact.g_desc f hz)
    ((TopCat.toSSet.obj X).ιChainComplex (R := G) (vertex x) g)
  refine h.trans ((ConcreteCategory.congr_hom (hf (vertex x)) g).trans ?_)
  change (if x then (𝟙 G) else 0) g = _
  cases x <;> rfl

-- In degree zero for ({false,true},{false}), the tensor of the true vertex with 3
-- has coefficient 3 (not 0 or 1), whereas the false vertex is killed by the quotient.
example : ∃ d : ((relativeSingularChainFunctor _ G).obj P).X 0 ⟶ G,
    (∀ x g, d (((chainIso G).hom.app P).f 0
        (simplex P singularIntegralCoefficients (vertex x) (ULift.up (1 : ℤ)) ⊗ₜ[ℤ] g)) =
      if x then g else 0) ∧ simplex P G (vertex false) = 0 := by
  obtain ⟨d, hd⟩ := vertexDetector
  refine ⟨d, fun x g => ?_, ?_⟩
  · exact (congrArg (fun t => d t) (chainIso_simplex G P (vertex x) g)).trans (hd x g)
  · let τ := (P.snd.toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _ ⟨false, rfl⟩)
    let j := TopCat.toSSet.map P.map
    have hs : j.app _ τ = vertex false := rfl
    rw [← hs]
    let S := (singularPairShortComplexFunctor _ G).obj P
    have h := congrArg (fun k => HomologicalComplex.Hom.f k 0) S.zero
    change S.f.f 0 ≫ S.g.f 0 = (0 : S.X₁.X 0 ⟶ S.X₃.X 0) at h
    change (TopCat.toSSet.obj X).ιChainComplex _ ≫ S.g.f 0 = 0
    erw [← SSet.ι_chainComplexMap_f (TopCat.toSSet.obj P.snd) _ j G τ, Category.assoc, h,
      comp_zero]

-- The concrete kernel modulo boundaries of the tensor complex of (S¹, ∅) has order four.
example :
    let A : Set (TopCat.sphere.{0} 1) := ∅
    let K := (tensorChains G).obj
      ((relativeSingularChainFunctor.{0} AddCommGrpCat.{0} singularIntegralCoefficients.{0}).obj
        (TopPair.ofSubset A))
    let S := K.sc 1
    Nonempty (AddCommGrpCat.of (S.g.hom.ker ⧸ S.abToCycles.range) ≅ G) := by
  intro A K S
  let Q := TopPair.ofSubset A
  have : IsEmpty Q.snd := inferInstanceAs (IsEmpty (∅ : Set (TopCat.sphere.{0} 1)))
  exact ⟨(homologyIso G A 1).symm ≪≫ (singularHomologyEmptyPairObjIso _ G Q 1).symm ≪≫
    sphereHomologyDiagonalIso G 1 (by decide)⟩
