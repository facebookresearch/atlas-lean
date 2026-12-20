/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ExteriorDiskPairHomology
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# A derived-invariance obstruction for degreewise exterior squares

The disk pair is contractible, so its zero endomorphism is a
quasi-isomorphism. A nonzero mixed tensor gives nonzero degree-one
homology after degreewise exterior square. The image zero endomorphism
then fails to be a quasi-isomorphism and cannot be homotopic to the
identity. Consequently the zero-preserving degreewise exterior functor
has no additive instance in this situation. Every additive coefficient
functor still transports the original disk contraction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uD vD

namespace ChainComplex

open CategoryTheory Limits HomologicalComplex

variable (R : Type uR) [CommRing R] (M N : ModuleCat.{uM} R)

/-- The zero endomorphism of the contractible disk pair is a quasi-isomorphism in every degree.

\(0:K\to K\text{ is a quasi-isomorphism}\).

Source: derived here. -/
theorem diskPair_zero_quasiIso : QuasiIso (0 : diskPair R M N ⟶ diskPair R M N) where
  quasiIsoAt i := by
    apply (quasiIsoAt_iff_isIso_homologyMap _ i).mpr
    rw [HomologicalComplex.homologyMap_zero, ← diskPair_homology_identity_eq_zero R M N i]
    infer_instance

section AdditiveCoefficients

variable {D : Type uD} [Category.{vD} D] [Preadditive D] [CategoryWithHomology D]
  (F : ModuleCat.{uM} R ⥤ D) [F.Additive]

/-- The zero endomorphism remains a quasi-isomorphism after any additive coefficient functor.

\(0:F(K)\to F(K)\text{ is a quasi-isomorphism}\).

Source: derived here. -/
theorem diskPairMapped_zero_quasiIso :
    QuasiIso (0 : (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (diskPair R M N) ⟶
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (diskPair R M N)) where
  quasiIsoAt i := by
    apply (quasiIsoAt_iff_isIso_homologyMap _ i).mpr
    rw [HomologicalComplex.homologyMap_zero,
      ← diskPairMapped_homology_identity_eq_zero R M N F i]
    infer_instance

end AdditiveCoefficients

end ChainComplex

namespace exteriorPower

open CategoryTheory Limits HomologicalComplex
open scoped TensorProduct

variable (R : Type uR) [CommRing R] (M N : ModuleCat.{uM} R)

local notation "G" => twoTensorKernelFunctor.{uR, uM} R ⋙ ShortComplex.π₃

/-- A nonzero mixed tensor detects a nonzero identity map on exterior degree-one homology.

\(t\ne0\Longrightarrow\mathrm{id}_{H_1(E(K))}\ne0\).

Source: derived here. -/
theorem exteriorDiskPair_homology_identity_ne_zero (t : M ⊗[R] N) (ht : t ≠ 0) :
    𝟙 ((exteriorDiskPair R M N).homology 1) ≠ 0 := by
  intro h
  have e := congrArg (fun f => f
    (exteriorDiskPairHomologySection R M N (ULift.up t))) h
  change exteriorDiskPairHomologySection R M N (ULift.up t) = 0 at e
  exact exteriorDiskPair_mixedClass_ne_zero R M N t ht e

/-- A nonzero mixed tensor prevents a contraction of the degreewise exterior disk pair.

\(t\ne0\Longrightarrow\neg(\mathrm{id}_{E(K)}\simeq0)\).

Source: derived here. -/
theorem exteriorDiskPair_not_contractible (t : M ⊗[R] N) (ht : t ≠ 0) :
    ¬Nonempty (Homotopy (𝟙 (exteriorDiskPair R M N)) 0) := by
  rintro ⟨h⟩
  have e := h.homologyMap_eq 1
  have hz : 𝟙 ((exteriorDiskPair R M N).homology 1) = 0 := by
    simpa only [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] using e
  exact exteriorDiskPair_homology_identity_ne_zero R M N t ht hz

/-- The zero endomorphism fails to be a quasi-isomorphism at the detected exterior degree.

\(t\ne0\Longrightarrow0:E(K)\to E(K)\text{ is not a quasi-isomorphism at degree }1\).

Source: derived here. -/
theorem exteriorDiskPair_zero_not_quasiIsoAt (t : M ⊗[R] N) (ht : t ≠ 0) :
    ¬QuasiIsoAt (0 : exteriorDiskPair R M N ⟶ exteriorDiskPair R M N) 1 := by
  intro h
  letI : IsIso (HomologicalComplex.homologyMap
      (0 : exteriorDiskPair R M N ⟶ exteriorDiskPair R M N) 1) :=
    (quasiIsoAt_iff_isIso_homologyMap _ 1).mp h
  have hz : 𝟙 ((exteriorDiskPair R M N).homology 1) = 0 := by
    rw [← cancel_mono (HomologicalComplex.homologyMap
      (0 : exteriorDiskPair R M N ⟶ exteriorDiskPair R M N) 1)]
    simp only [HomologicalComplex.homologyMap_zero, comp_zero]
  exact exteriorDiskPair_homology_identity_ne_zero R M N t ht hz

/-- The detected zero endomorphism is therefore not a quasi-isomorphism of complexes.

\(0:E(K)\to E(K)\text{ is not a quasi-isomorphism}\).

Source: derived here. -/
theorem exteriorDiskPair_zero_not_quasiIso (t : M ⊗[R] N) (ht : t ≠ 0) :
    ¬QuasiIso (0 : exteriorDiskPair R M N ⟶ exteriorDiskPair R M N) := by
  intro h
  exact exteriorDiskPair_zero_not_quasiIsoAt R M N t ht (h.quasiIsoAt 1)

/-- The image of the original zero quasi-isomorphism fails to be a quasi-isomorphism.

\(G(0_K)=0_{E(K)}\text{ is not a quasi-isomorphism}\).

Source: derived here. -/
theorem degreewiseExterior_diskPair_zero_image_not_quasiIso
    (t : M ⊗[R] N) (ht : t ≠ 0) :
    ¬QuasiIso ((G.mapHomologicalComplex (ComplexShape.down ℕ)).map
      (0 : ChainComplex.diskPair R M N ⟶ ChainComplex.diskPair R M N)) := by
  rw [Functor.map_zero]
  exact exteriorDiskPair_zero_not_quasiIso R M N t ht

/-- The degree-two functor cannot be additive when the mixed tensor component is nonzero.

\(M\otimes_RN\ni t\ne0\Longrightarrow G\text{ is not additive}\).

Source: derived here. -/
theorem degreewiseExterior_not_additive_of_mixed_tensor
    (t : M ⊗[R] N) (ht : t ≠ 0) : ¬G.Additive := by
  intro h
  letI : G.Additive := h
  apply exteriorDiskPair_not_contractible R M N t ht
  refine ⟨?_⟩
  simpa only [Functor.map_id, Functor.map_zero] using
    G.mapHomotopy (ChainComplex.diskPairContraction R M N)

end exteriorPower
