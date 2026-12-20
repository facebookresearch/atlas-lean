/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ExteriorDiskPairHomologyIso
public import MathlibExt.Algebra.Homology.DegreewiseWedgeSequenceNaturality

/-!
# Naturality of the disk-pair exterior homology computation

A pair of arbitrary module maps gives the block diagonal disk-pair map.
The mixed lift and readout commute with its exterior image. The actual
homology section is natural by the cycle universal property, and the
computed homology isomorphism identifies the induced homology map with
the tensor of the two module maps. No invertibility assumption is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM

namespace exteriorPower

open CategoryTheory Limits HomologicalComplex
open scoped TensorProduct

variable (R : Type uR) [CommRing R]
  {M N M' N' : ModuleCat.{uM} R} (a : M ⟶ M') (b : N ⟶ N')

/-- The mixed lift commutes with the exterior block diagonal map.

\(\Lambda^2(a\times b)\,\iota_{11}=\iota'_{11}(a\otimes b)\).

Source: derived here. -/
theorem diskPairMixedLift_naturality :
    (map 2 (a.hom.prodMap b.hom)).comp (diskPairMixedLift R M N) =
      (diskPairMixedLift R M' N').comp (TensorProduct.map a.hom b.hom) := by
  apply TensorProduct.ext
  intro m n
  change map 2 (a.hom.prodMap b.hom) (diskPairMixedLift R M N (m ⊗ₜ[R] n)) =
    diskPairMixedLift R M' N' (TensorProduct.map a.hom b.hom (m ⊗ₜ[R] n))
  rw [diskPairMixedLift_tmul, TensorProduct.map_tmul, diskPairMixedLift_tmul,
    LinearMap.congr_fun (twoTensorWedge_naturality R (M × N) (a.hom.prodMap b.hom))
      ((LinearMap.inl R M N m) ⊗ₜ[R] (LinearMap.inr R M N n)), TensorProduct.map_tmul]
  simp only [LinearMap.prodMap_apply, LinearMap.inl_apply, LinearMap.inr_apply, map_zero]

private theorem block_map_inl (x : ⋀[R]^2 M) :
    map 2 (a.hom.prodMap b.hom) (map 2 (LinearMap.inl R M N) x) =
      map 2 (LinearMap.inl R M' N') (map 2 a.hom x) := by
  change ((map 2 (a.hom.prodMap b.hom)).comp (map 2 (LinearMap.inl R M N))) x =
    ((map 2 (LinearMap.inl R M' N')).comp (map 2 a.hom)) x
  rw [← map_comp, ← map_comp]
  have h : (a.hom.prodMap b.hom).comp (LinearMap.inl R M N) =
      (LinearMap.inl R M' N').comp a.hom := by
    ext m
    simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.inl_apply, map_zero]
  rw [h]

private theorem block_map_inr (x : ⋀[R]^2 N) :
    map 2 (a.hom.prodMap b.hom) (map 2 (LinearMap.inr R M N) x) =
      map 2 (LinearMap.inr R M' N') (map 2 b.hom x) := by
  change ((map 2 (a.hom.prodMap b.hom)).comp (map 2 (LinearMap.inr R M N))) x =
    ((map 2 (LinearMap.inr R M' N')).comp (map 2 b.hom)) x
  rw [← map_comp, ← map_comp]
  have h : (a.hom.prodMap b.hom).comp (LinearMap.inr R M N) =
      (LinearMap.inr R M' N').comp b.hom := by
    ext n
    simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.inr_apply, map_zero]
  rw [h]

/-- The mixed readout commutes with the exterior block diagonal map on every exterior element.

\((a\otimes b)\pi_{11}=\pi'_{11}\Lambda^2(a\times b)\).

Source: derived here. -/
theorem diskPairMixedReadout_naturality :
    (TensorProduct.map a.hom b.hom).comp (diskPairMixedReadout R M N) =
      (diskPairMixedReadout R M' N').comp (map 2 (a.hom.prodMap b.hom)) := by
  apply LinearMap.ext
  intro x
  have h := congrArg (fun z => diskPairMixedReadout R M' N'
      (map 2 (a.hom.prodMap b.hom) z))
    (LinearMap.congr_fun (diskPairExterior_decomposition R M N) x)
  have hm : diskPairMixedReadout R M' N'
      (map 2 (a.hom.prodMap b.hom) (map 2 (LinearMap.inl R M N)
        (map 2 (LinearMap.fst R M N) x))) = 0 := by
    rw [block_map_inl]
    exact LinearMap.congr_fun (diskPairMixedReadout_inl R M' N') _
  have hn : diskPairMixedReadout R M' N'
      (map 2 (a.hom.prodMap b.hom) (map 2 (LinearMap.inr R M N)
        (map 2 (LinearMap.snd R M N) x))) = 0 := by
    rw [block_map_inr]
    exact LinearMap.congr_fun (diskPairMixedReadout_inr R M' N') _
  have hi : diskPairMixedReadout R M' N'
      (map 2 (a.hom.prodMap b.hom) (diskPairMixedLift R M N (diskPairMixedReadout R M N x))) =
        TensorProduct.map a.hom b.hom (diskPairMixedReadout R M N x) := by
    rw [LinearMap.congr_fun (diskPairMixedLift_naturality R a b),
      LinearMap.congr_fun (diskPairMixedReadout_lift R M' N')]
  change diskPairMixedReadout R M' N'
      (map 2 (a.hom.prodMap b.hom)
        (map 2 (LinearMap.inl R M N) (map 2 (LinearMap.fst R M N) x) +
          map 2 (LinearMap.inr R M N) (map 2 (LinearMap.snd R M N) x) +
            diskPairMixedLift R M N (diskPairMixedReadout R M N x))) =
    diskPairMixedReadout R M' N' (map 2 (a.hom.prodMap b.hom) x) at h
  simp only [map_add, hm, hn, hi, zero_add] at h
  exact h

/-- The pairwise disk chain map induces the corresponding degreewise exterior chain map.

\(E(a,b):E(K(M,N))\to E(K(M',N'))\).

Source: derived here. -/
def exteriorDiskPairMap : exteriorDiskPair R M N ⟶ exteriorDiskPair R M' N' :=
  (degreewiseWedgeKernelSequenceMap R (ComplexShape.down ℕ) (ChainComplex.diskPairMap R a b)).τ₃

/-- The mixed tensor module carries the tensor of the two module maps.

\(T(a,b)=a\otimes b\).

Source: derived here. -/
def diskPairMixedModuleMap : diskPairMixedModule R M N ⟶ diskPairMixedModule R M' N' :=
  ModuleCat.ofHom <| ULift.moduleEquiv.symm.toLinearMap.comp
    ((TensorProduct.map a.hom b.hom).comp ULift.moduleEquiv.toLinearMap)

/-- The lifted mixed cycle morphism commutes with these chain components.

\(E(a,b)_1\circ i_{11}=i'_{11}\circ T(a,b)\).

Source: derived here. -/
theorem exteriorDiskPairMixedPoint_naturality :
    exteriorDiskPairMixedPoint R M N ≫ (exteriorDiskPairMap R a b).f 1 =
      diskPairMixedModuleMap R a b ≫ exteriorDiskPairMixedPoint R M' N' := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  change map 2 (a.hom.prodMap b.hom) (diskPairMixedLift R M N x.down) =
    diskPairMixedLift R M' N' (TensorProduct.map a.hom b.hom x.down)
  exact LinearMap.congr_fun (diskPairMixedLift_naturality R a b) x.down

/-- The mixed homology section is natural in the two module maps.

\(H_1(E(a,b))I_{11}=I'_{11}T(a,b)\).

Source: derived here. -/
theorem exteriorDiskPairHomologySection_naturality :
    exteriorDiskPairHomologySection R M N ≫
        HomologicalComplex.homologyMap (exteriorDiskPairMap R a b) 1 =
      diskPairMixedModuleMap R a b ≫ exteriorDiskPairHomologySection R M' N' := by
  let c₀ := (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl)
  let k := (exteriorDiskPair R M N).liftCycles (exteriorDiskPairMixedPoint R M N) 0 c₀
    (exteriorDiskPairMixedPoint_cycle R M N)
  let l := (exteriorDiskPair R M' N').liftCycles (exteriorDiskPairMixedPoint R M' N') 0 c₀
    (exteriorDiskPairMixedPoint_cycle R M' N')
  have h : k ≫ HomologicalComplex.cyclesMap (exteriorDiskPairMap R a b) 1 =
      diskPairMixedModuleMap R a b ≫ l := by
    apply (cancel_mono ((exteriorDiskPair R M' N').iCycles 1)).mp
    simp only [k, l, Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.liftCycles_i_assoc, HomologicalComplex.liftCycles_i]
    exact exteriorDiskPairMixedPoint_naturality R a b
  calc
    exteriorDiskPairHomologySection R M N ≫
        HomologicalComplex.homologyMap (exteriorDiskPairMap R a b) 1 =
      (k ≫ HomologicalComplex.cyclesMap (exteriorDiskPairMap R a b) 1) ≫
        (exteriorDiskPair R M' N').homologyπ 1 := by
      simp only [exteriorDiskPairHomologySection, k, Category.assoc,
        HomologicalComplex.homologyπ_naturality]
    _ = (diskPairMixedModuleMap R a b ≫ l) ≫ (exteriorDiskPair R M' N').homologyπ 1 :=
      congrArg (fun f => f ≫ (exteriorDiskPair R M' N').homologyπ 1) h
    _ = _ := by
      simp only [exteriorDiskPairHomologySection, l, Category.assoc]

/-- The computed homology isomorphism identifies the induced map with the tensor map.

\(P'_{11}H_1(E(a,b))=T(a,b)P_{11}\).

Source: derived here. -/
theorem exteriorDiskPairHomologyIso_naturality :
    HomologicalComplex.homologyMap (exteriorDiskPairMap R a b) 1 ≫
        (exteriorDiskPairHomologyIso R M' N').hom =
      (exteriorDiskPairHomologyIso R M N).hom ≫ diskPairMixedModuleMap R a b := by
  apply (cancel_epi (exteriorDiskPairHomologyIso R M N).inv).mp
  change exteriorDiskPairHomologySection R M N ≫
      (HomologicalComplex.homologyMap (exteriorDiskPairMap R a b) 1 ≫
        exteriorDiskPairHomologyRetraction R M' N') =
    exteriorDiskPairHomologySection R M N ≫
      (exteriorDiskPairHomologyRetraction R M N ≫ diskPairMixedModuleMap R a b)
  calc
    _ = (exteriorDiskPairHomologySection R M N ≫
        HomologicalComplex.homologyMap (exteriorDiskPairMap R a b) 1) ≫
          exteriorDiskPairHomologyRetraction R M' N' := by rw [Category.assoc]
    _ = (diskPairMixedModuleMap R a b ≫ exteriorDiskPairHomologySection R M' N') ≫
        exteriorDiskPairHomologyRetraction R M' N' :=
      congrArg (fun f => f ≫ exteriorDiskPairHomologyRetraction R M' N')
        (exteriorDiskPairHomologySection_naturality R a b)
    _ = diskPairMixedModuleMap R a b := by
      rw [Category.assoc, exteriorDiskPairHomologyRetraction_section, Category.comp_id]
    _ = _ := by
      rw [← Category.assoc, exteriorDiskPairHomologyRetraction_section, Category.id_comp]

end exteriorPower
