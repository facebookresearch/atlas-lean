/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.LinearAlgebra.ExteriorPower.PositiveFunctor
public import MathlibExt.Algebra.Homology.SplitDiskPairComplex

/-!
# Positive-degree exterior complexes of disk pairs

The existing exterior-power functor maps the three-term disk pair degreewise when its
degree is positive. The resulting differentials and endpoint maps are the exterior images
of the disk-pair maps. The terms above degree two are zero objects.

\(E_n(K)_i=\Lambda^n(K_i),\qquad n>0\).

Source: derived here.
-/

@[expose] public noncomputable section

universe uR uM

namespace exteriorPower

open CategoryTheory Limits HomologicalComplex

variable (R : Type uR) [CommRing R] (n : ℕ) [NeZero n]
variable (M N : ModuleCat.{uM} R)

/-- Positive exterior degree is applied by the existing functor on homological complexes.

\(E_n(K)=\Lambda^n_{\mathrm{degreewise}}(K)\).

Source: derived here. -/
abbrev positiveExteriorDiskPair : ChainComplex (ModuleCat.{max uR uM} R) ℕ :=
  ((ModuleCat.exteriorPower.functor R n).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (ChainComplex.diskPair R M N)

/-- The degree-one term is the exterior power of the product of the two endpoint modules.

\(E_n(K)_1=\Lambda^n(M\times N)\).

Source: derived here. -/
theorem positiveExteriorDiskPair_X_one :
    (positiveExteriorDiskPair R n M N).X 1 = ModuleCat.of R (⋀[R]^n (M × N)) := rfl

/-- The outgoing differential is the exterior image of the first projection.

\(d_{E_n,1}=\Lambda^n(\mathrm{fst})\).

Source: derived here. -/
theorem positiveExteriorDiskPair_d_one :
    (positiveExteriorDiskPair R n M N).d 1 0 =
      ModuleCat.ofHom (_root_.exteriorPower.map n (LinearMap.fst R M N)) := rfl

/-- The incoming differential is the exterior image of the second inclusion.

\(d_{E_n,2}=\Lambda^n(\mathrm{inr})\).

Source: derived here. -/
theorem positiveExteriorDiskPair_d_two :
    (positiveExteriorDiskPair R n M N).d 2 1 =
      ModuleCat.ofHom (_root_.exteriorPower.map n (LinearMap.inr R M N)) := rfl

/-- The positive exterior disk pair has zero objects in every degree above two.

\(E_n(K)_{i+3}=0\).

Source: derived here. -/
theorem positiveExteriorDiskPair_isZero_high (i : ℕ) :
    IsZero ((positiveExteriorDiskPair R n M N).X (i + 3)) := by
  let Z := Fin 0 → M
  have hz : (LinearMap.id : Z →ₗ[R] Z) = 0 := by
    ext f j
    exact Fin.elim0 j
  have h := congrArg (_root_.exteriorPower.map n) hz
  rw [_root_.exteriorPower.map_id, linearMapExteriorPower_map_zero R n Z Z] at h
  have zero (x : ⋀[R]^n Z) : x = 0 := congrArg (fun f => f x) h
  letI : Subsingleton (⋀[R]^n Z) := ⟨fun x y => (zero x).trans (zero y).symm⟩
  change IsZero (ModuleCat.of R (⋀[R]^n Z))
  exact ModuleCat.isZero_of_subsingleton _

variable {M N}
variable {M' N' : ModuleCat.{uM} R} (a : M ⟶ M') (b : N ⟶ N')

/-- A pair of endpoint maps induces a chain map in every positive exterior degree.

\(E_n(a,b)=\Lambda^n_{\mathrm{degreewise}}K(a,b)\).

Source: derived here. -/
def positiveExteriorDiskPairMap :
    positiveExteriorDiskPair R n M N ⟶ positiveExteriorDiskPair R n M' N' :=
  ((ModuleCat.exteriorPower.functor R n).mapHomologicalComplex (ComplexShape.down ℕ)).map
    (ChainComplex.diskPairMap R a b)

/-- In degree one the endpoint map is the exterior image of the block-diagonal product map.

\(E_n(a,b)_1=\Lambda^n(a\times b)\).

Source: derived here. -/
theorem positiveExteriorDiskPairMap_f_one :
    (positiveExteriorDiskPairMap R n a b).f 1 =
      ModuleCat.ofHom (_root_.exteriorPower.map n (a.hom.prodMap b.hom)) := rfl

/-- The positive exterior disk-pair construction preserves identity endpoint maps.

\(E_n(1,1)=1\).

Source: derived here. -/
theorem positiveExteriorDiskPairMap_id :
    positiveExteriorDiskPairMap R n (𝟙 M) (𝟙 N) = 𝟙 (positiveExteriorDiskPair R n M N) := by
  unfold positiveExteriorDiskPairMap
  rw [ChainComplex.diskPairMap_id, Functor.map_id]

/-- The positive exterior disk-pair construction preserves composition of endpoint maps.

\(E_n(a'a,b'b)=E_n(a',b')\circ E_n(a,b)\).

Source: derived here. -/
theorem positiveExteriorDiskPairMap_comp
    {M'' N'' : ModuleCat.{uM} R} (a' : M' ⟶ M'') (b' : N' ⟶ N'') :
    positiveExteriorDiskPairMap R n (a ≫ a') (b ≫ b') =
      positiveExteriorDiskPairMap R n a b ≫ positiveExteriorDiskPairMap R n a' b' := by
  unfold positiveExteriorDiskPairMap
  rw [ChainComplex.diskPairMap_comp, Functor.map_comp]

end exteriorPower
