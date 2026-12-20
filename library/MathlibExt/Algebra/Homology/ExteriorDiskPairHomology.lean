/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitDiskPairComplex
public import MathlibExt.Algebra.Homology.ExteriorDiskPairMixed
public import MathlibExt.Algebra.Homology.DegreewiseWedgeKernelSequence
public import Mathlib.Algebra.Module.ULift

/-!
# The split mixed component in exterior disk-pair homology

The degreewise exterior square of the contractible disk pair has
differentials `Λ²(inr)` and `Λ²(fst)`. The mixed product injection is a
cycle, while the mixed coordinate annihilates incoming boundaries. Their
characteristic identity gives a split inclusion of `M⊗N` into the actual
degree-one homology. Thus a nonzero mixed tensor gives a nonzero homology
class without a basis or characteristic hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM

namespace exteriorPower

open CategoryTheory Limits HomologicalComplex
open scoped TensorProduct

variable (R : Type uR) [CommRing R] (M N : ModuleCat.{uM} R)

/-- The exterior disk pair is the degreewise exterior complex of the disk pair.

\(E(K)_i=\Lambda^2(K_i),\quad d_{E(K)}=\Lambda^2(d_K)\).

Source: derived here. -/
def exteriorDiskPair : ChainComplex (ModuleCat.{max uR uM} R) ℕ :=
  (degreewiseWedgeKernelSequence R (ComplexShape.down ℕ) (ChainComplex.diskPair R M N)).X₃

/-- The mixed tensor module is lifted to the common coefficient universe.

\(T_{11}=M\otimes_R N\).

Source: derived here. -/
abbrev diskPairMixedModule := ModuleCat.of R (ULift.{uR} (M ⊗[R] N))

/-- The mixed injection is a degree-one cycle morphism of the exterior disk pair.

\(i_{11}:T_{11}\to E(K)_1\).

Source: derived here. -/
def exteriorDiskPairMixedPoint : diskPairMixedModule R M N ⟶ (exteriorDiskPair R M N).X 1 :=
  ModuleCat.ofHom <| ULift.moduleEquiv.symm.toLinearMap.comp
    ((diskPairMixedLift R M N).comp ULift.moduleEquiv.toLinearMap)

/-- The mixed coordinate is the degree-one readout of the exterior disk pair.

\(p_{11}:E(K)_1\to T_{11}\).

Source: derived here. -/
def exteriorDiskPairMixedReadout : (exteriorDiskPair R M N).X 1 ⟶ diskPairMixedModule R M N :=
  ModuleCat.ofHom <| ULift.moduleEquiv.symm.toLinearMap.comp
    ((diskPairMixedReadout R M N).comp ULift.moduleEquiv.toLinearMap)

/-- The mixed point is annihilated by the outgoing differential.

\(\Lambda^2(\operatorname{fst})\circ i_{11}=0\).

Source: derived here. -/
theorem exteriorDiskPairMixedPoint_cycle :
    exteriorDiskPairMixedPoint R M N ≫ (exteriorDiskPair R M N).d 1 0 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  apply ULift.ext
  change map 2 (LinearMap.fst R M N) (diskPairMixedLift R M N t.down) = 0
  exact LinearMap.congr_fun (diskPairMixedLift_fst R M N) t.down

/-- The mixed readout annihilates the incoming differential.

\(p_{11}\circ\Lambda^2(\operatorname{inr})=0\).

Source: derived here. -/
theorem exteriorDiskPairMixedReadout_boundary :
    (exteriorDiskPair R M N).d 2 1 ≫ exteriorDiskPairMixedReadout R M N = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  apply ULift.ext
  change diskPairMixedReadout R M N (map 2 (LinearMap.inr R M N) t.down) = 0
  exact LinearMap.congr_fun (diskPairMixedReadout_inr R M N) t.down

/-- Before passing to homology the readout retracts the mixed point.

\(p_{11}\circ i_{11}=\mathrm{id}_{T_{11}}\).

Source: derived here. -/
theorem exteriorDiskPairMixedReadout_point :
    exteriorDiskPairMixedPoint R M N ≫ exteriorDiskPairMixedReadout R M N =
      𝟙 (diskPairMixedModule R M N) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  apply ULift.ext
  change diskPairMixedReadout R M N (diskPairMixedLift R M N t.down) = t.down
  exact LinearMap.congr_fun (diskPairMixedReadout_lift R M N) t.down

/-- The cycle point gives a morphism into the degree-one homology.

\(I_{11}:T_{11}\to H_1(E(K))\).

Source: derived here. -/
def exteriorDiskPairHomologySection :
    diskPairMixedModule R M N ⟶ (exteriorDiskPair R M N).homology 1 :=
  (exteriorDiskPair R M N).liftCycles (exteriorDiskPairMixedPoint R M N) 0
    ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl))
    (exteriorDiskPairMixedPoint_cycle R M N) ≫ (exteriorDiskPair R M N).homologyπ 1

/-- The readout descends through opcycles and restricts to the homology object.

\(P_{11}:H_1(E(K))\to T_{11}\).

Source: derived here. -/
def exteriorDiskPairHomologyRetraction :
    (exteriorDiskPair R M N).homology 1 ⟶ diskPairMixedModule R M N :=
  (exteriorDiskPair R M N).homologyι 1 ≫
    (exteriorDiskPair R M N).descOpcycles (exteriorDiskPairMixedReadout R M N) 2
      ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl))
      (exteriorDiskPairMixedReadout_boundary R M N)

/-- The homology readout retracts the mixed homology section.

\(P_{11}\circ I_{11}=\mathrm{id}_{T_{11}}\).

Source: derived here. -/
theorem exteriorDiskPairHomologyRetraction_section :
    exteriorDiskPairHomologySection R M N ≫ exteriorDiskPairHomologyRetraction R M N =
      𝟙 (diskPairMixedModule R M N) := by
  simp only [exteriorDiskPairHomologySection, exteriorDiskPairHomologyRetraction,
    Category.assoc, HomologicalComplex.homology_π_ι_assoc,
    HomologicalComplex.liftCycles_i_assoc, HomologicalComplex.p_descOpcycles]
  exact exteriorDiskPairMixedReadout_point R M N

/-- The mixed homology section is split monic in the module category.

\(I_{11}\text{ is split monic}\).

Source: derived here. -/
def exteriorDiskPairHomologySplitMono : SplitMono (exteriorDiskPairHomologySection R M N) where
  retraction := exteriorDiskPairHomologyRetraction R M N
  id := exteriorDiskPairHomologyRetraction_section R M N

/-- The mixed homology section is injective on module elements.

\(I_{11}(t)=I_{11}(s)\Longrightarrow t=s\).

Source: derived here. -/
theorem exteriorDiskPairHomologySection_injective :
    Function.Injective (exteriorDiskPairHomologySection R M N) := by
  letI : IsSplitMono (exteriorDiskPairHomologySection R M N) :=
    ⟨⟨exteriorDiskPairHomologySplitMono R M N⟩⟩
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

/-- A nonzero tensor gives a detected nonzero class in degree-one exterior homology.

\(t\ne0\Longrightarrow I_{11}(t)\ne0\).

Source: derived here. -/
theorem exteriorDiskPair_mixedClass_ne_zero (t : M ⊗[R] N) (ht : t ≠ 0) :
    exteriorDiskPairHomologySection R M N (ULift.up t) ≠ 0 := by
  intro h
  have e : (ULift.up t : ULift.{uR} (M ⊗[R] N)) = 0 :=
    exteriorDiskPairHomologySection_injective R M N (by simpa only [map_zero] using h)
  exact ht (congrArg ULift.down e)

end exteriorPower
