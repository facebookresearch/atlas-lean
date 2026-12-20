/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.TwoTensorKernelSymmetrization
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive
public import Mathlib.Algebra.Module.ULift

/-!
# The native two-homotopy of the wedge-kernel short complex

The native kernel inclusion and wedge map form a short complex of
modules. Canonical symmetrization and signed unshuffle give a homotopy
from twice its identity to zero. The endpoint equations are
`σi=2`, `μδ=2`, and the middle equation is `iσ+δμ=2`.
Native universe lifts place all three modules in one module category.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM

namespace exteriorPower

open CategoryTheory
open scoped TensorProduct

variable (R : Type uR) [CommRing R]
  (M : Type uM) [AddCommGroup M] [Module R M]

/-- The native short complex consists of the wedge kernel, tensor square and exterior square.

\(K_M:\ker\mu_M\xrightarrow{i_M}M\otimes M\xrightarrow{\mu_M}\wedge^2M\).

Source: derived here. -/
def twoTensorKernelComplex : ShortComplex (ModuleCat.{max uR uM} R) :=
  ShortComplex.moduleCatMk
    (ULift.moduleEquiv.symm.toLinearMap.comp
      ((LinearMap.ker (twoTensorWedge R M)).subtype.comp ULift.moduleEquiv.toLinearMap) :
        ULift.{uR} (LinearMap.ker (twoTensorWedge R M)) →ₗ[R] ULift.{uR} (M ⊗[R] M))
    (ULift.moduleEquiv.symm.toLinearMap.comp
      ((twoTensorWedge R M).comp ULift.moduleEquiv.toLinearMap) :
        ULift.{uR} (M ⊗[R] M) →ₗ[R] ULift.{uR} (⋀[R]^2 M))
    (by
      apply LinearMap.ext
      intro d
      apply ULift.ext
      change twoTensorWedge R M (d.down : M ⊗[R] M) = 0
      exact d.down.property)

/-- The first short-complex map is the native kernel inclusion on underlying modules.

\(i_M(d)=d\).

Source: derived here. -/
theorem twoTensorKernelComplex_f_down
    (d : ULift.{uR} (LinearMap.ker (twoTensorWedge R M))) :
    ((twoTensorKernelComplex R M).f d).down = (d.down : M ⊗[R] M) := rfl

/-- The second short-complex map evaluates the native tensor wedge map.

\(g_{K_M}(t)=\mu_M(t)\).

Source: derived here. -/
theorem twoTensorKernelComplex_g_down (t : ULift.{uR} (M ⊗[R] M)) :
    ((twoTensorKernelComplex R M).g t).down = twoTensorWedge R M t.down := rfl

/-- The wedge-kernel short complex is exact at its middle module.

\(\operatorname{im}i_M=\ker\mu_M\).

Source: derived here. -/
theorem twoTensorKernelComplex_exact : (twoTensorKernelComplex R M).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro t ht
  have h : twoTensorWedge R M t.down = 0 := by
    have e := congrArg ULift.down ht
    exact e
  refine ⟨ULift.up ⟨t.down, h⟩, ?_⟩
  apply ULift.ext
  rfl

/-- Its first map is injective.

\(\operatorname{Injective}(i_M)\).

Source: derived here. -/
theorem twoTensorKernelComplex_f_injective :
    Function.Injective (twoTensorKernelComplex R M).f := by
  intro d e h
  apply ULift.ext
  apply Subtype.ext
  exact congrArg ULift.down h

/-- Its second map is surjective.

\(\operatorname{Surjective}(\mu_M)\).

Source: derived here. -/
theorem twoTensorKernelComplex_g_surjective :
    Function.Surjective (twoTensorKernelComplex R M).g := by
  intro a
  obtain ⟨t, ht⟩ := twoTensorWedge_surjective R M a.down
  refine ⟨ULift.up t, ?_⟩
  apply ULift.ext
  exact ht

/-- The kernel inclusion and wedge map form a native short exact sequence.

\(0\to\ker\mu_M\to M\otimes M\to\wedge^2M\to0\).

Source: derived here. -/
theorem twoTensorKernelComplex_shortExact : (twoTensorKernelComplex R M).ShortExact where
  exact := twoTensorKernelComplex_exact R M
  mono_f := by
    rw [ModuleCat.mono_iff_injective]
    exact twoTensorKernelComplex_f_injective R M
  epi_g := by
    rw [ModuleCat.epi_iff_surjective]
    exact twoTensorKernelComplex_g_surjective R M

/-- Symmetrization and unshuffle are the actual native homotopy from twice identity to zero.

\(2,1_{K_M}\simeq0\), with degree-two homotopy maps \(\sigma_M,\delta_M\).

Source: derived here. -/
def twoTensorKernelHomotopy :
    ShortComplex.Homotopy ((2 : ℕ) • (𝟙 (twoTensorKernelComplex R M))) 0 where
  h₀ := 0
  h₁ := ModuleCat.ofHom <| ULift.moduleEquiv.symm.toLinearMap.comp
    ((twoTensorKernelSymmetrization R M).comp ULift.moduleEquiv.toLinearMap)
  h₂ := ModuleCat.ofHom <| ULift.moduleEquiv.symm.toLinearMap.comp
    ((twoTensorUnshuffle R M).comp ULift.moduleEquiv.toLinearMap)
  h₃ := 0
  h₀_f := by simp
  g_h₃ := by simp
  comm₁ := by
    simp only [two_nsmul, ShortComplex.add_τ₁, ShortComplex.id_τ₁,
      ShortComplex.zero_τ₁, add_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro d
    apply ULift.ext
    change d.down + d.down = twoTensorKernelSymmetrization R M (d.down : M ⊗[R] M)
    simpa only [two_smul] using (kernelSymmetrization_subtype R M d.down).symm
  comm₂ := by
    simp only [two_nsmul, ShortComplex.add_τ₂, ShortComplex.id_τ₂,
      ShortComplex.zero_τ₂, add_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    apply ULift.ext
    change t.down + t.down = twoTensorUnshuffle R M (twoTensorWedge R M t.down) +
      (twoTensorKernelSymmetrization R M t.down : M ⊗[R] M)
    have h := LinearMap.congr_fun (subtype_symmetrization_add_unshuffle_wedge R M) t.down
    change (twoTensorKernelSymmetrization R M t.down : M ⊗[R] M) +
      twoTensorUnshuffle R M (twoTensorWedge R M t.down) = (2 : R) • t.down at h
    rw [two_smul] at h
    exact h.symm.trans (add_comm _ _)
  comm₃ := by
    simp only [two_nsmul, ShortComplex.add_τ₃, ShortComplex.id_τ₃,
      ShortComplex.zero_τ₃, zero_add, add_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply ULift.ext
    change a.down + a.down = twoTensorWedge R M (twoTensorUnshuffle R M a.down)
    have h := LinearMap.congr_fun (twoTensorWedge_comp_unshuffle R M) a.down
    change twoTensorWedge R M (twoTensorUnshuffle R M a.down) = (2 : R) • a.down at h
    simpa only [two_smul] using h.symm

/-- The two adjacent homotopy components compose to zero.

\(\sigma_M\delta_M=0\text{ on }K_M\).

Source: derived here. -/
theorem twoTensorKernelHomotopy_square_zero :
    (twoTensorKernelHomotopy R M).h₂ ≫ (twoTensorKernelHomotopy R M).h₁ = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply ULift.ext
  change twoTensorKernelSymmetrization R M (twoTensorUnshuffle R M a.down) = 0
  exact LinearMap.congr_fun (kernelSymmetrization_comp_unshuffle R M) a.down

/-- The native homotopy identifies the induced homology maps of twice identity and zero.

\(H(2,1_{K_M})=H(0)\).

Source: derived here. -/
theorem twoTensorKernelHomotopy_homologyMap
    [(twoTensorKernelComplex R M).HasHomology] :
    ShortComplex.homologyMap ((2 : ℕ) • (𝟙 (twoTensorKernelComplex R M))) =
      ShortComplex.homologyMap (0 : twoTensorKernelComplex R M ⟶ twoTensorKernelComplex R M) :=
  (twoTensorKernelHomotopy R M).homologyMap_congr

end exteriorPower
