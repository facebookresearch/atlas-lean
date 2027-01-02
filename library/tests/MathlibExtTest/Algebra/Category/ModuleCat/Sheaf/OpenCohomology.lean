/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.CompactVanishing
public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.OpenMayerVietoris
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tests for the cohomology of open sets with values in sheaves of modules

Classes of degree zero are sections, restriction to the same open set is the identity, and the
connecting map of the Mayer-Vietoris sequence is additive. The cohomology of a sheaf of modules on
the real line vanishes in degrees at least two near every compact set, and in positive degrees near
every point.
-/

public section

universe w u

open CategoryTheory TopologicalSpace Opposite
open MathlibExt.Algebra.Category.ModuleCat.FlasqueModules
open MathlibExt.Algebra.Category.ModuleCat.OpenCohomology

namespace MathlibExtTest.Algebra.Category.ModuleCat.OpenCohomology

variable {X : TopCat.{u}} {R : TopCat.Sheaf RingCat.{u} X}

/-- The section attached to the identity of the free sheaf of modules generates it. -/
example (F : SheafOfModules.{u} R) (U : Opens X) (s : F.val.obj (op U)) :
    ((freeOpenEquiv F U).symm s).val.app (op U) (freeOpenEquiv (freeOpen R U) U (𝟙 _)) = s := by
  rw [← freeOpenEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

variable [HasExt.{w} (SheafOfModules.{u} R)] {M : SheafOfModules.{u} R} {q : ℕ}

example {U : Opens X} (ξ : Coh U M q) : restrict le_rfl ξ = ξ := restrict_refl ξ

example {W V U : Opens X} (h' : W ≤ V) (h : V ≤ U) (ξ : Coh U M q) :
    restrict h' (restrict h ξ) = restrict (h'.trans h) ξ := by
  rw [restrict_restrict]

example {A B : Opens X} (η θ : Coh (A ⊓ B) M q) : delta (η + θ) = delta η + delta θ :=
  delta_add η θ

example {A B : Opens X} : delta (0 : Coh (A ⊓ B) M q) = 0 := delta_zero

example (x : X) (M : SheafOfModules.{u} R) (q : ℕ) : AcyclicNear {x} M (q + 1) :=
  acyclicNear_singleton x M q

/-- Near a compact subset of the real line there is no cohomology of degree at least two. -/
example {R : TopCat.Sheaf RingCat.{0} (TopCat.of ℝ)} [HasExt.{w} (SheafOfModules.{0} R)]
    (M : SheafOfModules.{0} R) {K : Set (TopCat.of ℝ)} (hK : IsCompact K) (q : ℕ) (hq : 1 ≤ q) :
    AcyclicNear K M (q + 1) :=
  have : T2Space (TopCat.of ℝ) := inferInstanceAs (T2Space ℝ)
  acyclicNear_of_injective_coordinates 1 hK (fun _ x ↦ (show ℝ from x))
    (fun _ ↦ continuous_id.continuousOn) (fun _ _ _ _ h ↦ h 0) M q hq

end MathlibExtTest.Algebra.Category.ModuleCat.OpenCohomology
