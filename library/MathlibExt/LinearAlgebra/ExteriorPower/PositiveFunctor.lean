/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
public import Mathlib.Algebra.Homology.Additive

/-!
# Zero maps in positive exterior degree

In a positive exterior degree, the exterior-power image of a zero module map is zero.
This property lets the existing exterior-power functor act degreewise on complexes of any
shape. Positivity is the condition that supplies a coordinate in each alternating tuple.

\(\Lambda^n(0)=0\quad(n>0)\).

Source: derived here.
-/

@[expose] public noncomputable section

universe uR uM uN

namespace exteriorPower

open CategoryTheory

variable (R : Type uR) [CommRing R] (n : ℕ) [NeZero n]

/-- The exterior-power map of a zero linear map is zero in positive degree.

\(\Lambda^n(0:M\to N)=0\quad(n>0)\).

Source: derived here. -/
theorem linearMapExteriorPower_map_zero
    (M : Type uM) (N : Type uN) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] :
    _root_.exteriorPower.map n (0 : M →ₗ[R] N) = 0 := by
  apply _root_.exteriorPower.linearMap_ext
  ext x
  change _root_.exteriorPower.map n (0 : M →ₗ[R] N) (_root_.exteriorPower.ιMulti R n x) = 0
  rw [_root_.exteriorPower.map_apply_ιMulti]
  change _root_.exteriorPower.ιMulti R n (fun _ => (0 : N)) = 0
  exact (_root_.exteriorPower.ιMulti R n).map_coord_zero (0 : Fin n) rfl

/-- Exterior-algebra zero maps vanish on every positive homogeneous degree.

\(\operatorname{ExteriorAlgebra}(0)(x)=0\) for \(x\in\Lambda^nM\), \(n>0\).

Source: derived here. -/
theorem exteriorAlgebraMap_zero_homogeneous
    (M : Type uM) (N : Type uN) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (x : ⋀[R]^n M) :
    ExteriorAlgebra.map (0 : M →ₗ[R] N) (x : ExteriorAlgebra R M) = 0 := by
  have h := congrArg (fun f => f x) (linearMapExteriorPower_map_zero R n M N)
  have hc := congrArg (fun y : ⋀[R]^n N => (y : ExteriorAlgebra R N)) h
  simpa only [_root_.exteriorPower.coe_map] using hc

/-- The exterior-power image of a zero map is zero in positive degree.

\(\Lambda^n(0:M\to N)=0\quad(n>0)\).

Source: derived here. -/
theorem moduleCatExteriorPower_map_zero (M N : ModuleCat.{uM} R) :
    ModuleCat.exteriorPower.map (0 : M ⟶ N) n = 0 := by
  exact congrArg ModuleCat.ofHom (linearMapExteriorPower_map_zero R n M N)

/-- The existing exterior-power functor preserves zero morphisms in positive degree.

\(\Lambda^n\text{ preserves zero morphisms}\quad(n>0)\).

Source: derived here. -/
instance moduleCatExteriorPower_preservesZeroMorphisms :
    (ModuleCat.exteriorPower.functor R n :
      ModuleCat.{uM} R ⥤ ModuleCat.{max uR uM} R).PreservesZeroMorphisms where
  map_zero M N := moduleCatExteriorPower_map_zero R n M N

end exteriorPower
