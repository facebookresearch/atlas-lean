/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# A selected first-action defect retains both original monoid actions

A genuinely central first-monoid element defines a native endomorphism
of each product action. Its defect and natural identity-family retain
both monoid actions; native action kernels and cokernels need no new factory.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN vC

namespace MathlibExt.ProductActionScalar

open CategoryTheory CategoryTheory.Limits

variable {R : Type uR} [Ring R]
variable {M : Type uM} [Monoid M] {N : Type uN} [Monoid N]

local notation "C" => ModuleCat.{vC} R
local notation "P" => M × N

/-- **The selected first-action element is central in the actual product monoid.**
Let \(R\) be a ring, \(M,N\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier universe.
The original objects are native \(M\times N\)-actions; the selected first loop is \((z,1)\), with
\(z\in M\) central.

For monoids \(M,N\) and \(z\in M\) with \(zm=mz\) for every \(m\),
the actual element \((z,1)\in M\times N\) commutes with every pair \((m,n)\).
No centrality condition on the second monoid is required.

Source: derived here.
-/
theorem firstLoop_central (z : M) (hz : ∀ m : M, z * m = m * z) (p : P) :
    (z, (1 : N)) * p = p * (z, (1 : N)) := by
  apply Prod.ext
  · exact hz p.1
  · simp

/-- **The original first-loop action is a native endomorphism retaining both actions.**
Let \(R\) be a ring, \(M,N\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier universe.
The original objects are native \(M\times N\)-actions; the selected first loop is \((z,1)\), with
\(z\in M\) central.

For a ring \(R\), native product action \(X\), and central \(z\in M\),
the actual action morphism has module map \(\rho_X(z,1).\mathrm{asHom}\).
Its full product-action squares are earned from the original monoid commutation.

Source: derived here.
-/
def firstLoopActionEnd (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action C P) : X ⟶ X where
  hom := (X.ρ (z, 1)).asHom
  comm p := by
    have h : X.ρ (z, 1) * X.ρ p = X.ρ p * X.ρ (z, 1) := by
      rw [← map_mul, ← map_mul, firstLoop_central z hz p]
    exact congrArg (fun e : End X.V => e.asHom) h

/-- **The selected defect is an actual native product-action endomorphism.**
Let \(R\) be a ring, \(M,N\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier universe.
The original objects are native \(M\times N\)-actions; the selected first loop is \((z,1)\), with
\(z\in M\) central.

For \(R,M,N,X,z\) above, set \(d_X=\rho_X(z,1)-\mathrm{id}_X\) in the
native action category. Its underlying module map retains the original first loop.

Source: derived here.
-/
def firstLoopActionDefect (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action C P) : X ⟶ X := firstLoopActionEnd z hz X - 𝟙 X

/-- **The actual product-action defect keeps its original module coefficient.**
Let \(R\) be a ring, \(M,N\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier universe.
The original objects are native \(M\times N\)-actions; the selected first loop is \((z,1)\), with
\(z\in M\) central.

For \(X,z,h_z\), the module map is exactly
\(d_X.\mathrm{hom}=\rho_X(z,1).\mathrm{asHom}-\mathrm{id}_{X.V}\).

Source: derived here.
-/
theorem firstLoopActionDefect_hom (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action C P) :
    (firstLoopActionDefect z hz X).hom = (X.ρ (z, 1)).asHom - 𝟙 X.V := rfl

/-- **Every original product-action coefficient intertwines the selected defects.**
Let \(R\) be a ring, \(M,N\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier universe.
The original objects are native \(M\times N\)-actions; the selected first loop is \((z,1)\), with
\(z\in M\) central.

For a native coefficient \(f:X\to Y\), the original full action square gives
\(d_Xf=fd_Y\), retaining the actual module and both monoid actions.

Source: derived here.
-/
theorem firstLoopActionDefect_coefficient_square (z : M)
    (hz : ∀ m : M, z * m = m * z) {X Y : Action C P} (f : X ⟶ Y) :
    firstLoopActionDefect z hz X ≫ f = f ≫ firstLoopActionDefect z hz Y := by
  apply Action.hom_ext
  change ((X.ρ (z, 1)).asHom - 𝟙 X.V) ≫ f.hom =
    f.hom ≫ ((Y.ρ (z, 1)).asHom - 𝟙 Y.V)
  rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
    f.comm (z, 1)]

/-- **The actual selected defects form a natural identity-family of product actions.**
Let \(R\) be a ring, \(M,N\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier universe.
The original objects are native \(M\times N\)-actions; the selected first loop is \((z,1)\), with
\(z\in M\) central.

For central \(z\), the natural endomorphism of the native identity functor
has component \(d_X\). Its native kernels and cokernels therefore retain both
actions and all original coefficient maps.

Source: derived here.
-/
def firstLoopActionDefectFamily (z : M) (hz : ∀ m : M, z * m = m * z) :
    𝟭 (Action C P) ⟶ 𝟭 (Action C P) where
  app X := firstLoopActionDefect z hz X
  naturality X Y f := (firstLoopActionDefect_coefficient_square z hz f).symm

end MathlibExt.ProductActionScalar
