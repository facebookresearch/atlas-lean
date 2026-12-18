/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OperatorDiagramCokernelElementCharts
public import Mathlib.CategoryTheory.Action.Limits

/-!
# Actual selected-loop defects are natural families of native action coefficients

The native action forgetful functor has a natural endomorphism for every
selected loop. Its actual difference from identity is a natural coefficient
family, requiring no centrality until the whole monoid diagram is retained.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM vC

namespace MathlibExt.ActionCentralLoop

open CategoryTheory CategoryTheory.Limits MathlibExt.OperatorDiagram

variable {R : Type uR} [Ring R]
variable {M : Type uM} [Monoid M]

local notation "C" => ModuleCat.{vC} R
local notation "U" => Action.forget C M

/-- **Every actual selected action loop is natural in its coefficient object.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

Let \(R\) be a ring, \(M\) a monoid, and \(U:\operatorname{Action}(\mathrm{Mod}_R,M)
\to\mathrm{Mod}_R\) the native forgetful functor. For any \(z\in M\), the actual
family has \(L_z(X)=\rho_X(z).\mathrm{asHom}\). No centrality assumption is used here.

Source: derived here.
-/
def selectedLoopFamily (z : M) : U ⟶ U where
  app X := (X.ρ z).asHom
  naturality X Y f := (f.comm z).symm

/-- **The actual selected-loop defect is a natural coefficient family.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For the same \(R,M,U,z\), put \(D_z=L_z-\mathrm{id}_U\). Thus
\(D_z(X)=\rho_X(z).\mathrm{asHom}-\mathrm{id}_{X.V}\), using the native additive
module morphisms with independent ring, monoid and module universes.

Source: derived here.
-/
def selectedLoopDefectFamily (z : M) : U ⟶ U := selectedLoopFamily z - 𝟙 U

/-- **The selected defect keeps its original module operator.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For an actual \(M\)-action \(X\), the parameter-family component is exactly
\(D_z(X)=\rho_X(z).\mathrm{asHom}-\mathrm{id}_{X.V}\).

Source: derived here.
-/
theorem selectedLoopDefectFamily_app (z : M) (X : Action C M) :
    (selectedLoopDefectFamily z).app X = (X.ρ z).asHom - 𝟙 X.V := rfl

/-- **Every native action coefficient intertwines the original selected defects.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For \(f:X\to Y\) in the native action category, the original carrier map satisfies
\(D_z(X)f.\mathrm{hom}=f.\mathrm{hom}D_z(Y)\), on the actual module carriers.

Source: derived here.
-/
theorem selectedLoopDefect_coefficient_square (z : M)
    {X Y : Action C M} (f : X ⟶ Y) :
    (selectedLoopDefectFamily z).app X ≫ f.hom =
      f.hom ≫ (selectedLoopDefectFamily z).app Y :=
  ((selectedLoopDefectFamily z).naturality f).symm

/-- **The native parameter-kernel family retains each actual selected-loop kernel element.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For \(K_z=\ker D_z\), \(q\in(K_z)_X\), and the native pointwise kernel chart,
the original carrier is \((\iota_{D_z})_X(q)\in X.V\). This is the actual
kernel of \(\rho_X(z)-1\), with no global or normal-subgroup invariants claim.

Source: derived here.
-/
theorem selectedLoopKernel_original_value (z : M) (X : Action C M)
    (q : (kernel (selectedLoopDefectFamily z)).obj X) :
    ((kernelElementChart U (selectedLoopDefectFamily z) X).hom q : X.V) =
      (kernel.ι (selectedLoopDefectFamily z)).app X q :=
  kernelElementChart_value U (selectedLoopDefectFamily z) X q

/-- **The native parameter-cokernel family retains each original defect quotient class.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For \(Q_z=\operatorname{coker}D_z\), the native chart of the original class
\((\pi_{D_z})_X(q)\) is exactly \([q]\in X.V/\operatorname{range}(D_z(X))\).

Source: derived here.
-/
theorem selectedLoopCokernel_original_class (z : M) (X : Action C M) (q : X.V) :
    (cokernelElementChart U (selectedLoopDefectFamily z) X).hom
      ((cokernel.π (selectedLoopDefectFamily z)).app X q) =
        ((selectedLoopDefectFamily z).app X).hom.range.mkQ q :=
  cokernelElementChart_project_value U (selectedLoopDefectFamily z) X q

end MathlibExt.ActionCentralLoop
