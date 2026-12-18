/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ActionSelectedLoopDefectFamilies

/-!
# Native selected-loop kernel and cokernel coefficient functors are additive

The native kernel and cokernel families use the actual action forgetful functor.
Their original inclusions and projections earn addition on coefficient maps,
without assuming additivity of an induced assignment or a preservation outcome.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM vC

namespace MathlibExt.ActionCentralLoop

open CategoryTheory CategoryTheory.Limits

variable {R : Type uR} [Ring R]
variable {M : Type uM} [Monoid M]

local notation "C" => ModuleCat.{vC} R
local notation "U" => Action.forget C M

/-- **The actual selected-loop kernel coefficient functor is additive.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For a ring \(R\), monoid \(M\), and selected \(z\in M\), the native functor
\(K_z=\ker D_z:\operatorname{Action}(\mathrm{Mod}_R,M)\to\mathrm{Mod}_R\)
preserves coefficient addition. Its original inclusion and native action-forgetful
additivity earn the law, with no centrality or kernel-preservation assumption.

Source: derived here.
-/
instance selectedLoopKernelFunctor_additive (z : M) :
    (kernel (selectedLoopDefectFamily z) : Action C M ⥤ C).Additive where
  map_add {X Y} f g := by
    apply (cancel_mono ((kernel.ι (selectedLoopDefectFamily z)).app Y)).mp
    rw [(kernel.ι (selectedLoopDefectFamily z)).naturality (f + g), Preadditive.add_comp,
      (kernel.ι (selectedLoopDefectFamily z)).naturality f,
      (kernel.ι (selectedLoopDefectFamily z)).naturality g, U.map_add, Preadditive.comp_add]

/-- **The actual selected-loop cokernel coefficient functor is additive.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For the same independently sized \(R,M,z\), the native functor
\(Q_z=\operatorname{coker}D_z\) preserves addition of original action coefficients.
The actual epic projection and native forgetful functor earn this law; no quotient
exactness or tensor-preservation conclusion is assumed.

Source: derived here.
-/
instance selectedLoopCokernelFunctor_additive (z : M) :
    (cokernel (selectedLoopDefectFamily z) : Action C M ⥤ C).Additive where
  map_add {X Y} f g := by
    apply (cancel_epi ((cokernel.π (selectedLoopDefectFamily z)).app X)).mp
    rw [← (cokernel.π (selectedLoopDefectFamily z)).naturality (f + g), Preadditive.comp_add,
      ← (cokernel.π (selectedLoopDefectFamily z)).naturality f,
      ← (cokernel.π (selectedLoopDefectFamily z)).naturality g, U.map_add, Preadditive.add_comp]

end MathlibExt.ActionCentralLoop
