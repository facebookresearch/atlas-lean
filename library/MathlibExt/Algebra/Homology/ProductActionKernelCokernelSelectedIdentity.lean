/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductActionCentralDefect

/-!
# The selected first loop acts identically on its native action kernel and cokernel

Native kernel and cokernel equations make the original selected defect
zero on these action objects. Only the first selected loop becomes
identity; the independent second monoid action is retained.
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

/-- **The actual selected defect is zero on its native product-action kernel.**
Let \(R\) be a ring, \(M,N\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier universe.
The original objects are native \(M\times N\)-actions; the selected first loop is \((z,1)\), with
\(z\in M\) central.

For a native product action \(X\) and central \(z\in M\), put \(K=\ker d_X\).
Its original defect satisfies \(d_K=0\), by the actual kernel inclusion and
the original coefficient square; no second-kernel construction is needed.

Source: derived here.
-/
theorem productActionKernel_selected_defect_zero (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action C P) :
    firstLoopActionDefect z hz (kernel (firstLoopActionDefect z hz X)) = 0 := by
  apply (cancel_mono (kernel.ι (firstLoopActionDefect z hz X))).mp
  rw [firstLoopActionDefect_coefficient_square z hz (kernel.ι (firstLoopActionDefect z hz X)),
    kernel.condition, zero_comp]

/-- **The original first loop is identity on the native action kernel.**
Let \(R\) be a ring, \(M,N\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier universe.
The original objects are native \(M\times N\)-actions; the selected first loop is \((z,1)\), with
\(z\in M\) central.

For the same \(R,M,N,X,z\), the actual module action satisfies
\(\rho_K(z,1).\mathrm{asHom}=\mathrm{id}_{K.V}\). This concerns the one selected loop,
not the independent second action or a global invariants factory.

Source: derived here.
-/
theorem productActionKernel_selected_identity (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action C P) :
    ((kernel (firstLoopActionDefect z hz X)).ρ (z, 1)).asHom =
      𝟙 (kernel (firstLoopActionDefect z hz X)).V := by
  have h := congrArg (fun f : kernel (firstLoopActionDefect z hz X) ⟶
    kernel (firstLoopActionDefect z hz X) => f.hom)
      (productActionKernel_selected_defect_zero z hz X)
  exact sub_eq_zero.mp h

/-- **The actual selected defect is zero on its native product-action cokernel.**
Let \(R\) be a ring, \(M,N\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier universe.
The original objects are native \(M\times N\)-actions; the selected first loop is \((z,1)\), with
\(z\in M\) central.

For \(Q=\operatorname{coker}d_X\), the original quotient coefficient square and
the native epic projection give \(d_Q=0\), preserving the full second action.

Source: derived here.
-/
theorem productActionCokernel_selected_defect_zero (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action C P) :
    firstLoopActionDefect z hz (cokernel (firstLoopActionDefect z hz X)) = 0 := by
  apply (cancel_epi (cokernel.π (firstLoopActionDefect z hz X))).mp
  rw [← firstLoopActionDefect_coefficient_square z hz
    (cokernel.π (firstLoopActionDefect z hz X)), cokernel.condition, comp_zero]

/-- **The original selected first loop acts identically on the native quotient.**
Let \(R\) be a ring, \(M,N\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier universe.
The original objects are native \(M\times N\)-actions; the selected first loop is \((z,1)\), with
\(z\in M\) central.

For the same actual \(Q\), one has
\(\rho_Q(z,1).\mathrm{asHom}=\mathrm{id}_{Q.V}\), while all other original
monoid coefficients remain those of the native action cokernel.

Source: derived here.
-/
theorem productActionCokernel_selected_identity (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action C P) :
    ((cokernel (firstLoopActionDefect z hz X)).ρ (z, 1)).asHom =
      𝟙 (cokernel (firstLoopActionDefect z hz X)).V := by
  have h := congrArg (fun f : cokernel (firstLoopActionDefect z hz X) ⟶
    cokernel (firstLoopActionDefect z hz X) => f.hom)
      (productActionCokernel_selected_defect_zero z hz X)
  exact sub_eq_zero.mp h

end MathlibExt.ProductActionScalar
