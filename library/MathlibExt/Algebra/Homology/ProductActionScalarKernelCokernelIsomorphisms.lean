/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductActionExactScalarRestriction

/-!
# Exact scalar restriction gives actual native product-action kernel and cokernel isomorphisms

The exact native restriction functor gives canonical isomorphisms to
kernels and cokernels of the actually mapped defects. Their original
inclusion/projection and second-action coefficient equations are retained.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS uM uN vC

namespace MathlibExt.ProductActionScalar

open CategoryTheory CategoryTheory.Limits

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]
variable {M : Type uM} [Monoid M] {N : Type uN} [Monoid N]

local notation "P" => M × N
local notation "CR" => ModuleCat.{vC} R
local notation "CS" => ModuleCat.{vC} S

/-- **Actual scalar restriction identifies the native kernel of each mapped defect.**
Let \(R,S\) be arbitrary rings, \(M,N\) monoids, and the original module carrier universe
independent of both ring and monoid universes. The actual scalar map is \(\phi:R\to S\), and
\(z\in M\) is central where its defect action is used.

For \(R,S,\phi:R\to S\), central \(z\in M\), and a native product action \(X\),
the canonical map is \(H_\phi(\ker d_X)\simeq\ker(H_\phi(d_X))\).
Native exact restriction earns the isomorphism, without an expected-result premise.

Source: derived here.
-/
def scalarActionKernelIso (φ : R →+* S) (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action CS P) :
    (scalarActionRestriction φ).obj (kernel (firstLoopActionDefect z hz X)) ≅
      kernel ((scalarActionRestriction φ).map (firstLoopActionDefect z hz X)) := by
  letI := scalarActionRestriction_preservesKernel φ (firstLoopActionDefect z hz X)
  exact PreservesKernel.iso (scalarActionRestriction φ) (firstLoopActionDefect z hz X)

/-- **Exact restriction retains the original kernel inclusion square.**
Let \(R,S\) be arbitrary rings, \(M,N\) monoids, and the original module carrier universe
independent of both ring and monoid universes. The actual scalar map is \(\phi:R\to S\), and
\(z\in M\) is central where its defect action is used.

For the preceding \(\kappa_X\), one has
\(\kappa_X.\mathrm{hom}\,\iota_{H_\phi(d_X)}=H_\phi(\iota_{d_X})\),
as actual product-action coefficients on the independent scalar worlds.

Source: derived here.
-/
theorem scalarActionKernelIso_ι (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) :
    (scalarActionKernelIso φ z hz X).hom ≫
        kernel.ι ((scalarActionRestriction φ).map (firstLoopActionDefect z hz X)) =
      (scalarActionRestriction φ).map (kernel.ι (firstLoopActionDefect z hz X)) := by
  letI := scalarActionRestriction_preservesKernel φ (firstLoopActionDefect z hz X)
  simp only [scalarActionKernelIso, PreservesKernel.iso_hom, kernelComparison_comp_ι]

/-- **The second monoid action is retained by the exact scalar kernel isomorphism.**
Let \(R,S\) be arbitrary rings, \(M,N\) monoids, and the original module carrier universe
independent of both ring and monoid universes. The actual scalar map is \(\phi:R\to S\), and
\(z\in M\) is central where its defect action is used.

For \(n\in N\), the actual module coefficients of \(\kappa_X\) satisfy
\(\rho_{H_\phi\ker d_X}(1,n)\kappa_X=\kappa_X\rho_{\ker H_\phi d_X}(1,n)\).
This is native action compatibility, not a new second-kernel construction.

Source: derived here.
-/
theorem scalarActionKernelIso_second (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) (n : N) :
    (((scalarActionRestriction φ).obj (kernel (firstLoopActionDefect z hz X))).ρ (1, n)).asHom ≫
        (scalarActionKernelIso φ z hz X).hom.hom =
      (scalarActionKernelIso φ z hz X).hom.hom ≫
        ((kernel ((scalarActionRestriction φ).map (firstLoopActionDefect z hz X))).ρ (1, n)).asHom
            :=
  (scalarActionKernelIso φ z hz X).hom.comm (1, n)

/-- **The actual scalar kernel isomorphisms carry every original coefficient square.**
Let \(R,S\) be arbitrary rings, \(M,N\) monoids, and the original module carrier universe
independent of both ring and monoid universes. The actual scalar map is \(\phi:R\to S\), and
\(z\in M\) is central where its defect action is used.

For \(f:X\to Y\), the original defect square induces native kernel maps.
Their actual scalar-restricted maps commute with \(\kappa_X,\kappa_Y\), using
the actually mapped defects and original \(H_\phi(f)\).

Source: derived here.
-/
theorem scalarActionKernelIso_naturality (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) {X Y : Action CS P} (f : X ⟶ Y) :
    (scalarActionKernelIso φ z hz X).hom ≫
        kernel.map ((scalarActionRestriction φ).map (firstLoopActionDefect z hz X))
          ((scalarActionRestriction φ).map (firstLoopActionDefect z hz Y))
          ((scalarActionRestriction φ).map f) ((scalarActionRestriction φ).map f)
          (by rw [← Functor.map_comp, firstLoopActionDefect_coefficient_square z hz f,
                  Functor.map_comp]) =
      (scalarActionRestriction φ).map
        (kernel.map (firstLoopActionDefect z hz X) (firstLoopActionDefect z hz Y) f f
          (firstLoopActionDefect_coefficient_square z hz f)) ≫
        (scalarActionKernelIso φ z hz Y).hom := by
  letI := scalarActionRestriction_preservesKernel φ (firstLoopActionDefect z hz X)
  letI := scalarActionRestriction_preservesKernel φ (firstLoopActionDefect z hz Y)
  simp only [scalarActionKernelIso, PreservesKernel.iso_hom]
  exact kernelComparison_comp_kernel_map _ _ _ _ _ _

/-- **Actual scalar restriction identifies the original native cokernel.**
Let \(R,S\) be arbitrary rings, \(M,N\) monoids, and the original module carrier universe
independent of both ring and monoid universes. The actual scalar map is \(\phi:R\to S\), and
\(z\in M\) is central where its defect action is used.

For the same independent \(R,S,M,N\), \(\phi,z,X\), the canonical exact map is
\(H_\phi(\operatorname{coker}d_X)\simeq\operatorname{coker}(H_\phi(d_X))\),
with no flatness condition on \(\phi\).

Source: derived here.
-/
def scalarActionCokernelIso (φ : R →+* S) (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action CS P) :
    (scalarActionRestriction φ).obj (cokernel (firstLoopActionDefect z hz X)) ≅
      cokernel ((scalarActionRestriction φ).map (firstLoopActionDefect z hz X)) := by
  letI := scalarActionRestriction_preservesCokernel φ (firstLoopActionDefect z hz X)
  exact PreservesCokernel.iso (scalarActionRestriction φ) (firstLoopActionDefect z hz X)

/-- **The actual scalar cokernel isomorphism keeps the original projection.**
Let \(R,S\) be arbitrary rings, \(M,N\) monoids, and the original module carrier universe
independent of both ring and monoid universes. The actual scalar map is \(\phi:R\to S\), and
\(z\in M\) is central where its defect action is used.

Writing \(\chi_X\) for the preceding isomorphism,
\(H_\phi(\pi_{d_X})\chi_X.\mathrm{hom}=\pi_{H_\phi(d_X)}\),
on the actual original quotient coefficient classes.

Source: derived here.
-/
theorem scalarActionCokernelIso_π (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) :
    (scalarActionRestriction φ).map (cokernel.π (firstLoopActionDefect z hz X)) ≫
        (scalarActionCokernelIso φ z hz X).hom =
      cokernel.π ((scalarActionRestriction φ).map (firstLoopActionDefect z hz X)) := by
  letI := scalarActionRestriction_preservesCokernel φ (firstLoopActionDefect z hz X)
  exact PreservesCokernel.π_iso_hom _ _

/-- **The second monoid retains its original quotient action after scalar restriction.**
Let \(R,S\) be arbitrary rings, \(M,N\) monoids, and the original module carrier universe
independent of both ring and monoid universes. The actual scalar map is \(\phi:R\to S\), and
\(z\in M\) is central where its defect action is used.

For \(n\in N\), the actual coefficients of \(\chi_X\) satisfy the native
action square for \((1,n)\), preserving the same quotient classes in the new scalar world.

Source: derived here.
-/
theorem scalarActionCokernelIso_second (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) (n : N) :
    (((scalarActionRestriction φ).obj (cokernel (firstLoopActionDefect z hz X))).ρ (1, n)).asHom ≫
        (scalarActionCokernelIso φ z hz X).hom.hom =
      (scalarActionCokernelIso φ z hz X).hom.hom ≫
        ((cokernel ((scalarActionRestriction φ).map (firstLoopActionDefect z hz X))).ρ (1,
            n)).asHom :=
  (scalarActionCokernelIso φ z hz X).hom.comm (1, n)

end MathlibExt.ProductActionScalar
