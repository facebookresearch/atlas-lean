/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductActionKernelCokernelModuleCharts
public import MathlibExt.Algebra.Homology.ProductActionExactScalarRestriction
public import MathlibExt.Algebra.Homology.PiOperatorNativeExactSequences

/-!
# Original module exact rows remain exact under actual scalar restriction

The selected action defect has the native kernel/range and range/cokernel
module rows. Restricting scalars leaves their actual underlying maps
unchanged, retaining short exactness and both original scalar worlds.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS uM uN vC

namespace MathlibExt.ProductActionScalar

open CategoryTheory CategoryTheory.Limits MathlibExt.PiOperatorExact

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]
variable {M : Type uM} [Monoid M] {N : Type uN} [Monoid N]

local notation "P" => M × N
local notation "CS" => ModuleCat.{vC} S

/-- **The original module kernel/range row of the product-action defect is natively short exact.**
Let \(R,S\) be arbitrary rings, \(M,N\) monoids, and the original module carrier universe
independent of both ring and monoid universes. The actual scalar map is \(\phi:R\to S\), and
\(z\in M\) is central where its defect action is used.

For \(X\), central \(z\), and its original module endomorphism \(d_X\),
the native range restriction gives the actual short exact row
\(\ker(d_X.\mathrm{rangeRestrict})\to X.V\to\operatorname{range}d_X\).

Source: derived here.
-/
theorem productActionModuleKernelRange_shortExact (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) :
    (firstLoopActionDefect z hz X).hom.hom.rangeRestrict.shortComplexKer.ShortExact :=
  operatorKernelRange_shortExact (firstLoopActionDefect z hz X).hom.hom

/-- **The original module range/cokernel row is also natively short exact.**
Let \(R,S\) be arbitrary rings, \(M,N\) monoids, and the original module carrier universe
independent of both ring and monoid universes. The actual scalar map is \(\phi:R\to S\), and
\(z\in M\) is central where its defect action is used.

For the same \(X,z\), the actual module quotient by \(\operatorname{range}d_X\)
gives the native short exact row with its original range and quotient classes.

Source: derived here.
-/
theorem productActionModuleRangeCokernel_shortExact (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) :
    (firstLoopActionDefect z hz X).hom.hom.range.mkQ.shortComplexKer.ShortExact :=
  operatorRangeCokernel_shortExact (firstLoopActionDefect z hz X).hom.hom

/-- **Actual scalar restriction retains each native short exact module row.**
Let \(R,S\) be arbitrary rings, \(M,N\) monoids, and the original module carrier universe
independent of both ring and monoid universes. The actual scalar map is \(\phi:R\to S\), and
\(z\in M\) is central where its defect action is used.

For arbitrary \(\phi:R\to S\) and a native short exact \(S\)-module row \(K\),
the restricted row has the same original underlying functions, injective first map
and surjective last map. Hence it is short exact over \(R\), without flatness.

Source: derived here.
-/
theorem scalarRestriction_shortExact (φ : R →+* S) (K : ShortComplex CS)
    (hK : K.ShortExact) : (K.map (ModuleCat.restrictScalars φ)).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact K).mp hK.exact
  · exact (ModuleCat.mono_iff_injective K.f).mp hK.mono_f
  · exact (ModuleCat.epi_iff_surjective K.g).mp hK.epi_g

/-- **The actual kernel/range row remains short exact in the independent restricted scalar world.**
Let \(R,S\) be arbitrary rings, \(M,N\) monoids, and the original module carrier universe
independent of both ring and monoid universes. The actual scalar map is \(\phi:R\to S\), and
\(z\in M\) is central where its defect action is used.

For \(\phi,z,X\), native scalar restriction carries the original selected-defect
kernel/range row to a short exact \(R\)-module row with all original functions unchanged.

Source: derived here.
-/
theorem scalarRestriction_kernelRange_shortExact (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) :
    ((firstLoopActionDefect z hz X).hom.hom.rangeRestrict.shortComplexKer.map
      (ModuleCat.restrictScalars φ)).ShortExact :=
  scalarRestriction_shortExact φ _ (productActionModuleKernelRange_shortExact z hz X)

/-- **The actual range/cokernel row remains short exact after scalar restriction.**
Let \(R,S\) be arbitrary rings, \(M,N\) monoids, and the original module carrier universe
independent of both ring and monoid universes. The actual scalar map is \(\phi:R\to S\), and
\(z\in M\) is central where its defect action is used.

For the same independent \(R,S,M,N,\phi,z,X\), the restricted native quotient row
retains short exactness and its original range and quotient coefficient functions.

Source: derived here.
-/
theorem scalarRestriction_rangeCokernel_shortExact (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) :
    ((firstLoopActionDefect z hz X).hom.hom.range.mkQ.shortComplexKer.map
      (ModuleCat.restrictScalars φ)).ShortExact :=
  scalarRestriction_shortExact φ _ (productActionModuleRangeCokernel_shortExact z hz X)

end MathlibExt.ProductActionScalar
