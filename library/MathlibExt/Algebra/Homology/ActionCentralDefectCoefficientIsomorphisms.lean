/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ActionCentralDefectRangeCokernelFunctor
public import MathlibExt.Algebra.Homology.OperatorExactDiagramIdentityAndInverse

/-!
# The actual central-loop coefficient functors reflect original action isomorphisms

The published full native exact-diagram reflection and native action
coefficient inverse criterion show that the two actual coefficient
functors detect precisely the original invertible action maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM vC

namespace MathlibExt.ActionCentralLoop

open CategoryTheory MathlibExt.OperatorDiagram

variable {R : Type uR} [Ring R]
variable {M : Type uM} [Monoid M]

local notation "C" => ModuleCat.{vC} R
local notation "A" => (Action.functorCategoryEquivalence C M).functor

/-- **The actual central-loop kernel/range functor detects coefficient isomorphisms.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For central \(z\), a native coefficient \(f:X\to Y\) is invertible if and
only if its full native kernel/range diagram map is. Original middle components
and the native action inverse criterion earn the reflection.

Source: derived here.
-/
theorem centralDefectKernelRangeFunctor_isIso_iff (z : M)
    (hz : ∀ m : M, z * m = m * z) {X Y : Action C M} (f : X ⟶ Y) :
    IsIso ((centralDefectKernelRangeFunctor z hz).map f) ↔ IsIso f := by
  constructor
  · intro h
    have ha : IsIso (A.map f) :=
      (kernelRangeDiagramIntertwiner_isIso_iff _ _ (A.map f)
        (centralLoopDiagramDefect_coefficient_square z hz f)).mp h
    letI := ha
    letI : IsIso f.hom := by
      change IsIso ((A.map f).app PUnit.unit)
      infer_instance
    infer_instance
  · intro h
    letI := h
    infer_instance

/-- **The actual central-loop range/cokernel functor detects the same action isomorphisms.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For the same \(R,M,z\) and actual coefficient \(f\), the native quotient-row
diagram map is invertible exactly when \(f\) is, without an expected-result isomorphism premise.

Source: derived here.
-/
theorem centralDefectRangeCokernelFunctor_isIso_iff (z : M)
    (hz : ∀ m : M, z * m = m * z) {X Y : Action C M} (f : X ⟶ Y) :
    IsIso ((centralDefectRangeCokernelFunctor z hz).map f) ↔ IsIso f := by
  constructor
  · intro h
    have ha : IsIso (A.map f) :=
      (rangeCokernelDiagramIntertwiner_isIso_iff _ _ (A.map f)
        (centralLoopDiagramDefect_coefficient_square z hz f)).mp h
    letI := ha
    letI : IsIso f.hom := by
      change IsIso ((A.map f).app PUnit.unit)
      infer_instance
    infer_instance
  · intro h
    letI := h
    infer_instance

end MathlibExt.ActionCentralLoop
