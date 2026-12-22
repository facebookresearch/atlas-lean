/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The kernel sequence of a submodule quotient factor

For submodules `P ≤ Q`, the factor map `M/P → M/Q` is surjective.
Its linear kernel therefore gives a short exact sequence. The kernel
is exactly the image of `Q` under the projection `M → M/P`.
These statements keep the quotient objects and representatives.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR v

namespace Submodule

variable {R : Type uR} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {P Q : Submodule R M}

/-- **The first endpoint is the kernel of the quotient factor.**
The order hypothesis supplies the existing `Submodule.factor`.
-/
abbrev factorKernel (h : P ≤ Q) : Submodule R (M ⧸ P) :=
  LinearMap.ker (Submodule.factor h)

/-- **The factor kernel is the image of the larger submodule.**
This is the `ker_mapQ` computation for the identity of `M`.
-/
theorem factorKernel_eq_image (h : P ≤ Q) :
    factorKernel h = Q.map P.mkQ := by
  change LinearMap.ker (P.mapQ Q LinearMap.id h) = Q.map P.mkQ
  rw [Submodule.ker_mapQ, Submodule.comap_id]

/-- **A representative lies in the factor kernel exactly when it lies in `Q`.**
The equality tests membership in the quotient, independently
of any choice of representative for a kernel element.
-/
@[simp]
theorem mkQ_mem_factorKernel_iff (h : P ≤ Q) (x : M) :
    P.mkQ x ∈ factorKernel h ↔ x ∈ Q := by
  change Submodule.factor h (P.mkQ x) = 0 ↔ x ∈ Q
  rw [Submodule.factor_mk]
  exact Submodule.Quotient.mk_eq_zero _
/-- **Every factor-kernel element has a representative in `Q`.**
Surjectivity of the projection gives the representative and the
previous membership equation gives its containment.
-/
theorem factorKernel_exists_representative (h : P ≤ Q) (x : factorKernel h) :
    ∃ y : Q, P.mkQ (y : M) = (x : M ⧸ P) := by
  obtain ⟨y, hy⟩ := P.mkQ_surjective (x : M ⧸ P)
  have hQ : y ∈ Q := (mkQ_mem_factorKernel_iff h y).mp (by
    rw [hy]
    exact x.property)
  exact ⟨⟨y, hQ⟩, hy⟩

/-- **The quotient factor vanishes on every element of its kernel.**
For h:P≤Q and x:factorKernel h, viewed in M/P, the factor map M/P→M/Q sends x to zero.
-/
theorem factorKernel_projection_zero (h : P ≤ Q) (x : factorKernel h) :
    Submodule.factor h (x : M ⧸ P) = 0 :=
  x.property

end Submodule

namespace CategoryTheory.ShortComplex

variable {R : Type uR} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {P Q : Submodule R M}

/-- **Nested submodules determine the existing kernel short complex.**
The maps are the kernel inclusion and the quotient factor.
-/
abbrev submoduleFactorRow (h : P ≤ Q) : ShortComplex (ModuleCat.{v} R) :=
  (Submodule.factor h).shortComplexKer

/-- **The factor row is short exact for every inclusion of submodules.**
Only surjectivity of the quotient factor is needed.
-/
theorem submoduleFactorRow_shortExact (h : P ≤ Q) :
    (submoduleFactorRow h).ShortExact :=
  LinearMap.shortExact_shortComplexKer (Submodule.factor_surjective h)

/-- **The first map is the literal inclusion of the linear kernel.**
This equation allows concrete clients to retain the kernel element.
-/
theorem submoduleFactorRow_f_apply (h : P ≤ Q) (x : Submodule.factorKernel h) :
    (submoduleFactorRow h).f x = (x : M ⧸ P) :=
  rfl

/-- **The final map is the existing quotient factor.**
-/
theorem submoduleFactorRow_g_apply (h : P ≤ Q) (x : M ⧸ P) :
    (submoduleFactorRow h).g x = Submodule.factor h x :=
  rfl

end CategoryTheory.ShortComplex
