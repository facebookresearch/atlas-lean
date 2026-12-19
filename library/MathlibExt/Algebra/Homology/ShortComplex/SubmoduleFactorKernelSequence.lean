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
# The native kernel sequence of a submodule quotient factor

For submodules `P ≤ Q`, the native factor map `M/P → M/Q` is surjective.
Its native linear kernel therefore gives a short exact sequence. The kernel
is exactly the image of `Q` under the original projection `M → M/P`.
These statements keep the original quotient objects and representatives.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR v

namespace Submodule

variable {R : Type uR} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {P Q : Submodule R M}

/-- **The first endpoint is the native kernel of the original quotient factor.**
The order hypothesis supplies the existing `Submodule.factor`; no kernel
comparison or exactness result is part of the input.

Source: derived here.
-/
abbrev factorKernel (h : P ≤ Q) : Submodule R (M ⧸ P) :=
  LinearMap.ker (Submodule.factor h)

/-- **The original factor kernel is the image of the larger submodule.**
This is the native `ker_mapQ` computation for the identity of `M`.

Source: derived here.
-/
theorem factorKernel_eq_image (h : P ≤ Q) :
    factorKernel h = Q.map P.mkQ := by
  change LinearMap.ker (P.mapQ Q LinearMap.id h) = Q.map P.mkQ
  rw [Submodule.ker_mapQ, Submodule.comap_id]

/-- **An original representative lies in the factor kernel exactly when it lies in `Q`.**
The equality tests membership in the actual native quotient, independently
of any choice of representative for a kernel element.

Source: derived here.
-/
@[simp]
theorem mkQ_mem_factorKernel_iff (h : P ≤ Q) (x : M) :
    P.mkQ x ∈ factorKernel h ↔ x ∈ Q := by
  change Submodule.factor h (P.mkQ x) = 0 ↔ x ∈ Q
  rw [Submodule.factor_mk]
  exact Submodule.Quotient.mk_eq_zero

/-- **Every actual factor-kernel element has a representative in `Q`.**
Surjectivity of the original projection earns the representative and the
previous membership equation earns its containment.

Source: derived here.
-/
theorem factorKernel_exists_representative (h : P ≤ Q) (x : factorKernel h) :
    ∃ y : Q, P.mkQ (y : M) = (x : M ⧸ P) := by
  obtain ⟨y, hy⟩ := P.mkQ_surjective (x : M ⧸ P)
  have hQ : y ∈ Q := (mkQ_mem_factorKernel_iff h y).mp (by
    rw [hy]
    exact x.property)
  exact ⟨⟨y, hQ⟩, hy⟩

/-- **The quotient factor sends an original representative to its larger quotient class.**
This evaluation also fixes the middle and final objects used below.

Source: derived here.
-/
theorem factorKernel_projection_zero (h : P ≤ Q) (x : factorKernel h) :
    Submodule.factor h (x : M ⧸ P) = 0 :=
  x.property

end Submodule

namespace CategoryTheory.ShortComplex

variable {R : Type uR} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {P Q : Submodule R M}

/-- **Nested submodules determine the existing native kernel short complex.**
The maps are the original kernel inclusion and the native quotient factor.
The first object is not replaced by a separately supplied model.

Source: derived here.
-/
abbrev submoduleFactorRow (h : P ≤ Q) : ShortComplex (ModuleCat.{v} R) :=
  (Submodule.factor h).shortComplexKer

/-- **The actual factor row is short exact for every inclusion of submodules.**
Only native surjectivity of the quotient factor is needed.

Source: derived here.
-/
theorem submoduleFactorRow_shortExact (h : P ≤ Q) :
    (submoduleFactorRow h).ShortExact :=
  LinearMap.shortExact_shortComplexKer (Submodule.factor_surjective h)

/-- **The first original map is the literal inclusion of the native linear kernel.**
This equation allows concrete clients to retain the original kernel element.

Source: derived here.
-/
theorem submoduleFactorRow_f_apply (h : P ≤ Q) (x : Submodule.factorKernel h) :
    (submoduleFactorRow h).f x = (x : M ⧸ P) :=
  rfl

/-- **The final original map is the existing quotient factor.**
No isomorphism to an abstract quotient is needed to evaluate it.

Source: derived here.
-/
theorem submoduleFactorRow_g_apply (h : P ≤ Q) (x : M ⧸ P) :
    (submoduleFactorRow h).g x = Submodule.factor h x :=
  rfl

end CategoryTheory.ShortComplex
