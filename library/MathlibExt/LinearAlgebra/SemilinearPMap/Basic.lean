/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua

Partial-map data, domain restriction and ring conversion adapted from
Mathlib/LinearAlgebra/LinearPMap.lean:
Copyright (c) 2020 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Moritz Doll
-/
module

public import Mathlib.LinearAlgebra.LinearPMap

/-!
# Partial semilinear maps over semirings

For semirings R,S, a homomorphism σ:R→S and semimodules E over R and F over S, a partial
σ-semilinear map consists of an R-submodule D⊆E and a σ-semilinear map D→F. Domain restriction
intersects D with a chosen submodule and retains the values. Over rings and additive groups,
the same data convert to and from Mathlib's LinearPMap, preserving domains and values.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
universe uR uS uE uF

/-- A partial σ-semilinear map between an R-semimodule E and an S-semimodule F, for semirings R,S
and σ:R→S, consists of an R-submodule D⊆E and a σ-semilinear map D→F. -/
structure SemilinearPMap {R : Type uR} {S : Type uS} [Semiring R] [Semiring S]
    (sigma : R →+* S) (E : Type uE) [AddCommMonoid E] [Module R E]
    (F : Type uF) [AddCommMonoid F] [Module S F] where
  /-- The R-submodule of E on which the partial σ-semilinear map is defined. -/
  domain : Submodule R E
  /-- The σ-semilinear value map from the domain submodule to the target semimodule F. -/
  toFun : domain →ₛₗ[sigma] F

namespace SemilinearPMap
variable {R : Type uR} {S : Type uS} [Semiring R] [Semiring S]
variable {sigma : R →+* S} {E : Type uE} [AddCommMonoid E] [Module R E]
variable {F : Type uF} [AddCommMonoid F] [Module S F]

/-- The underlying function D_f→F of a partial σ-semilinear map f between semimodules. -/
@[coe]
def toFun' (f : SemilinearPMap sigma E F) : f.domain → F := f.toFun

/-- Evaluate a partial semilinear map only on vectors in its domain submodule. -/
instance instCoeFun : CoeFun (SemilinearPMap sigma E F) (fun f => f.domain → F) :=
  ⟨toFun'⟩

/-- The underlying function of the σ-semilinear value map agrees with evaluation of the partial map.
-/
@[simp]
theorem apply_toFun (f : SemilinearPMap sigma E F) :
    (f.toFun : f.domain → F) = f := rfl

/-- Two partial σ-semilinear maps between the same semimodules are equal if their domains are equal
and their values agree on domain vectors with the same underlying source vector. -/
@[ext (iff := false)]
theorem ext {f g : SemilinearPMap sigma E F} (hdom : f.domain = g.domain)
    (hvalue : ∀ x : f.domain, ∀ y : g.domain, (x : E) = y → f x = g y) : f = g := by
  cases f with
  | mk D f =>
    cases g with
    | mk C g =>
      cases hdom
      have hfg : f = g := by
        apply LinearMap.ext
        intro x
        exact hvalue x x rfl
      cases hfg
      rfl

/-- Equality of partial σ-semilinear maps between the same semimodules is equivalent to equality of
their domains and agreement of their values on equal underlying source vectors. -/
theorem ext_iff {f g : SemilinearPMap sigma E F} :
    f = g ↔ f.domain = g.domain ∧
      (∀ x : f.domain, ∀ y : g.domain, (x : E) = y → f x = g y) := by
  constructor
  · intro h
    cases h
    refine ⟨rfl, ?_⟩
    intro x y hxy
    exact congrArg f.toFun (Subtype.ext hxy)
  · rintro ⟨hdom, hvalue⟩
    exact ext hdom hvalue

/-- Restrict a partial σ-semilinear map f between semimodules to D∩D_f, where D is a submodule of
its source, retaining its value map on that intersection. -/
def domRestrict (f : SemilinearPMap sigma E F) (D : Submodule R E) :
    SemilinearPMap sigma E F where
  domain := D ⊓ f.domain
  toFun := f.toFun.comp (Submodule.inclusion inf_le_right)

/-- Restricting a partial σ-semilinear map f to a source submodule D gives the domain D∩D_f. -/
@[simp]
theorem domRestrict_domain (f : SemilinearPMap sigma E F) (D : Submodule R E) :
    (f.domRestrict D).domain = D ⊓ f.domain := rfl

/-- A domain restriction of a partial σ-semilinear map retains its value whenever the
restricted-domain vector and original-domain vector represent the same source vector. -/
theorem domRestrict_apply (f : SemilinearPMap sigma E F) (D : Submodule R E)
    (x : (f.domRestrict D).domain) (y : f.domain) (hxy : (x : E) = y) :
    f.domRestrict D x = f y := by
  apply congrArg f.toFun
  exact Subtype.ext hxy

end SemilinearPMap

namespace SemilinearPMap
section RingCompatibility
variable {R : Type uR} {S : Type uS} [Ring R] [Ring S]
variable {sigma : R →+* S} {E : Type uE} [AddCommGroup E] [Module R E]
variable {F : Type uF} [AddCommGroup F] [Module S F]

/-- For rings R,S and modules E,F with additive group structures, view a partial σ-semilinear
LinearPMap as a SemilinearPMap with the same domain and values. -/
def ofLinearPMap (f : E →ₛₗ.[sigma] F) : SemilinearPMap sigma E F :=
  ⟨f.domain, f.toFun⟩

/-- For rings R,S and modules E,F with additive group structures, view a partial σ-semilinear
SemilinearPMap as a LinearPMap with the same domain and values. -/
def toLinearPMap (f : SemilinearPMap sigma E F) : E →ₛₗ.[sigma] F :=
  ⟨f.domain, f.toFun⟩

/-- Over rings and additive groups, converting a partial σ-semilinear LinearPMap to SemilinearPMap
and back recovers the original partial map. -/
theorem toLinearPMap_ofLinearPMap (f : E →ₛₗ.[sigma] F) :
    (ofLinearPMap f).toLinearPMap = f := by cases f; rfl

/-- Over rings and additive groups, converting a partial σ-semilinear SemilinearPMap to LinearPMap
and back recovers the original partial map. -/
theorem ofLinearPMap_toLinearPMap (f : SemilinearPMap sigma E F) :
    ofLinearPMap f.toLinearPMap = f := by cases f; rfl

/-- Over rings and additive groups, conversion from LinearPMap to SemilinearPMap preserves the
partial σ-semilinear domain. -/
theorem domain_ofLinearPMap (f : E →ₛₗ.[sigma] F) : (ofLinearPMap f).domain = f.domain := rfl

/-- Over rings and additive groups, conversion from SemilinearPMap to LinearPMap preserves the
partial σ-semilinear domain. -/
theorem domain_toLinearPMap (f : SemilinearPMap sigma E F) : f.toLinearPMap.domain = f.domain := rfl

/-- Over rings and additive groups, conversion from LinearPMap to SemilinearPMap preserves the value
at every vector in the partial σ-semilinear domain. -/
theorem ofLinearPMap_apply (f : E →ₛₗ.[sigma] F) (x : f.domain) : ofLinearPMap f x = f x := rfl

/-- Over rings and additive groups, conversion from SemilinearPMap to LinearPMap preserves the value
at every vector in the partial σ-semilinear domain. -/
theorem toLinearPMap_apply (f : SemilinearPMap sigma E F) (x : f.domain) :
    f.toLinearPMap x = f x := rfl

end RingCompatibility
end SemilinearPMap
