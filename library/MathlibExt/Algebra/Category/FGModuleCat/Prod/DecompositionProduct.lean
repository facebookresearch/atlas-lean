/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.Prod.Idempotent
public import MathlibExt.Algebra.Category.FGModuleCat.Prod.Components
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.RingTheory.Finiteness.Prod

/-!
# Explicit finite product decomposition for `FGModuleCat (R × S)`

For a finitely generated `(R × S)`-module `X`, the central idempotents
`e = (1,0)` and `f = (0,1)` give complementary summands `eSubmodule` and
`fSubmodule`. This file builds the explicit product object in `ModuleCat`
and its finitely generated lift in `FGModuleCat`, with forward isos
`X.obj ≅ eM × fM` and `X ≅ FG-product`.

Finite-generation preservation: `finite_eSubmodule_of_finite` and
`finite_fSubmodule_of_finite` show each summand stays finite over `R × S`
when `X` is finite; `Module.Finite.prod` makes their product finite, so the
explicit product lives in `FGModuleCat`.

Product decomposition orientation:
* `explicitProdModuleCat` : raw `eM × fM` in `ModuleCat (R × S)`
* `explicitProdFGModule` : its FG lift preserving finite generation
* `explicitProdIsoModuleCat` : `X.obj ≅ explicitProdModuleCat`, forward
  decomposition
* `explicitProdIsoFG` : `X ≅ explicitProdFGModule` in `FGModuleCat`, lifting
  the ModuleCat iso via `isoMk`, same forward `X → product` orientation,
  used downstream to identify `X` with `EFG X ⊞ FFG X`.

No new mathematics is introduced; proofs reuse `decompEquiv`.
-/

@[expose] public section

open CategoryTheory

universe v

namespace ProdIdempotent

variable {R : Type v} {S : Type v} [Ring R] [Ring S]

section ExplicitProductDecomposition

variable (X : FGModuleCat.{v} (R × S))

/-- Explicit `(R × S)`-module in `ModuleCat (R × S)` whose carrier is
`eSubmodule × fSubmodule` of `X`.

This is the raw product target of the forward decomposition
`M → eM × fM` from `decomp`/`decompEquiv`. Downstream finite-generation
preservation lifts it to `explicitProdFGModule`; orientation is
`X.obj`-to-product, i.e. forward decomposition into `e`/`f` components. -/
noncomputable def explicitProdModuleCat : ModuleCat.{v} (R × S) :=
  ModuleCat.of (R × S)
    (eSubmodule (R := R) (S := S) (M := (X.obj : Type v)) ×
      fSubmodule (R := R) (S := S) (M := (X.obj : Type v)))

/-- Explicit finitely generated `(R × S)`-module in `FGModuleCat (R × S)`
whose underlying object is `explicitProdModuleCat`.

Finite-generation preservation: when `X` is finite, each summand
`eSubmodule`/`fSubmodule` is finite over `R × S` via
`finite_eSubmodule_of_finite`/`finite_fSubmodule_of_finite`, and their
product is finite via `Module.Finite.prod`. Orientation is forward
`X → product`, preserving FG structure for the product-ring
decomposition, used downstream to bridge to `EFG X ⊞ FFG X`. -/
noncomputable def explicitProdFGModule : FGModuleCat.{v} (R × S) where
  obj := explicitProdModuleCat (R := R) (S := S) X
  property :=
    @Module.Finite.prod (R × S)
      (eSubmodule (R := R) (S := S) (M := (X.obj : Type v)))
      (fSubmodule (R := R) (S := S) (M := (X.obj : Type v))) _ _ _ _ _
      (finite_eSubmodule_of_finite (R := R) (S := S) X.property)
      (finite_fSubmodule_of_finite (R := R) (S := S) X.property)

/-- Underlying `ModuleCat (R × S)` iso from `X.obj` to the explicit product
`explicitProdModuleCat`, reusing the accepted linear equivalence `decompEquiv`.

Orientation is forward decomposition `X.obj → eM × fM`, i.e. `X.obj → product`.
It is the `ModuleCat` shadow of the FG-preserving iso `explicitProdIsoFG`;
finite-generation is preserved via the summand finiteness lemmas in the FG
lift. -/
noncomputable def explicitProdIsoModuleCat :
    X.obj ≅ explicitProdModuleCat (R := R) (S := S) X :=
  (decompEquiv (R := R) (S := S) (M := (X.obj : Type v))).toModuleIso

/-- Objectwise iso in `FGModuleCat (R × S)` from `X` to the explicit FG product
`explicitProdFGModule`, lifting `explicitProdIsoModuleCat` via
full-subcategory `isoMk`.

Preserves finite generation by construction (underlying iso plus FG witnesses
from `explicitProdFGModule`). Orientation is forward `X → explicit product`,
matching `decompEquiv` direction; downstream it composes with
`explicitProdFGModuleIsoBiprodEmbedding` to give `X ≅ EFG X ⊞ FFG X`. -/
noncomputable def explicitProdIsoFG :
    X ≅ explicitProdFGModule (R := R) (S := S) X :=
  (ModuleCat.isFG (R := R × S)).isoMk
    (explicitProdIsoModuleCat (R := R) (S := S) X)

end ExplicitProductDecomposition

end ProdIdempotent
