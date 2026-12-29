/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.Modules.SectionsVanishingAtAllOrders

/-! Tests for `MathlibExt.AlgebraicGeometry.Modules.SectionsVanishingAtAllOrders`. -/

universe u

open AlgebraicGeometry CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.CurveVectorBundles (IsVectorBundle)

namespace MathlibExtTest.SectionsVanishingAtAllOrders

/-- The stalk of a sheaf of modules is a module over the local ring, by instance search. -/
noncomputable example {X : Scheme.{u}} (E : X.Modules) (x : X) :
    Module (X.presheaf.stalk x) (E.presheaf.stalk x) := inferInstance

/-- The statement, in the generality of its hypotheses: only the local ring at `x` is assumed
noetherian. -/
example {X : Scheme.{u}} [IsIntegral X] (x : X) [IsNoetherianRing (X.presheaf.stalk x)]
    {E : X.Modules} {r : ℕ} (hE : IsVectorBundle E r) (s : Γ(E, ⊤))
    (hs : ∀ n : ℕ, E.presheaf.germ ⊤ x trivial s ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ (n + 1) •
        (⊤ : Submodule (X.presheaf.stalk x) (E.presheaf.stalk x))) :
    s = 0 :=
  Scheme.Modules.eq_zero_of_forall_germ_mem_maximalIdeal_pow_smul_top x hE s hs

/-- In the language of the quotients `E_x / 𝔪_x^{n+1} E_x`, on an integral locally noetherian
scheme: a global section whose germ has zero image in all
of them is zero. -/
example {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (x : X) {E : X.Modules}
    {r : ℕ} (hE : IsVectorBundle E r) (s : Γ(E, ⊤))
    (hs : ∀ n : ℕ, Submodule.Quotient.mk (p := IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^
      (n + 1) • (⊤ : Submodule (X.presheaf.stalk x) (E.presheaf.stalk x)))
      (E.presheaf.germ ⊤ x trivial s) = 0) :
    s = 0 :=
  Scheme.Modules.eq_zero_of_forall_germ_mem_maximalIdeal_pow_smul_top x hE s fun n =>
    (Submodule.Quotient.mk_eq_zero _).1 (hs n)

/-- Over any open of an integral scheme, a section of a locally free sheaf of finite rank with a
zero germ is zero. -/
example {X : Scheme.{u}} [IsIntegral X] {E : X.Modules} {r : ℕ} (hE : IsVectorBundle E r)
    {U : X.Opens} (s : Γ(E, U)) {x : X} (hx : x ∈ U) (h : E.presheaf.germ U x hx s = 0) :
    s = 0 :=
  Scheme.Modules.eq_zero_of_germ_eq_zero hE s hx h

/-- Stalks of locally free sheaves of finite rank are finitely generated. -/
example {X : Scheme.{u}} {E : X.Modules} {r : ℕ} (hE : IsVectorBundle E r) (x : X) :
    Module.Finite (X.presheaf.stalk x) (E.presheaf.stalk x) :=
  hE.finite_stalk x

end MathlibExtTest.SectionsVanishingAtAllOrders
