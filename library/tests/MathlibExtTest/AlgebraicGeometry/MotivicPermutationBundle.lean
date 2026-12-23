/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MotivicPermutationBundle

/-!
# Tests of the permutation bundle

For a finite constant `H`-torsor `P` over a smooth quotient over a field `k`, the frame for
`r : H →* Equiv.Perm (Fin n)` transforms by `r(h)⁻¹` at a constant element `h`. In rank zero
the associated module is the zero object.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.MotivicFinitePermutationModels
open WantedExt.AlgebraicGeometry.MotivicPermutationBundleWanted

variable {k H : Type} [Field k] [Group H] [Fintype H] [C : ConstantGroupGeometry (k := k) (H := H)]
  (P : FreeQuotient (k := k) (H := H)) {n : ℕ} (r : H →* Equiv.Perm (Fin n))

private abbrev E := associatedPermutationModule k H P n r

example (T : Over (Spec (.of k))) (h : H) (u : T ⟶ P.total.scheme) (j : Fin n)
    (s : Γ((Scheme.Modules.pullback (u ≫ P.projection).left).obj (E P r).module, ⊤)) :
    let g := Over.homMk T.hom ≫ constantPoint (k := k) h
    (E P r).coordinate T (P.actPoint T g u) j ((E P r).actionSection T g u s) =
      (E P r).coordinate T u ((r h).symm j) s := by
  classical
  intro g
  have weight (l : H) : componentCoordinate T g l = if h = l then 1 else 0 := by
    let b := componentIdempotent (k := k) l
    let e := Scheme.ΓSpecIso (.of (constantRing k H))
    have w := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (Pi.evalRingHom (fun _ : H ↦ k) h))) b
    change ((Scheme.ΓSpecIso (.of k)).inv (b h)) = (constantPoint (k := k) h).left.appTop (e.inv b)
      at w
    change (T.hom ≫ (constantPoint (k := k) h).left).appTop (e.inv b) = _
    rw [Scheme.Hom.comp_appTop]
    change T.hom.appTop ((constantPoint (k := k) h).left.appTop (e.inv b)) = _
    refine (congrArg (fun x ↦ T.hom.appTop x) w.symm).trans ?_
    by_cases h' : h = l <;> simp [b, componentIdempotent, h']
  rw [(E P r).descent T g u j s]
  simp only [weight, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

example (r₀ : H →* Equiv.Perm (Fin 0)) : Limits.IsZero (E P r₀).module :=
  MathlibExt.AlgebraicGeometry.CurveVectorBundles.isZero_of_isVectorBundle_zero (E P r₀).locallyFree
