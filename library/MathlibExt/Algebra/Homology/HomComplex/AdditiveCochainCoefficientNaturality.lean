/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.AdditiveCoefficientHomotopyTransport

/-!
# Natural coefficient changes of actual cochains

For additive functors Φ and Ψ, an arbitrary natural transformation τ makes
the two original coefficient routes agree on every cochain. The same
formula governs actual source and target homotopy primitives and their
differentials. Composing two coefficient transformations preserves the
original order. Neither transformation is required to be invertible.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  {Φ Ψ Ω : C ⥤ D} [Φ.Additive] [Ψ.Additive] [Ω.Additive]
  {P P' J J' : CochainComplex C ℤ} {n : ℤ}

/-- The two natural coefficient routes agree on the original homogeneous cochain. -/
lemma cochain_coefficients_naturality (z : Cochain P J n) (τ : Φ ⟶ Ψ) :
    (z.map Φ).comp (Cochain.ofHom ((τ.mapHomologicalComplex (.up ℤ)).app J))
        (add_zero n) =
      (Cochain.ofHom ((τ.mapHomologicalComplex (.up ℤ)).app P)).comp (z.map Ψ)
        (zero_add n) := by
  apply Cochain.ext
  intro p q hpq
  simp only [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v,
    Cochain.ofHom_v, Cochain.map_v]
  change Φ.map (z.v p q hpq) ≫ τ.app (J.X q) =
    τ.app (P.X p) ≫ Ψ.map (z.v p q hpq)
  exact τ.naturality (z.v p q hpq)

/-- Two successive coefficient changes act by their original ordered composition. -/
lemma cochain_coefficients_comp (z : Cochain P J n) (τ : Φ ⟶ Ψ) (υ : Ψ ⟶ Ω) :
    ((z.map Φ).comp (Cochain.ofHom ((τ.mapHomologicalComplex (.up ℤ)).app J))
      (add_zero n)).comp (Cochain.ofHom ((υ.mapHomologicalComplex (.up ℤ)).app J))
        (add_zero n) =
      (z.map Φ).comp (Cochain.ofHom (((τ ≫ υ).mapHomologicalComplex (.up ℤ)).app J))
        (add_zero n) := by
  apply Cochain.ext
  intro p q hpq
  simp only [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.map_v]
  change (Φ.map (z.v p q hpq) ≫ τ.app (J.X q)) ≫ υ.app (J.X q) =
    Φ.map (z.v p q hpq) ≫ (τ ≫ υ).app (J.X q)
  rw [NatTrans.comp_app, assoc]

/-- A natural coefficient change transports the actual target-homotopy primitive. -/
lemma coefficient_target_homotopy_primitive (z : Cocycle P J n)
    (h h' : J ⟶ J') (H : Homotopy h h') (τ : Φ ⟶ Ψ) :
    δ (n - 1) n
      ((((z : Cochain P J n).comp (Cochain.ofHomotopy H) (by omega)).map Φ).comp
        (Cochain.ofHom ((τ.mapHomologicalComplex (.up ℤ)).app J')) (add_zero (n - 1))) =
      (((z.postcomp h - z.postcomp h' : Cochain P J' n)).map Φ).comp
        (Cochain.ofHom ((τ.mapHomologicalComplex (.up ℤ)).app J')) (add_zero n) := by
  rw [δ_comp_ofHom, additive_map_postcomp_homotopy_primitive]

/-- A natural coefficient change retains the degree sign of the source-homotopy primitive. -/
lemma coefficient_source_homotopy_signed_primitive (z : Cocycle P J n)
    (g g' : P' ⟶ P) (H : Homotopy g g') (τ : Φ ⟶ Ψ) :
    δ (n - 1) n
      (((n.negOnePow • (Cochain.ofHomotopy H).comp (z : Cochain P J n)
        (by omega)).map Φ).comp
          (Cochain.ofHom ((τ.mapHomologicalComplex (.up ℤ)).app J)) (add_zero (n - 1))) =
      (((z.precomp g - z.precomp g' : Cochain P' J n)).map Φ).comp
        (Cochain.ofHom ((τ.mapHomologicalComplex (.up ℤ)).app J)) (add_zero n) := by
  rw [δ_comp_ofHom, additive_map_precomp_homotopy_signed_primitive]

end CochainComplex.HomComplex
