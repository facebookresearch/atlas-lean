/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteIndexCorestriction
public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic

/-!
# Restriction and corestriction on Tate cohomology

Let `k` be a commutative ring, `G` a finite group, `H ≤ G` a subgroup and `A` a `k`-linear
`G`-representation. Write `ι_A : A ⟶ Coind_H^G(Res_H A)` for the unit of `Res_H ⊣ Coind_H^G` and
`ν_A : Coind_H^G(Res_H A) ⟶ A` for the counit of `Coind_H^G ⊣ Res_H`
(`Rep.coindResAdjunction`). This file studies these maps on Mathlib's Tate cohomology
`tateCohomology`.

## Main results

* `TateCohomology.map_unit_comp_map_counit`: for every `n : ℤ`, the composite
  `Ĥⁿ(G, A) ⟶ Ĥⁿ(G, Coind_H^G(Res_H A)) ⟶ Ĥⁿ(G, A)` induced by `ι_A` and `ν_A` is
  multiplication by the index `(G : H)`.
* `TateCohomology.index_smul_eq_zero_of_isZero`: hence, for every `n : ℤ`, if
  `Ĥⁿ(G, Coind_H^G(Res_H A)) = 0` then `(G : H)` kills `Ĥⁿ(G, A)`.
* `TateCohomology.coindIso`: Shapiro's lemma `Ĥⁿ(G, Coind_H^G B) ≅ Ĥⁿ(H, B)` for `n ≥ 1`,
  transported from `groupCohomology.coindIso` along `TateCohomology.isoGroupCohomology`, and
  natural in `B` (`TateCohomology.coindIso_hom_naturality`).
* `TateCohomology.res`, `TateCohomology.cor`: for `n ≥ 1`, the restriction `Ĥⁿ(ι_A)` followed by
  Shapiro's isomorphism and the corestriction given by the inverse of Shapiro's isomorphism
  followed by `Ĥⁿ(ν_A)`; they are natural in `A` and agree with the restriction
  `groupCohomology.map H.subtype (𝟙 _) n` and the corestriction `groupCohomology.cor H A n` under
  `TateCohomology.isoGroupCohomology`.
* `TateCohomology.res_comp_cor`: `cor ∘ res = (G : H)` on `Ĥⁿ(G, A)` for `n ≥ 1`; hence, if
  `Ĥⁿ(H, Res_H A) = 0` with `n ≥ 1`, then `(G : H)` kills `Ĥⁿ(G, A)`
  (`TateCohomology.index_smul_eq_zero_of_isZero_res`).

## Scope

Shapiro's lemma, the restriction and the corestriction are constructed here only in degrees
`n ≥ 1`. Not covered: Shapiro's isomorphism (hence `res`, `cor` and `cor ∘ res = (G : H)`) in
degrees `n ≤ 0`; the compatibility of Shapiro's isomorphism with the connecting homomorphisms
`TateCohomology.δ`; and the vanishing of the Tate cohomology of the trivial group in degrees
`n ≤ 0` (so `|G|` killing `Ĥⁿ(G, A)` is not derived here for `n ≤ 0`). The statement
`TateCohomology.map_unit_comp_map_counit` holds in every degree `n : ℤ`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic
  edition 2.3: Chapter I, §6, Proposition (1.6.1), p. 60; the Remark after Proposition (1.6.4)
  and the maps `i`, `ν` before Proposition (1.6.5), p. 63.
* J. S. Milne, *Class Field Theory*, version 4.03: Chapter II, §3, p. 79.
-/

@[expose] public section

universe u

open CategoryTheory Rep

namespace TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

/-- Tate cohomology in each degree is an additive functor. -/
instance tateCohomologyFunctor_additive (n : ℤ) :
    (tateCohomologyFunctor (R := k) (G := G) n).Additive := by
  unfold tateCohomologyFunctor
  infer_instance

/-- The map induced on `Ĥⁿ(G, -)` by `m • 𝟙 A` is multiplication by `m`, for every `n : ℤ`. -/
theorem map_nsmul_id (A : Rep.{u} k G) (m : ℕ) (n : ℤ) :
    (tateCohomologyFunctor n).map (m • 𝟙 A) = m • 𝟙 (tateCohomology A n) := by
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]

variable (H : Subgroup G)

section Index

variable [DecidableRel (QuotientGroup.rightRel H)]

/-- For a finite group `G`, a subgroup `H` and every `n : ℤ`, the map
`Ĥⁿ(G, A) ⟶ Ĥⁿ(G, Coind_H^G(Res_H A))` induced by the unit `a ↦ (g ↦ g a)` of
`Res_H ⊣ Coind_H^G`, followed by the map `Ĥⁿ(G, Coind_H^G(Res_H A)) ⟶ Ĥⁿ(G, A)` induced by the
counit `x ↦ ∑_{σ ∈ G/H} σ x(σ⁻¹)` of `Coind_H^G ⊣ Res_H`, is multiplication by the index
`(G : H)`. -/
theorem map_unit_comp_map_counit (A : Rep.{u} k G) (n : ℤ) :
    (tateCohomologyFunctor n).map ((resCoindAdjunction k H.subtype).unit.app A) ≫
      (tateCohomologyFunctor n).map ((coindResAdjunction k H).counit.app A) =
      H.index • 𝟙 (tateCohomology A n) := by
  rw [← Functor.map_comp, resCoindUnit_comp_coindResCounit, Functor.map_nsmul]
  erw [CategoryTheory.Functor.map_id]
  rfl

end Index

/-- For a finite group `G`, a subgroup `H` and every `n : ℤ`: if
`Ĥⁿ(G, Coind_H^G(Res_H A)) = 0`, then multiplication by the index `(G : H)` is zero on
`Ĥⁿ(G, A)`. -/
theorem index_smul_eq_zero_of_isZero (A : Rep.{u} k G) (n : ℤ)
    (h : Limits.IsZero (tateCohomology (coind H.subtype (Rep.res H.subtype A)) n)) :
    H.index • 𝟙 (tateCohomology A n) = 0 := by
  classical
  rw [← map_unit_comp_map_counit H A n,
    h.eq_zero_of_tgt ((tateCohomologyFunctor n).map ((resCoindAdjunction k H.subtype).unit.app A)),
    Limits.zero_comp]

variable [Fintype H]

/-- Shapiro's lemma for Tate cohomology in degrees `n ≥ 1`: for a finite group `G`, a subgroup
`H` and an `H`-representation `B`, the isomorphism `Ĥⁿ(G, Coind_H^G B) ≅ Ĥⁿ(H, B)` obtained from
Shapiro's isomorphism `groupCohomology.coindIso B n` and the identifications
`TateCohomology.isoGroupCohomology` of `Ĥⁿ` with `Hⁿ` for `G` and for `H`. -/
noncomputable def coindIso (B : Rep.{u} k H) (n : ℕ) [NeZero n] :
    tateCohomology (coind H.subtype B) n ≅ tateCohomology B n :=
  (isoGroupCohomology n).app (coind H.subtype B) ≪≫ groupCohomology.coindIso B n ≪≫
    ((isoGroupCohomology n).app B).symm

/-- Under the identifications `TateCohomology.isoGroupCohomology`, the isomorphism
`TateCohomology.coindIso B n` is Shapiro's isomorphism `groupCohomology.coindIso B n`. -/
theorem coindIso_hom_comp_isoGroupCohomology_hom (B : Rep.{u} k H) (n : ℕ) [NeZero n] :
    (coindIso H B n).hom ≫ (isoGroupCohomology n).hom.app B =
      (isoGroupCohomology n).hom.app (coind H.subtype B) ≫ (groupCohomology.coindIso B n).hom := by
  simp only [coindIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Category.assoc,
    Iso.inv_hom_id_app]
  erw [Category.comp_id]

/-- Shapiro's lemma for Tate cohomology in degrees `n ≥ 1` is natural in the
`H`-representation `B`. -/
theorem coindIso_hom_naturality {B B' : Rep.{u} k H} (f : B ⟶ B') (n : ℕ) [NeZero n] :
    (tateCohomologyFunctor n).map (coindMap H.subtype f) ≫ (coindIso H B' n).hom =
      (coindIso H B n).hom ≫ (tateCohomologyFunctor n).map f := by
  have h1 := (isoGroupCohomology (R := k) (G := G) n).hom.naturality (coindMap H.subtype f)
  have h2 : (groupCohomology.functor k G n).map (coindMap H.subtype f) ≫
      (groupCohomology.coindIso B' n).hom =
      (groupCohomology.coindIso B n).hom ≫ (groupCohomology.functor k H n).map f :=
    groupCohomology.coindIso_hom_naturality (G := G) f n
  have h3 := (isoGroupCohomology (R := k) (G := H) n).inv.naturality f
  simp only [coindIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, h3]

/-- The restriction `Ĥⁿ(G, A) ⟶ Ĥⁿ(H, Res_H A)` on Tate cohomology for `n ≥ 1`: the map induced
by the unit `A ⟶ Coind_H^G(Res_H A)`, `a ↦ (g ↦ g a)`, of `Res_H ⊣ Coind_H^G`, followed by
Shapiro's isomorphism `TateCohomology.coindIso`. It is a morphism of `k`-modules. -/
noncomputable def res (A : Rep.{u} k G) (n : ℕ) [NeZero n] :
    tateCohomology A n ⟶ tateCohomology (Rep.res H.subtype A) n :=
  (tateCohomologyFunctor n).map ((resCoindAdjunction k H.subtype).unit.app A) ≫
    (coindIso H (Rep.res H.subtype A) n).hom

/-- For `n ≥ 1`, under the identifications `TateCohomology.isoGroupCohomology`, the restriction
on Tate cohomology is the restriction `groupCohomology.map H.subtype (𝟙 _) n` on group
cohomology. -/
theorem res_comp_isoGroupCohomology_hom (A : Rep.{u} k G) (n : ℕ) [NeZero n] :
    res H A n ≫ (isoGroupCohomology n).hom.app (Rep.res H.subtype A) =
      (isoGroupCohomology n).hom.app A ≫
        groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) n := by
  rw [groupCohomology.map_subtype_eq_map_unit_comp_coindIso, res, Category.assoc,
    coindIso_hom_comp_isoGroupCohomology_hom]
  have h := (isoGroupCohomology (R := k) (G := G) n).hom.naturality
    ((resCoindAdjunction k H.subtype).unit.app A)
  erw [reassoc_of% h]
  rfl

/-- The restriction on Tate cohomology in degrees `n ≥ 1` is natural in `A`. -/
theorem res_naturality {A A' : Rep.{u} k G} (f : A ⟶ A') (n : ℕ) [NeZero n] :
    (tateCohomologyFunctor n).map f ≫ res H A' n =
      res H A n ≫ (tateCohomologyFunctor n).map ((resFunctor H.subtype).map f) := by
  simp only [res, Category.assoc, ← coindIso_hom_naturality]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  congr 2
  exact (resCoindAdjunction k H.subtype).unit.naturality f

/-- For a finite group `G`, a subgroup `H` and `n ≥ 1`: if `Ĥⁿ(H, Res_H A) = 0`, then
multiplication by the index `(G : H)` is zero on `Ĥⁿ(G, A)`. -/
theorem index_smul_eq_zero_of_isZero_res (A : Rep.{u} k G) (n : ℕ) [NeZero n]
    (h : Limits.IsZero (tateCohomology (Rep.res H.subtype A) n)) :
    H.index • 𝟙 (tateCohomology A n) = 0 :=
  index_smul_eq_zero_of_isZero H A n (h.of_iso (coindIso H (Rep.res H.subtype A) n))

variable [DecidableRel (QuotientGroup.rightRel H)]

/-- The corestriction `Ĥⁿ(H, Res_H A) ⟶ Ĥⁿ(G, A)` on Tate cohomology for `n ≥ 1`: the inverse
of Shapiro's isomorphism `TateCohomology.coindIso`, followed by the map induced by the counit
`Coind_H^G(Res_H A) ⟶ A`, `x ↦ ∑_{σ ∈ G/H} σ x(σ⁻¹)`, of `Coind_H^G ⊣ Res_H`
(`Rep.coindResAdjunction`). It is a morphism of `k`-modules. -/
noncomputable def cor (A : Rep.{u} k G) (n : ℕ) [NeZero n] :
    tateCohomology (Rep.res H.subtype A) n ⟶ tateCohomology A n :=
  (coindIso H (Rep.res H.subtype A) n).inv ≫
    (tateCohomologyFunctor n).map ((coindResAdjunction k H).counit.app A)

/-- For `n ≥ 1`, under the identifications `TateCohomology.isoGroupCohomology`, the corestriction
on Tate cohomology is the corestriction `groupCohomology.cor H A n` on group cohomology. -/
theorem cor_comp_isoGroupCohomology_hom (A : Rep.{u} k G) (n : ℕ) [NeZero n] :
    cor H A n ≫ (isoGroupCohomology n).hom.app A =
      (isoGroupCohomology n).hom.app (Rep.res H.subtype A) ≫ groupCohomology.cor H A n := by
  simp only [cor, coindIso, groupCohomology.cor, Iso.trans_inv, Iso.symm_inv, Iso.app_hom,
    Iso.app_inv, Category.assoc]
  rw [(isoGroupCohomology n).hom.naturality, Iso.inv_hom_id_app_assoc]
  rfl

/-- The corestriction on Tate cohomology in degrees `n ≥ 1` is natural in `A`. -/
theorem cor_naturality {A A' : Rep.{u} k G} (f : A ⟶ A') (n : ℕ) [NeZero n] :
    (tateCohomologyFunctor n).map ((resFunctor H.subtype).map f) ≫ cor H A' n =
      cor H A n ≫ (tateCohomologyFunctor n).map f := by
  have hn := coindIso_hom_naturality H ((resFunctor H.subtype).map f) n
  have hn' : (tateCohomologyFunctor n).map ((resFunctor H.subtype).map f) ≫
      (coindIso H (Rep.res H.subtype A') n).inv = (coindIso H (Rep.res H.subtype A) n).inv ≫
        (tateCohomologyFunctor n).map (coindMap H.subtype ((resFunctor H.subtype).map f)) := by
    rw [Iso.eq_inv_comp, ← reassoc_of% hn, Iso.hom_inv_id, Category.comp_id]
  simp only [cor]
  rw [reassoc_of% hn', Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  exact (coindResAdjunction k H).counit.naturality f

/-- Corestriction after restriction on Tate cohomology is multiplication by the index: for a
finite group `G`, a subgroup `H` and `n ≥ 1`, `cor ∘ res = (G : H) • 𝟙` on `Ĥⁿ(G, A)`. -/
theorem res_comp_cor (A : Rep.{u} k G) (n : ℕ) [NeZero n] :
    res H A n ≫ cor H A n = H.index • 𝟙 (tateCohomology A n) := by
  rw [res, cor, Category.assoc, Iso.hom_inv_id_assoc, map_unit_comp_map_counit]

end TateCohomology
