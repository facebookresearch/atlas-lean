/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChainComplex.FinitePrefix
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Tactic

/-! The row layer added to a finite prefix and its split degreewise sequence. -/

@[expose] public section

open CategoryTheory Limits HomologicalComplex
open scoped ZeroObject

namespace ChainComplex

universe u v

variable {D : Type u} [Category.{v} D] [Abelian D]

noncomputable def rowLayerX (Q : ChainComplex D ℕ) (k q : ℕ) : D :=
  if q = k then Q.X k else 0

lemma rowLayerX_of_eq (Q : ChainComplex D ℕ) (k q : ℕ) (h : q = k) :
    rowLayerX Q k q = Q.X k := by
  simp only [rowLayerX, ite_eq_left h]

lemma rowLayerX_of_ne (Q : ChainComplex D ℕ) (k q : ℕ) (h : q ≠ k) :
    rowLayerX Q k q = 0 := by
  simp only [rowLayerX, ite_eq_right h]

lemma rowPrefixX_of_eq (Q : ChainComplex D ℕ) (k q : ℕ) (h : q = k) :
    rowPrefixX Q k q = Q.X k := by
  subst q
  exact rowPrefixX_of_le Q k k (le_refl k)

/-- The single row at degree k, with zero row differential. -/
noncomputable def rowLayer (Q : ChainComplex D ℕ) (k : ℕ) : ChainComplex D ℕ :=
  ChainComplex.of (rowLayerX Q k) (fun _ => 0)
    (by intro q; simp only [Limits.zero_comp])

/-- Projection from a prefix to its last row. -/
noncomputable def rowPrefixProjection (Q : ChainComplex D ℕ) (N : ℕ) :
    rowPrefix Q (N + 1) ⟶ rowLayer Q (N + 1) :=
  ChainComplex.ofHom
    (fun q => if h : q = N + 1 then
      eqToHom (rowPrefixX_of_eq Q (N + 1) q h) ≫
        eqToHom (rowLayerX_of_eq Q (N + 1) q h).symm
      else 0)
    (by
      intro q
      by_cases hq : q = N + 1
      · subst q
        have h : ¬N + 1 + 1 ≤ N + 1 := by omega
        simp only [rowLayer, rowPrefix, ChainComplex.of_d, rowPrefixD,
          dite_eq_right h, Limits.comp_zero, Limits.zero_comp]
      · simp only [rowLayer, ChainComplex.of_d, Limits.comp_zero]
        let d : rowPrefixX Q (N + 1) (q + 1) ⟶ rowPrefixX Q (N + 1) q :=
          (rowPrefix Q (N + 1)).d (q + 1) q
        change 0 = d ≫
          ((if h : q = N + 1 then
              eqToHom (rowPrefixX_of_eq Q (N + 1) q h) ≫
                eqToHom (rowLayerX_of_eq Q (N + 1) q h).symm
            else 0) : rowPrefixX Q (N + 1) q ⟶ rowLayerX Q (N + 1) q)
        rw [dite_eq_right hq]
        symm
        exact Limits.comp_zero)

lemma rowPrefixProjection_f_of_eq (Q : ChainComplex D ℕ) (N q : ℕ)
    (h : q = N + 1) :
    (rowPrefixProjection Q N).f q =
      eqToHom (rowPrefixX_of_eq Q (N + 1) q h) ≫
        eqToHom (rowLayerX_of_eq Q (N + 1) q h).symm := by
  change
    ((if k : q = N + 1 then
        eqToHom (rowPrefixX_of_eq Q (N + 1) q k) ≫
          eqToHom (rowLayerX_of_eq Q (N + 1) q k).symm
      else 0) : rowPrefixX Q (N + 1) q ⟶ rowLayerX Q (N + 1) q) =
        eqToHom (rowPrefixX_of_eq Q (N + 1) q h) ≫
          eqToHom (rowLayerX_of_eq Q (N + 1) q h).symm
  exact dite_eq_left h

lemma rowPrefixProjection_f_of_ne (Q : ChainComplex D ℕ) (N q : ℕ)
    (h : q ≠ N + 1) : (rowPrefixProjection Q N).f q = 0 := by
  simp only [rowPrefixProjection, dite_eq_right h]

@[reassoc] lemma rowPrefixStep_comp_projection (Q : ChainComplex D ℕ) (N : ℕ) :
    rowPrefixStep Q N ≫ rowPrefixProjection Q N = 0 := by
  ext q
  change (rowPrefixStep Q N).f q ≫ (rowPrefixProjection Q N).f q = 0
  by_cases hq : q = N + 1
  · subst q
    rw [rowPrefixStep_f_of_not_le Q N (N + 1) (by omega)]
    simp only [Limits.zero_comp]
  · rw [rowPrefixProjection_f_of_ne Q N q hq]
    simp only [Limits.comp_zero]

noncomputable def rowPrefixShortComplex (Q : ChainComplex D ℕ) (N : ℕ) :
    ShortComplex (ChainComplex D ℕ) :=
  ShortComplex.mk (rowPrefixStep Q N) (rowPrefixProjection Q N)
    (rowPrefixStep_comp_projection Q N)

/-- The prefix sequence splits in every row degree. -/
noncomputable def rowPrefixShortComplexSplitting (Q : ChainComplex D ℕ)
    (N q : ℕ) :
    ((rowPrefixShortComplex Q N).map
      (HomologicalComplex.eval D (ComplexShape.down ℕ) q)).Splitting := by
  classical
  by_cases h : q ≤ N
  · apply ShortComplex.Splitting.ofIsIsoOfIsZero
    · change IsIso ((rowPrefixStep Q N).f q)
      rw [rowPrefixStep_f_of_le Q N q h]
      let e : rowPrefixX Q N q = Q.X q := rowPrefixX_of_le Q N q h
      let e' : rowPrefixX Q (N + 1) q = Q.X q :=
        rowPrefixX_of_le Q (N + 1) q (Nat.le_trans h (Nat.le_succ N))
      change IsIso (eqToHom e ≫ eqToHom e'.symm)
      exact Iso.isIso_hom (eqToIso e ≪≫ eqToIso e'.symm)
    · have hq : q ≠ N + 1 := by omega
      change IsZero (rowLayerX Q (N + 1) q)
      rw [rowLayerX_of_ne Q (N + 1) q hq]
      exact isZero_zero D
  · by_cases hq : q = N + 1
    · apply ShortComplex.Splitting.ofIsZeroOfIsIso
      · change IsZero (rowPrefixX Q N q)
        rw [rowPrefixX_of_not_le Q N q h]
        exact isZero_zero D
      · change IsIso ((rowPrefixProjection Q N).f q)
        rw [rowPrefixProjection_f_of_eq Q N q hq]
        let e : rowPrefixX Q (N + 1) q = Q.X (N + 1) :=
          rowPrefixX_of_eq Q (N + 1) q hq
        let e' : rowLayerX Q (N + 1) q = Q.X (N + 1) :=
          rowLayerX_of_eq Q (N + 1) q hq
        change IsIso (eqToHom e ≫ eqToHom e'.symm)
        exact Iso.isIso_hom (eqToIso e ≪≫ eqToIso e'.symm)
    · have h' : ¬q ≤ N + 1 := by omega
      apply ShortComplex.Splitting.ofIsZero
      · change IsZero (rowPrefixX Q N q)
        rw [rowPrefixX_of_not_le Q N q h]
        exact isZero_zero D
      · change IsZero (rowPrefixX Q (N + 1) q)
        rw [rowPrefixX_of_not_le Q (N + 1) q h']
        exact isZero_zero D
      · change IsZero (rowLayerX Q (N + 1) q)
        rw [rowLayerX_of_ne Q (N + 1) q hq]
        exact isZero_zero D

/-- Consecutive finite prefixes and their last row form a short exact sequence. -/
theorem rowPrefixShortComplex_shortExact (Q : ChainComplex D ℕ) (N : ℕ) :
    (rowPrefixShortComplex Q N).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro q
  exact (rowPrefixShortComplexSplitting Q N q).shortExact

/-- The explicit single-row coordinates are the native single complex on Q.X k. -/
noncomputable def rowLayerSingleIso (Q : ChainComplex D ℕ) (k : ℕ) :
    rowLayer Q k ≅ (HomologicalComplex.single D (ComplexShape.down ℕ) k).obj (Q.X k) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => eqToIso (by change (if q = k then Q.X k else 0) =
      (if q = k then Q.X k else 0); rfl))
    (by
      intro q r hqr
      obtain rfl : r + 1 = q := hqr
      simp only [rowLayer, ChainComplex.of_d, HomologicalComplex.single_obj_d,
        Limits.comp_zero, Limits.zero_comp])

@[simp]
lemma rowLayerSingleIso_hom_f (Q : ChainComplex D ℕ) (k q : ℕ) :
    (rowLayerSingleIso Q k).hom.f q = 𝟙 _ := rfl

/-- The native stupid-truncation prefix projects to its last native single row. -/
noncomputable def rowPrefixStupidTruncProjection (Q : ChainComplex D ℕ) (N : ℕ) :
    Q.stupidTrunc (ComplexShape.embeddingDownNatInitialSegment (N + 1)) ⟶
      (HomologicalComplex.single D (ComplexShape.down ℕ) (N + 1)).obj (Q.X (N + 1)) :=
  HomologicalComplex.mkHomToSingle
    (Q.stupidTruncXIso (ComplexShape.embeddingDownNatInitialSegment (N + 1))
      (i := ⟨N + 1, Nat.lt_succ_self (N + 1)⟩) (i' := N + 1) rfl).hom
    (by
      intro i hi
      have hout : ¬ i ≤ N + 1 := by
        simp only [ComplexShape.down_Rel] at hi
        omega
      have hz : IsZero ((Q.stupidTrunc
          (ComplexShape.embeddingDownNatInitialSegment (N + 1))).X i) := by
        apply Q.isZero_stupidTrunc_X
        intro k hk
        apply hout
        have h : (k : ℕ) = i := hk
        rw [← h]
        exact Nat.le_of_lt_succ k.isLt
      exact hz.eq_of_src _ _)

/-- The prefix chart followed by the truncation-to-single projection equals the coordinate
projection followed by the identity-on-terms single-row chart. -/
lemma rowPrefixNativeIso_projection (Q : ChainComplex D ℕ) (N : ℕ) :
    (rowPrefixNativeIso Q (N + 1)).hom ≫ rowPrefixStupidTruncProjection Q N =
      rowPrefixProjection Q N ≫ (rowLayerSingleIso Q (N + 1)).hom := by
  apply HomologicalComplex.to_single_hom_ext
  change (rowPrefixNativeIso Q (N + 1)).hom.f (N + 1) ≫
      (rowPrefixStupidTruncProjection Q N).f (N + 1) =
    (rowPrefixProjection Q N).f (N + 1) ≫ (rowLayerSingleIso Q (N + 1)).hom.f (N + 1)
  let e := Q.stupidTruncXIso (ComplexShape.embeddingDownNatInitialSegment (N + 1))
    (i := ⟨N + 1, Nat.lt_succ_self (N + 1)⟩) (i' := N + 1) rfl
  have hp : (rowPrefixStupidTruncProjection Q N).f (N + 1) =
      e.hom ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ)
        (N + 1) (Q.X (N + 1))).inv := by
    dsimp only [rowPrefixStupidTruncProjection]
    exact HomologicalComplex.mkHomToSingle_f _ _
  rw [rowPrefixNativeIso_hom_f, hp, rowPrefixProjection_f_of_eq Q N (N + 1) rfl,
    rowLayerSingleIso_hom_f]
  dsimp only [rowPrefixNativeTermIso]
  rw [dite_eq_left (Nat.le_refl (N + 1))]
  change (eqToHom (rowPrefixX_of_le Q (N + 1) (N + 1) (Nat.le_refl (N + 1))) ≫
      e.inv) ≫ (e.hom ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ)
          (N + 1) (Q.X (N + 1))).inv) =
    (eqToHom (rowPrefixX_of_eq Q (N + 1) (N + 1) rfl) ≫
      eqToHom (rowLayerX_of_eq Q (N + 1) (N + 1) rfl).symm) ≫
        𝟙 (rowLayerX Q (N + 1) (N + 1))
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Category.comp_id, eqToHom_trans]
  dsimp only [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
    CategoryTheory.eqToIso]
  exact eqToHom_trans (C := D) _ _

end ChainComplex
