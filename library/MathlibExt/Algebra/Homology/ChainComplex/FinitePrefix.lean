/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import MathlibExt.Algebra.Homology.InitialSegmentShape
public import MathlibExt.Algebra.Homology.PartialTotalNested

/-! Finite prefixes of chain complexes indexed by the natural numbers. -/

@[expose] public section

open CategoryTheory Limits
open scoped ZeroObject

namespace ChainComplex

universe u v

variable {D : Type u} [Category.{v} D] [HasZeroMorphisms D] [HasZeroObject D]

private lemma prefix_transport_comp_eq_zero
    {X₀ X₁ X₂ Y₀ Y₁ Y₂ : D}
    (e₀ : X₀ = Y₀) (e₁ : X₁ = Y₁) (e₂ : X₂ = Y₂)
    (f : Y₂ ⟶ Y₁) (g : Y₁ ⟶ Y₀) (h : f ≫ g = 0) :
    (eqToHom e₂ ≫ f ≫ eqToHom e₁.symm) ≫
      (eqToHom e₁ ≫ g ≫ eqToHom e₀.symm) = 0 := by
  cases e₀
  cases e₁
  cases e₂
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h

private lemma prefix_transport_comm
    {X₁ X₀ Y₁ Y₀ Z₁ Z₀ : D}
    (e₁ : X₁ = Y₁) (e₀ : X₀ = Y₀)
    (f₁ : Z₁ = Y₁) (f₀ : Z₀ = Y₀) (d : Y₁ ⟶ Y₀) :
    (eqToHom e₁ ≫ eqToHom f₁.symm) ≫
      (eqToHom f₁ ≫ d ≫ eqToHom f₀.symm) =
    (eqToHom e₁ ≫ d ≫ eqToHom e₀.symm) ≫
      (eqToHom e₀ ≫ eqToHom f₀.symm) := by
  cases e₁
  cases e₀
  cases f₁
  cases f₀
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The terms retained in the prefix ending at degree N. -/
noncomputable def rowPrefixX (Q : ChainComplex D ℕ) (N q : ℕ) : D :=
  if q ≤ N then Q.X q else 0

lemma rowPrefixX_of_le (Q : ChainComplex D ℕ) (N q : ℕ) (h : q ≤ N) :
    rowPrefixX Q N q = Q.X q := by
  simp only [rowPrefixX, if_pos h]

lemma rowPrefixX_of_not_le (Q : ChainComplex D ℕ) (N q : ℕ) (h : ¬q ≤ N) :
    rowPrefixX Q N q = 0 := by
  simp only [rowPrefixX, if_neg h]

/-- A retained differential is transported from Q; all other differentials vanish. -/
noncomputable def rowPrefixD (Q : ChainComplex D ℕ) (N q : ℕ) :
    rowPrefixX Q N (q + 1) ⟶ rowPrefixX Q N q :=
  if h : q + 1 ≤ N then
    eqToHom (rowPrefixX_of_le Q N (q + 1) h) ≫ Q.d (q + 1) q ≫
      eqToHom (rowPrefixX_of_le Q N q (Nat.le_trans (Nat.le_succ q) h)).symm
  else 0

lemma rowPrefixD_sq (Q : ChainComplex D ℕ) (N q : ℕ) :
    rowPrefixD Q N (q + 1) ≫ rowPrefixD Q N q = 0 := by
  by_cases h₂ : q + 2 ≤ N
  · have h₁ : q + 1 ≤ N := Nat.le_trans (Nat.le_succ (q + 1)) h₂
    have h₀ : q ≤ N := Nat.le_trans (Nat.le_succ q) h₁
    simp only [rowPrefixD, dif_pos h₂, dif_pos h₁]
    exact prefix_transport_comp_eq_zero
      (rowPrefixX_of_le Q N q h₀)
      (rowPrefixX_of_le Q N (q + 1) h₁)
      (rowPrefixX_of_le Q N (q + 2) h₂)
      (Q.d (q + 2) (q + 1)) (Q.d (q + 1) q)
      (Q.d_comp_d (q + 2) (q + 1) q)
  · simp only [rowPrefixD, dif_neg h₂, Limits.zero_comp]

/-- The chain complex formed by the first N+1 terms of Q. -/
noncomputable def rowPrefix (Q : ChainComplex D ℕ) (N : ℕ) : ChainComplex D ℕ :=
  ChainComplex.of (rowPrefixX Q N) (rowPrefixD Q N) (rowPrefixD_sq Q N)

@[simp] lemma rowPrefix_X (Q : ChainComplex D ℕ) (N q : ℕ) :
    (rowPrefix Q N).X q = rowPrefixX Q N q := rfl

/-- The inclusion of a finite prefix in Q. -/
noncomputable def rowPrefixι (Q : ChainComplex D ℕ) (N : ℕ) : rowPrefix Q N ⟶ Q :=
  ChainComplex.ofHom
    (fun q => if h : q ≤ N then eqToHom (rowPrefixX_of_le Q N q h) else 0)
    (by
      intro q
      change
        ((if h : q + 1 ≤ N then eqToHom (rowPrefixX_of_le Q N (q + 1) h) else 0) :
          rowPrefixX Q N (q + 1) ⟶ Q.X (q + 1)) ≫ Q.d (q + 1) q =
        ChainComplex.of.d (rowPrefixX Q N) (rowPrefixD Q N) (q + 1) q ≫
          ((if h : q ≤ N then eqToHom (rowPrefixX_of_le Q N q h) else 0) :
            rowPrefixX Q N q ⟶ Q.X q)
      rw [ChainComplex.of_d (rowPrefixX Q N) (rowPrefixD Q N) q]
      by_cases h₁ : q + 1 ≤ N
      · have h₀ : q ≤ N := Nat.le_trans (Nat.le_succ q) h₁
        rw [dite_eq_left h₁, dite_eq_left h₀]
        unfold rowPrefixD
        rw [dite_eq_left h₁]
        simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
          (prefix_transport_comm
            (rowPrefixX_of_le Q N (q + 1) h₁)
            (rowPrefixX_of_le Q N q h₀)
            (rfl : Q.X (q + 1) = Q.X (q + 1))
            (rfl : Q.X q = Q.X q) (Q.d (q + 1) q))
      · rw [dite_eq_right h₁]
        unfold rowPrefixD
        rw [dite_eq_right h₁]
        simp only [Limits.zero_comp])

/-- The inclusion obtained by retaining one further row. -/
noncomputable def rowPrefixStep (Q : ChainComplex D ℕ) (N : ℕ) :
    rowPrefix Q N ⟶ rowPrefix Q (N + 1) :=
  ChainComplex.ofHom
    (fun q => if h : q ≤ N then
      eqToHom (rowPrefixX_of_le Q N q h) ≫
        eqToHom (rowPrefixX_of_le Q (N + 1) q
          (Nat.le_trans h (Nat.le_succ N))).symm
      else 0)
    (by
      intro q
      change
        ((if h : q + 1 ≤ N then
            eqToHom (rowPrefixX_of_le Q N (q + 1) h) ≫
              eqToHom (rowPrefixX_of_le Q (N + 1) (q + 1)
                (Nat.le_trans h (Nat.le_succ N))).symm
          else 0) : rowPrefixX Q N (q + 1) ⟶ rowPrefixX Q (N + 1) (q + 1)) ≫
            ChainComplex.of.d (rowPrefixX Q (N + 1)) (rowPrefixD Q (N + 1)) (q + 1) q =
        ChainComplex.of.d (rowPrefixX Q N) (rowPrefixD Q N) (q + 1) q ≫
          ((if h : q ≤ N then
              eqToHom (rowPrefixX_of_le Q N q h) ≫
                eqToHom (rowPrefixX_of_le Q (N + 1) q
                  (Nat.le_trans h (Nat.le_succ N))).symm
            else 0) : rowPrefixX Q N q ⟶ rowPrefixX Q (N + 1) q)
      rw [ChainComplex.of_d (rowPrefixX Q (N + 1)) (rowPrefixD Q (N + 1)) q,
        ChainComplex.of_d (rowPrefixX Q N) (rowPrefixD Q N) q]
      by_cases h₁ : q + 1 ≤ N
      · have h₀ : q ≤ N := Nat.le_trans (Nat.le_succ q) h₁
        have h₁' : q + 1 ≤ N + 1 := Nat.le_trans h₁ (Nat.le_succ N)
        have h₀' : q ≤ N + 1 := Nat.le_trans h₀ (Nat.le_succ N)
        rw [dite_eq_left h₁, dite_eq_left h₀]
        unfold rowPrefixD
        rw [dite_eq_left h₁', dite_eq_left h₁]
        exact prefix_transport_comm
          (rowPrefixX_of_le Q N (q + 1) h₁)
          (rowPrefixX_of_le Q N q h₀)
          (rowPrefixX_of_le Q (N + 1) (q + 1) h₁')
          (rowPrefixX_of_le Q (N + 1) q h₀') (Q.d (q + 1) q)
      · rw [dite_eq_right h₁]
        unfold rowPrefixD
        rw [dite_eq_right h₁]
        simp only [Limits.zero_comp])

lemma rowPrefixι_f_of_le (Q : ChainComplex D ℕ) (N q : ℕ) (h : q ≤ N) :
    (rowPrefixι Q N).f q = eqToHom (rowPrefixX_of_le Q N q h) := by
  change
    ((if k : q ≤ N then eqToHom (rowPrefixX_of_le Q N q k) else 0) :
      rowPrefixX Q N q ⟶ Q.X q) = eqToHom (rowPrefixX_of_le Q N q h)
  exact dite_eq_left h

lemma rowPrefixι_f_of_not_le (Q : ChainComplex D ℕ) (N q : ℕ) (h : ¬q ≤ N) :
    (rowPrefixι Q N).f q = 0 := by
  change
    ((if k : q ≤ N then eqToHom (rowPrefixX_of_le Q N q k) else 0) :
      rowPrefixX Q N q ⟶ Q.X q) = 0
  exact dite_eq_right h

lemma rowPrefixStep_f_of_le (Q : ChainComplex D ℕ) (N q : ℕ) (h : q ≤ N) :
    (rowPrefixStep Q N).f q =
      eqToHom (rowPrefixX_of_le Q N q h) ≫
        eqToHom (rowPrefixX_of_le Q (N + 1) q
          (Nat.le_trans h (Nat.le_succ N))).symm := by
  change
    ((if k : q ≤ N then
        eqToHom (rowPrefixX_of_le Q N q k) ≫
          eqToHom (rowPrefixX_of_le Q (N + 1) q
            (Nat.le_trans k (Nat.le_succ N))).symm
      else 0) : rowPrefixX Q N q ⟶ rowPrefixX Q (N + 1) q) =
      eqToHom (rowPrefixX_of_le Q N q h) ≫
        eqToHom (rowPrefixX_of_le Q (N + 1) q
          (Nat.le_trans h (Nat.le_succ N))).symm
  exact dite_eq_left h

lemma rowPrefixStep_f_of_not_le (Q : ChainComplex D ℕ) (N q : ℕ) (h : ¬q ≤ N) :
    (rowPrefixStep Q N).f q = 0 := by
  change
    ((if k : q ≤ N then
        eqToHom (rowPrefixX_of_le Q N q k) ≫
          eqToHom (rowPrefixX_of_le Q (N + 1) q
            (Nat.le_trans k (Nat.le_succ N))).symm
      else 0) : rowPrefixX Q N q ⟶ rowPrefixX Q (N + 1) q) = 0
  exact dite_eq_right h

@[reassoc] lemma rowPrefixStep_comp_ι (Q : ChainComplex D ℕ) (N : ℕ) :
    rowPrefixStep Q N ≫ rowPrefixι Q (N + 1) = rowPrefixι Q N := by
  ext q
  change (rowPrefixStep Q N).f q ≫ (rowPrefixι Q (N + 1)).f q =
    (rowPrefixι Q N).f q
  by_cases h : q ≤ N
  · have h' : q ≤ N + 1 := Nat.le_trans h (Nat.le_succ N)
    rw [rowPrefixStep_f_of_le Q N q h, rowPrefixι_f_of_le Q (N + 1) q h',
      rowPrefixι_f_of_le Q N q h]
    let e : rowPrefixX Q N q = Q.X q := rowPrefixX_of_le Q N q h
    let e' : rowPrefixX Q (N + 1) q = Q.X q := rowPrefixX_of_le Q (N + 1) q h'
    change (eqToHom e ≫ eqToHom e'.symm) ≫ eqToHom e' = eqToHom e
    have cancel : eqToHom e'.symm ≫ eqToHom e' = 𝟙 (Q.X q) :=
      (eqToHom_trans e'.symm e').trans (eqToHom_refl (Q.X q) _)
    calc
      (eqToHom e ≫ eqToHom e'.symm) ≫ eqToHom e' =
          eqToHom e ≫ (eqToHom e'.symm ≫ eqToHom e') := Category.assoc _ _ _
      _ = eqToHom e ≫ 𝟙 (Q.X q) :=
        congrArg (fun t : Q.X q ⟶ Q.X q => eqToHom e ≫ t) cancel
      _ = eqToHom e := Category.comp_id _
  · rw [rowPrefixStep_f_of_not_le Q N q h, rowPrefixι_f_of_not_le Q N q h]
    simp only [Limits.zero_comp]

/-- The explicit prefix term is canonically the term of the native stupid truncation. -/
noncomputable def rowPrefixNativeTermIso (Q : ChainComplex D ℕ) (N q : ℕ) :
    (rowPrefix Q N).X q ≅
      (Q.stupidTrunc (ComplexShape.embeddingDownNatInitialSegment N)).X q :=
  if hq : q ≤ N then
    eqToIso (rowPrefixX_of_le Q N q hq) ≪≫
      (Q.stupidTruncXIso (ComplexShape.embeddingDownNatInitialSegment N)
        (i := ⟨q, Nat.lt_succ_of_le hq⟩) rfl).symm
  else by
    have h₁ : IsZero ((rowPrefix Q N).X q) := by
      change IsZero (rowPrefixX Q N q)
      rw [rowPrefixX_of_not_le Q N q hq]
      exact isZero_zero D
    have h₂ : IsZero ((Q.stupidTrunc
        (ComplexShape.embeddingDownNatInitialSegment N)).X q) := by
      apply Q.isZero_stupidTrunc_X
      intro i hi
      apply hq
      have h : (i : ℕ) = q := hi
      rw [← h]
      exact Nat.le_of_lt_succ i.isLt
    exact h₁.iso h₂

/-- Prefix term coordinates commute with the native truncation inclusion. -/
@[reassoc]
lemma rowPrefixNativeTermIso_hom_iota (Q : ChainComplex D ℕ) (N q : ℕ) :
    (rowPrefixNativeTermIso Q N q).hom ≫
      (Q.ιStupidTrunc (ComplexShape.embeddingDownNatInitialSegment N)).f q =
        (rowPrefixι Q N).f q := by
  by_cases hq : q ≤ N
  · obtain ⟨i, rfl⟩ : ∃ i : Fin (N + 1),
        (ComplexShape.embeddingDownNatInitialSegment N).f i = q :=
      ⟨⟨q, Nat.lt_succ_of_le hq⟩, rfl⟩
    have hι : (Q.ιStupidTrunc (ComplexShape.embeddingDownNatInitialSegment N)).f
        ((ComplexShape.embeddingDownNatInitialSegment N).f i) =
        (Q.stupidTruncXIso (ComplexShape.embeddingDownNatInitialSegment N)
          (i := i) rfl).hom := by
      simp only [HomologicalComplex.ιStupidTrunc_f,
        HomologicalComplex.ιStupidTruncf_eq, HomologicalComplex.stupidTruncXIso_rfl]
    dsimp only [rowPrefixNativeTermIso]
    rw [dite_eq_left hq]
    change (eqToHom (rowPrefixX_of_le Q N
        ((ComplexShape.embeddingDownNatInitialSegment N).f i) hq) ≫
        (Q.stupidTruncXIso (ComplexShape.embeddingDownNatInitialSegment N)
          (i := i) rfl).inv) ≫
        (Q.ιStupidTrunc (ComplexShape.embeddingDownNatInitialSegment N)).f
          ((ComplexShape.embeddingDownNatInitialSegment N).f i) =
      (rowPrefixι Q N).f ((ComplexShape.embeddingDownNatInitialSegment N).f i)
    rw [hι, rowPrefixι_f_of_le Q N
      ((ComplexShape.embeddingDownNatInitialSegment N).f i) hq]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · have hzero : IsZero ((rowPrefix Q N).X q) := by
      change IsZero (rowPrefixX Q N q)
      rw [rowPrefixX_of_not_le Q N q hq]
      exact isZero_zero D
    exact hzero.eq_of_src _ _

/-- The prefix is isomorphic to the stupid truncation at the initial segment \(0,\dots,N\).

The comparison sends each prefix term to the truncation term. Its forward map followed
by the truncation inclusion equals `rowPrefixι Q N`. -/
noncomputable def rowPrefixNativeIso (Q : ChainComplex D ℕ) (N : ℕ) :
    rowPrefix Q N ≅ Q.stupidTrunc (ComplexShape.embeddingDownNatInitialSegment N) :=
  HomologicalComplex.Hom.isoOfComponents (rowPrefixNativeTermIso Q N)
    (by
      intro q r hqr
      apply (cancel_mono
        ((Q.ιStupidTrunc (ComplexShape.embeddingDownNatInitialSegment N)).f r)).1
      simp only [Category.assoc]
      rw [← (Q.ιStupidTrunc (ComplexShape.embeddingDownNatInitialSegment N)).comm q r]
      rw [rowPrefixNativeTermIso_hom_iota_assoc, rowPrefixNativeTermIso_hom_iota]
      exact (rowPrefixι Q N).comm q r)

@[simp]
lemma rowPrefixNativeIso_hom_f (Q : ChainComplex D ℕ) (N q : ℕ) :
    (rowPrefixNativeIso Q N).hom.f q = (rowPrefixNativeTermIso Q N q).hom := rfl

/-- The native inclusion is compatible with the explicit coordinate inclusion. -/
@[reassoc]
lemma rowPrefixNativeIso_hom_iota (Q : ChainComplex D ℕ) (N : ℕ) :
    (rowPrefixNativeIso Q N).hom ≫
      Q.ιStupidTrunc (ComplexShape.embeddingDownNatInitialSegment N) = rowPrefixι Q N := by
  apply HomologicalComplex.hom_ext
  intro q
  change (rowPrefixNativeTermIso Q N q).hom ≫
    (Q.ιStupidTrunc (ComplexShape.embeddingDownNatInitialSegment N)).f q = _
  exact rowPrefixNativeTermIso_hom_iota Q N q

/-- Retaining one more row is the canonical native nested-truncation map under the charts. -/
lemma rowPrefixNativeIso_step (Q : ChainComplex D ℕ) (N : ℕ) :
    rowPrefixStep Q N ≫ (rowPrefixNativeIso Q (N + 1)).hom =
      (rowPrefixNativeIso Q N).hom ≫ Q.stupidTruncMapOfRangeLE
        (ComplexShape.embeddingDownNatInitialSegment N)
        (ComplexShape.embeddingDownNatInitialSegment (N + 1))
        (ComplexShape.embeddingDownNatInitialSegment_rangeLE (Nat.le_succ N)) := by
  haveI : Mono (Q.ιStupidTrunc (ComplexShape.embeddingDownNatInitialSegment (N + 1))) :=
    HomologicalComplex.mono_of_mono_f _ (fun _ => inferInstance)
  apply (cancel_mono
    (Q.ιStupidTrunc (ComplexShape.embeddingDownNatInitialSegment (N + 1)))).1
  simp only [Category.assoc, rowPrefixNativeIso_hom_iota,
    HomologicalComplex.stupidTruncMapOfRangeLE_ιStupidTrunc, rowPrefixStep_comp_ι]

end ChainComplex
