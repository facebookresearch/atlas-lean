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

public import Mathlib.Algebra.Homology.SpectralSequence.ComplexShape
public import MathlibExt.Algebra.Homology.PartialTotalSignedRowHomology

/-!
# First-page row coordinates for a partial total

A fixed vertical degree embeds the horizontal chain shape in the first page. The horizontal
map between signed rows commutes with the isomorphisms that remove the vertical signs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]

variable (B : HomologicalComplex₂ C (ComplexShape.down ℕ)
  (ComplexShape.down ℕ))

/-- Fixed vertical degree as a first-page chain shape.

For a natural vertical degree `q`, the map `p ↦ (p, q)` embeds the natural homological chain
shape in the first-page shape `(-1, 0)`. It identifies the horizontal arrows at fixed `q` with
the first-page differential arrows. -/
def partialTotalFirstPageRowEmbedding (q : ℕ) :
    (ComplexShape.down ℕ).Embedding
      (ComplexShape.spectralSequenceNat ⟨(-1 : ℤ), 0⟩) :=
  ComplexShape.Embedding.mk'
    (ComplexShape.down ℕ)
    (ComplexShape.spectralSequenceNat ⟨(-1 : ℤ), 0⟩)
    (fun p => (p, q))
    (fun _ _ h => by simpa using congrArg Prod.fst h)
    (fun p p' => by
      simp only [ComplexShape.spectralSequenceNat_rel_iff]
      constructor
      · intro h
        change p' + 1 = p at h
        constructor <;> omega
      · rintro ⟨h, _⟩
        change p' + 1 = p
        omega)

/-- Index formula for the first-page row embedding.

The row embedding at vertical degree `q` sends horizontal degree `p` to the bidegree `(p, q)`. -/
@[simp]
theorem partialTotalFirstPageRowEmbedding_f (p q : ℕ) :
    (partialTotalFirstPageRowEmbedding q).f p = (p, q) :=
  rfl

instance (q : ℕ) : (partialTotalFirstPageRowEmbedding q).IsRelIff where
  rel' p p' h := by
    change (ComplexShape.spectralSequenceNat ⟨(-1 : ℤ), 0⟩).Rel
      (p, q) (p', q) at h
    change p' + 1 = p
    have hfst : (p : ℤ) + (-1 : ℤ) = p' :=
      ((ComplexShape.spectralSequenceNat_rel_iff
        ⟨(-1 : ℤ), 0⟩ (p, q) (p', q)).mp h).1
    omega

namespace PartialTotalSecondPageInternal

/-- Signed morphisms agreeing after a monomorphism agree before it. -/
theorem partialTotalCycleCoordinateComm
    {D : Type*} [Category D] [Preadditive D]
    {A L M Z : D} (s : ℤˣ) {u v : A ⟶ Z} (hc : u = s • v)
    (a : A ⟶ L) (b : A ⟶ M) (f : M ⟶ L) (i : L ⟶ Z) [Mono i]
    (ha : a ≫ i = u) (hb : b ≫ f ≫ i = v) : a = s • (b ≫ f) := by
  have hb' : (b ≫ f) ≫ i = v := (Category.assoc _ _ _).trans hb
  apply (cancel_mono i).1
  calc
    a ≫ i = u := ha
    _ = s • v := hc
    _ = s • ((b ≫ f) ≫ i) :=
      congrArg (fun t : A ⟶ Z => s • t) hb'.symm
    _ = (s • (b ≫ f)) ≫ i :=
      (Linear.units_smul_comp s (b ≫ f) i).symm

/-- The signed-row term coordinate is the identity morphism. -/
theorem partialTotalSignedRowXHom (p q : ℕ) :
    eqToHom (HomologicalComplex₂.signedRow_X B p q) = 𝟙 ((B.X p).X q) := by
  rfl

end PartialTotalSecondPageInternal

private theorem epsilon_down_succ (p : ℕ) :
    (ComplexShape.down ℕ).ε (p + 1) =
      -(ComplexShape.down ℕ).ε p := by
  have h := ComplexShape.ε_succ
    (c := ComplexShape.down ℕ)
    (show (ComplexShape.down ℕ).Rel (p + 1) p from rfl)
  have h' := congrArg Neg.neg h
  simpa only [neg_neg] using h'.symm

private theorem epsilon_down_succ_pow (p q : ℕ) :
    ((ComplexShape.down ℕ).ε (p + 1)) ^ q =
      (ComplexShape.down ℕ).ε q *
        ((ComplexShape.down ℕ).ε p) ^ q := by
  simp only [ComplexShape.ε_down_ℕ, pow_add, pow_one, mul_pow]
  rw [mul_comm]

/-- Horizontal chain map between signed vertical rows.

The horizontal map from `B.signedRow (p + 1)` to `B.signedRow p` has vertical-degree-`q`
component `ε(q) • (B.d (p + 1) p).f q`. This degree-dependent sign makes the map commute with
the different vertical signs in the two signed rows. -/
noncomputable def partialTotalHorizontalSignedRowMap (p : ℕ) :
    B.signedRow (p + 1) ⟶ B.signedRow p where
  f q := (ComplexShape.down ℕ).ε q • (B.d (p + 1) p).f q
  comm' q q' h := by
    have hp : (ComplexShape.down ℕ).ε (p + 1) =
        -(ComplexShape.down ℕ).ε p := epsilon_down_succ p
    have hq : (ComplexShape.down ℕ).ε q =
        -(ComplexShape.down ℕ).ε q' := by
      have h₀ := ComplexShape.ε_succ (c := ComplexShape.down ℕ) h
      have h₁ := congrArg Neg.neg h₀
      simpa only [neg_neg] using h₁.symm
    change
      ((ComplexShape.down ℕ).ε q • (B.d (p + 1) p).f q) ≫
          ((ComplexShape.down ℕ).ε p • (B.X p).d q q') =
        ((ComplexShape.down ℕ).ε (p + 1) •
            (B.X (p + 1)).d q q') ≫
          ((ComplexShape.down ℕ).ε q' • (B.d (p + 1) p).f q')
    simp only [Linear.units_smul_comp,
      Linear.comp_units_smul, smul_smul]
    rw [(B.d (p + 1) p).comm]
    rw [hp, hq]
    have hscalar :
        (ComplexShape.down ℕ).ε p * (-(ComplexShape.down ℕ).ε q') =
          (ComplexShape.down ℕ).ε q' *
            (-(ComplexShape.down ℕ).ε p) := by
      rw [mul_neg, mul_neg, mul_comm]
    rw [hscalar]

/-- Component of the signed horizontal row map.

For natural `p` and `q`, the degree-`q` component of `B.partialTotalHorizontalSignedRowMap p`
is `ε(q) • (B.d (p + 1) p).f q`. -/
@[simp]
theorem partialTotalHorizontalSignedRowMap_f (p q : ℕ) :
    (B.partialTotalHorizontalSignedRowMap p).f q =
      (ComplexShape.down ℕ).ε q • (B.d (p + 1) p).f q :=
  rfl

/-- Signed horizontal row map agrees with the bicomplex map.

Compose the signed horizontal map with the isomorphism from signed row `p` to `B.X p`. This
equals the signed-row isomorphism at `p + 1` followed by `B.d (p + 1) p`. -/
@[reassoc]
theorem partialTotalHorizontalSignedRowMap_comp_signedRowIso (p : ℕ) :
    B.partialTotalHorizontalSignedRowMap p ≫
        (B.signedRowIso p).hom =
      (B.signedRowIso (p + 1)).hom ≫ B.d (p + 1) p := by
  ext q
  change
    ((ComplexShape.down ℕ).ε q • (B.d (p + 1) p).f q) ≫
        (((ComplexShape.down ℕ).ε p) ^ q • 𝟙 _) =
      (((ComplexShape.down ℕ).ε (p + 1)) ^ q • 𝟙 _) ≫
        (B.d (p + 1) p).f q
  simp only [
    Linear.units_smul_comp, Linear.comp_units_smul,
    Category.id_comp, Category.comp_id, smul_smul]
  have hscalar :
      ((ComplexShape.down ℕ).ε p) ^ q *
          (ComplexShape.down ℕ).ε q =
        ((ComplexShape.down ℕ).ε (p + 1)) ^ q := by
    rw [epsilon_down_succ_pow]
    exact mul_comm _ _
  rw [hscalar]

end HomologicalComplex₂

end
