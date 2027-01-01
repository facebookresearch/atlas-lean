/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChainComplex.FinitePrefixLayer
public import MathlibExt.Algebra.Homology.TotalComplex.ComponentSplitting
public import MathlibExt.Algebra.Homology.TotalComplex.HasTotalOfCoproducts
public import MathlibExt.Algebra.Homology.Embedding.DownNatToInt
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.HomologicalBicomplex

/-! Finite row-prefix sequences remain short exact after extension, flip, and totalization. -/

@[expose] public noncomputable section

open CategoryTheory Limits HomologicalComplex HomologicalComplex₂
open scoped ZeroObject

namespace ChainComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {I : Type} {c : ComplexShape I}
variable (Q : ChainComplex (HomologicalComplex C c) ℕ) (N : ℕ)

noncomputable def prefixBicomplex : HomologicalComplex₂ C c (ComplexShape.down ℤ) :=
  HomologicalComplex₂.flip ((rowPrefix Q N).extend ComplexShape.embeddingDownNatToInt)

noncomputable def prefixLayerBicomplex : HomologicalComplex₂ C c (ComplexShape.down ℤ) :=
  HomologicalComplex₂.flip ((rowLayer Q (N + 1)).extend ComplexShape.embeddingDownNatToInt)

noncomputable def prefixBicomplexStep : prefixBicomplex Q N ⟶ prefixBicomplex Q (N + 1) :=
  (HomologicalComplex₂.flipFunctor C (ComplexShape.down ℤ) c).map
    ((ComplexShape.embeddingDownNatToInt.extendFunctor (HomologicalComplex C c)).map
      (rowPrefixStep Q N))

noncomputable def prefixBicomplexProjection :
    prefixBicomplex Q (N + 1) ⟶ prefixLayerBicomplex Q N :=
  (HomologicalComplex₂.flipFunctor C (ComplexShape.down ℤ) c).map
    ((ComplexShape.embeddingDownNatToInt.extendFunctor (HomologicalComplex C c)).map
      (rowPrefixProjection Q N))

private lemma component_isZero_of_complex_isZero {K : HomologicalComplex C c}
    (hK : IsZero K) (p : I) : IsZero (K.X p) := by
  apply (IsZero.iff_id_eq_zero (K.X p)).mpr
  have h : 𝟙 K = 0 := hK.eq_of_src _ _
  exact congrArg (fun f : K ⟶ K => f.f p) h

/-- Extending a nonnegatively indexed chain complex gives zero components in negative rows. -/
lemma extendedTerm_isZero (K : ChainComplex (HomologicalComplex C c) ℕ)
    (p : I) (q : ℤ) (hq : q < 0) :
    IsZero (((K.extend ComplexShape.embeddingDownNatToInt).X q).X p) := by
  have hK : IsZero ((K.extend ComplexShape.embeddingDownNatToInt).X q) :=
    K.isZero_extend_X ComplexShape.embeddingDownNatToInt q (by
      intro n
      change (n : ℤ) ≠ q
      omega)
  exact component_isZero_of_complex_isZero hK p

noncomputable def rowTermIso (K : ChainComplex (HomologicalComplex C c) ℕ)
    (p : I) (q : ℕ) :
    ((HomologicalComplex₂.flip (K.extend ComplexShape.embeddingDownNatToInt)).X p).X (q : ℤ) ≅
      (K.X q).X p :=
  (HomologicalComplex.eval C c p).mapIso
    (K.extendXIso ComplexShape.embeddingDownNatToInt
      (rfl : ComplexShape.embeddingDownNatToInt.f q = (q : ℤ)))

lemma prefixBicomplexStep_component (p : I) (q : ℕ) :
    ((prefixBicomplexStep Q N).f p).f (q : ℤ) =
      (rowTermIso (rowPrefix Q N) p q).hom ≫ ((rowPrefixStep Q N).f q).f p ≫
        (rowTermIso (rowPrefix Q (N + 1)) p q).inv := by
  change ((HomologicalComplex.extendMap (rowPrefixStep Q N)
    ComplexShape.embeddingDownNatToInt).f (q : ℤ)).f p =
    ((rowPrefix Q N).extendXIso ComplexShape.embeddingDownNatToInt rfl).hom.f p ≫
      ((rowPrefixStep Q N).f q).f p ≫
        ((rowPrefix Q (N + 1)).extendXIso ComplexShape.embeddingDownNatToInt rfl).inv.f p
  exact congrArg (fun f => f.f p)
    (HomologicalComplex.extendMap_f (φ := rowPrefixStep Q N)
      (e := ComplexShape.embeddingDownNatToInt) (i := q) (i' := (q : ℤ)) rfl)

lemma prefixBicomplexProjection_component (p : I) (q : ℕ) :
    ((prefixBicomplexProjection Q N).f p).f (q : ℤ) =
      (rowTermIso (rowPrefix Q (N + 1)) p q).hom ≫
        ((rowPrefixProjection Q N).f q).f p ≫
          (rowTermIso (rowLayer Q (N + 1)) p q).inv := by
  change ((HomologicalComplex.extendMap (rowPrefixProjection Q N)
    ComplexShape.embeddingDownNatToInt).f (q : ℤ)).f p =
    ((rowPrefix Q (N + 1)).extendXIso ComplexShape.embeddingDownNatToInt rfl).hom.f p ≫
      ((rowPrefixProjection Q N).f q).f p ≫
        ((rowLayer Q (N + 1)).extendXIso ComplexShape.embeddingDownNatToInt rfl).inv.f p
  exact congrArg (fun f => f.f p)
    (HomologicalComplex.extendMap_f (φ := rowPrefixProjection Q N)
      (e := ComplexShape.embeddingDownNatToInt) (i := q) (i' := (q : ℤ)) rfl)

noncomputable def originalPrefixComponent (p : I) (q : ℕ) : ShortComplex C :=
  ((rowPrefixShortComplex Q N).map
    (HomologicalComplex.eval (HomologicalComplex C c) (ComplexShape.down ℕ) q)).map
      (HomologicalComplex.eval C c p)

private lemma iso_conjugate_comp_zero
    {X₀ X₁ X₂ Y₀ Y₁ Y₂ : C}
    (e₀ : X₀ ≅ Y₀) (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂)
    (f : Y₀ ⟶ Y₁) (g : Y₁ ⟶ Y₂) (h : f ≫ g = 0) :
    (e₀.hom ≫ f ≫ e₁.inv) ≫ (e₁.hom ≫ g ≫ e₂.inv) = 0 := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc f g e₂.inv, h, Limits.zero_comp, Limits.comp_zero]

lemma prefixBicomplexPoint_zero (p : I) (q : ℤ) :
    ((prefixBicomplexStep Q N).f p).f q ≫
      ((prefixBicomplexProjection Q N).f p).f q = 0 := by
  rcases lt_or_ge q 0 with hq | hq
  · exact (extendedTerm_isZero (rowPrefix Q N) p q hq).eq_of_src _ _
  · lift q to ℕ using hq
    rw [prefixBicomplexStep_component Q N p q,
      prefixBicomplexProjection_component Q N p q]
    exact iso_conjugate_comp_zero
      (rowTermIso (rowPrefix Q N) p q)
      (rowTermIso (rowPrefix Q (N + 1)) p q)
      (rowTermIso (rowLayer Q (N + 1)) p q)
      (((rowPrefixStep Q N).f q).f p) (((rowPrefixProjection Q N).f q).f p)
      (originalPrefixComponent Q N p q).zero

noncomputable def prefixComponent (p : I) (q : ℤ) : ShortComplex C :=
  ShortComplex.mk (((prefixBicomplexStep Q N).f p).f q)
    (((prefixBicomplexProjection Q N).f p).f q) (prefixBicomplexPoint_zero Q N p q)

/-- The three inverse extension-and-flip term charts send the original component
short complex at \(p,q\) to the extended-and-flipped component at \(p,\uparrow q\).

They are the inverse term charts for `rowPrefix Q N`, `rowPrefix Q (N + 1)`,
and `rowLayer Q (N + 1)`, and commute with the inclusion and projection. -/
noncomputable def prefixComponentIso (p : I) (q : ℕ) :
    originalPrefixComponent Q N p q ≅ prefixComponent Q N p (q : ℤ) :=
  ShortComplex.isoMk
    (rowTermIso (rowPrefix Q N) p q).symm
    (rowTermIso (rowPrefix Q (N + 1)) p q).symm
    (rowTermIso (rowLayer Q (N + 1)) p q).symm
    (by
      change (rowTermIso (rowPrefix Q N) p q).inv ≫
          ((prefixBicomplexStep Q N).f p).f (q : ℤ) =
        ((rowPrefixStep Q N).f q).f p ≫
          (rowTermIso (rowPrefix Q (N + 1)) p q).inv
      rw [prefixBicomplexStep_component Q N p q]
      exact Iso.inv_hom_id_assoc (rowTermIso (rowPrefix Q N) p q) _)
    (by
      change (rowTermIso (rowPrefix Q (N + 1)) p q).inv ≫
          ((prefixBicomplexProjection Q N).f p).f (q : ℤ) =
        ((rowPrefixProjection Q N).f q).f p ≫
          (rowTermIso (rowLayer Q (N + 1)) p q).inv
      rw [prefixBicomplexProjection_component Q N p q]
      exact Iso.inv_hom_id_assoc (rowTermIso (rowPrefix Q (N + 1)) p q) _)

/-- The extended and flipped prefix sequence splits at every component. -/
noncomputable def prefixComponentSplitting (p : I) (q : ℤ) :
    (prefixComponent Q N p q).Splitting := by
  cases q with
  | ofNat q =>
    exact ((rowPrefixShortComplexSplitting Q N q).map
      (HomologicalComplex.eval C c p)).ofIso (prefixComponentIso Q N p q)
  | negSucc q =>
    apply ShortComplex.Splitting.ofIsZero
    · exact extendedTerm_isZero (rowPrefix Q N) p (Int.negSucc q) (by omega)
    · exact extendedTerm_isZero (rowPrefix Q (N + 1)) p (Int.negSucc q) (by omega)
    · exact extendedTerm_isZero (rowLayer Q (N + 1)) p (Int.negSucc q) (by omega)

variable {J : Type} (c₁₂ : ComplexShape J)
variable [TotalComplexShape c (ComplexShape.down ℤ) c₁₂] [DecidableEq J] [HasCoproducts.{0} C]

noncomputable def prefixTotalShortComplex : ShortComplex (HomologicalComplex C c₁₂) := by
  letI : (prefixBicomplex Q N).HasTotal c₁₂ :=
    HomologicalComplex₂.hasTotal_of_hasCoproducts c₁₂ (prefixBicomplex Q N)
  letI : (prefixBicomplex Q (N + 1)).HasTotal c₁₂ :=
    HomologicalComplex₂.hasTotal_of_hasCoproducts c₁₂ (prefixBicomplex Q (N + 1))
  letI : (prefixLayerBicomplex Q N).HasTotal c₁₂ :=
    HomologicalComplex₂.hasTotal_of_hasCoproducts c₁₂ (prefixLayerBicomplex Q N)
  exact HomologicalComplex₂.componentwiseTotalShortComplex c₁₂
    (prefixBicomplexStep Q N) (prefixBicomplexProjection Q N) (prefixBicomplexPoint_zero Q N)

/-- Successive extended row prefixes have a short exact total sequence.

Let \(C\) be abelian with small coproducts, \(c\) a complex shape on a
small type \(I\), and
\(Q\in\operatorname{ChainComplex}(\operatorname{HomologicalComplex}(C,c),\mathbb N)\).
Extend the prefixes through \(N\) and \(N+1\) by zero to integer row
indices and flip the two directions. For any small index type \(J\) with
decidable equality, shape
\(c_{12}\) on \(J\), and total-shape structure for \(c\),
\(\operatorname{down}\mathbb Z\), and \(c_{12}\), the inclusion and
projection onto the layer in row \(N+1\) give
\(0\to\operatorname{Tot}P_NQ\to\operatorname{Tot}P_{N+1}Q
\to\operatorname{Tot}L_{N+1}Q\to0\).
Here the total maps are induced by the original prefix inclusion and
last-row projection; extension, flip and totalization retain those maps. -/
theorem prefixTotalShortComplex_shortExact :
    (prefixTotalShortComplex (Q := Q) (N := N) (c₁₂ := c₁₂)).ShortExact := by
  letI : (prefixBicomplex Q N).HasTotal c₁₂ :=
    HomologicalComplex₂.hasTotal_of_hasCoproducts c₁₂ (prefixBicomplex Q N)
  letI : (prefixBicomplex Q (N + 1)).HasTotal c₁₂ :=
    HomologicalComplex₂.hasTotal_of_hasCoproducts c₁₂ (prefixBicomplex Q (N + 1))
  letI : (prefixLayerBicomplex Q N).HasTotal c₁₂ :=
    HomologicalComplex₂.hasTotal_of_hasCoproducts c₁₂ (prefixLayerBicomplex Q N)
  change (HomologicalComplex₂.componentwiseTotalShortComplex c₁₂
    (prefixBicomplexStep Q N) (prefixBicomplexProjection Q N)
    (prefixBicomplexPoint_zero Q N)).ShortExact
  exact HomologicalComplex₂.componentwiseTotalShortComplex_shortExact c₁₂
    (prefixBicomplexStep Q N) (prefixBicomplexProjection Q N)
    (prefixBicomplexPoint_zero Q N) (prefixComponentSplitting Q N)

end ChainComplex
