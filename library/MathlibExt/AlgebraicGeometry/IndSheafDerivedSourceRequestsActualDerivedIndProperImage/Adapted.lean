/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.EssentialImage
import MathlibExt.Algebra.Homology.KInjective.FunctorialResolution

/-!
# A restricted nullhomotopy criterion for replacements

Let `J : B ⥤ C` be a fully faithful additive functor preserving finite limits and colimits
between abelian categories with homs in `Type 0`. Fix a class `P` of objects of `C`. Assume
every graded map from an acyclic cochain complex with terms in `P` to objects in the image
of `J` factors degreewise through one acyclic quotient complex with terms in the essential
image of `J`. Then `J` sends K-injective complexes to complexes adapted to `P`.

If `B` is Grothendieck abelian, every cochain complex in `C` with terms in the essential
image of `J` admits a monic quasi-isomorphism to a complex adapted to `P`.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.IndSheafResolutions

open CategoryTheory CategoryTheory.Limits

variable {B C : Type*} [Category.{0} B] [Category.{0} C] [Abelian B] [Abelian C]

/-- A complex is adapted to `P` if all maps into it from acyclic complexes with
terms satisfying `P` are nullhomotopic. -/
@[expose] public def Adapted (P : ObjectProperty C) (I : CochainComplex C ℤ) : Prop :=
  ∀ (A : CochainComplex C ℤ), A.Acyclic → (∀ i, P (A.X i)) →
    ∀ f : A ⟶ I, Nonempty (Homotopy f 0)

variable (J : B ⥤ C) [J.Additive] [J.Full] [J.Faithful]

set_option backward.isDefEq.respectTransparency false

/-- A complex with terms in the essential image of a fully faithful additive functor
between abelian categories lifts up to isomorphism. -/
public theorem lift_complex (X : CochainComplex C ℤ) (h : ∀ i, J.essImage (X.X i)) :
    (J.mapHomologicalComplex (.up ℤ)).essImage X := by
  let Y i := (h i).witness
  let e (i : ℤ) : J.obj (Y i) ≅ X.X i := (h i).getIso
  let d (i j : ℤ) := J.preimage ((e i).hom ≫ X.d i j ≫ (e j).inv)
  let Z : CochainComplex B ℤ :=
    { X := Y
      d := d
      shape i j hij := by
        apply J.map_injective
        simp [d, X.shape _ _ hij]
      d_comp_d' i j l _ _ := by
        apply J.map_injective
        simp [d] }
  refine ⟨Z, ⟨HomologicalComplex.Hom.isoOfComponents e ?_⟩⟩
  intro i j _
  change _ = J.map (d i j) ≫ _
  simp [d]

private lemma assemble {A Q I : CochainComplex C ℤ} (p : A ⟶ Q) (hp : ∀ i, Epi (p.f i))
    (f : A ⟶ I) (h : ∀ i, ∃ g : Q.X i ⟶ I.X i, p.f i ≫ g = f.f i) :
    ∃ g : Q ⟶ I, p ≫ g = f := by
  choose g hg using h
  refine ⟨{ f := g, comm' := ?_ }, ?_⟩
  · intro i j _
    have := hp i
    apply (cancel_epi (p.f i)).mp
    rw [← Category.assoc, hg, f.comm, ← Category.assoc, p.comm, Category.assoc, hg]
  · ext i
    exact hg i

variable [PreservesFiniteLimits J] [PreservesFiniteColimits J]

/-- For a fully faithful additive exact functor between abelian categories, maps from
acyclic complexes with terms in its essential image into images of K-injectives are
nullhomotopic. -/
public lemma homotopy_of_image {Q : CochainComplex C ℤ} (hQ : Q.Acyclic)
    (hq : ∀ i, J.essImage (Q.X i)) {I : CochainComplex B ℤ} [I.IsKInjective]
    (f : Q ⟶ (J.mapHomologicalComplex (.up ℤ)).obj I) : Nonempty (Homotopy f 0) := by
  obtain ⟨L, ⟨e⟩⟩ := lift_complex J Q hq
  have hL : L.Acyclic := fun i =>
    ((L.sc i).exact_map_iff_of_faithful J).mp ((hQ i).of_iso e.symm)
  obtain ⟨g, hg⟩ := (J.mapHomologicalComplex (.up ℤ)).map_surjective (e.hom ≫ f)
  have h := (J.mapHomotopy (CochainComplex.IsKInjective.homotopyZero g hL)).compLeft e.inv
  rw [hg, e.inv_hom_id_assoc, Functor.map_zero, comp_zero] at h
  exact ⟨h⟩

/-- Graded maps from acyclic `P`-tests into objects in the image of `J` factor
degreewise through a common acyclic quotient with terms in the essential image. -/
@[expose] public def TestQuotients (P : ObjectProperty C) : Prop :=
  ∀ (A : CochainComplex C ℤ), A.Acyclic → (∀ i, P (A.X i)) →
    ∀ (Y : ℤ → B) (f : ∀ i, A.X i ⟶ J.obj (Y i)),
      ∃ (Q : CochainComplex C ℤ) (p : A ⟶ Q), Q.Acyclic ∧ (∀ i, Epi (p.f i)) ∧
        (∀ i, J.essImage (Q.X i)) ∧ ∀ i, ∃ g : Q.X i ⟶ J.obj (Y i), p.f i ≫ g = f i

variable {P : ObjectProperty C}

/-- A fully faithful additive exact functor satisfying the test quotient condition
takes any K-injective complex to one adapted to `P`. -/
public lemma adapted_image (h : TestQuotients J P) (I : CochainComplex B ℤ) [I.IsKInjective] :
    Adapted P ((J.mapHomologicalComplex (.up ℤ)).obj I) := by
  intro A hA ha f
  obtain ⟨Q, p, hQ, hp, hq, hg⟩ := h A hA ha I.X f.f
  obtain ⟨g, rfl⟩ := assemble p hp f hg
  obtain ⟨H⟩ := homotopy_of_image J hQ hq g
  exact ⟨(H.compLeft p).trans (.ofEq (comp_zero))⟩

/-- Let `J` be a fully faithful additive exact functor from a Grothendieck abelian
category to an abelian category, satisfying `TestQuotients J P`. Every complex with
terms in its essential image admits a monic quasi-isomorphism to a complex adapted to
`P`, by transfer of `CochainComplex.exists_functorial_quasiIso_isKInjective`. -/
public theorem exists_adapted [IsGrothendieckAbelian.{0} B] (h : TestQuotients J P)
    (X : CochainComplex C ℤ) (hx : ∀ i, J.essImage (X.X i)) :
    ∃ I, Adapted P I ∧ ∃ f : X ⟶ I, Mono f ∧ QuasiIso f := by
  obtain ⟨Y, ⟨e⟩⟩ := lift_complex J X hx
  obtain ⟨r⟩ := CochainComplex.exists_functorial_quasiIso_isKInjective B
  have := r.kInjective Y
  let g := (J.mapHomologicalComplex (.up ℤ)).map (r.unit.app Y)
  have hg : Mono g := by
    apply HomologicalComplex.mono_of_mono_f
    intro i
    have := r.mono_f Y i
    exact J.map_mono ((r.unit.app Y).f i)
  have := r.quasiIso Y
  have hq : QuasiIso g := by unfold g; infer_instance
  exact ⟨_, adapted_image J h (r.functor.obj Y), e.inv ≫ g, inferInstance, inferInstance⟩

end MathlibExt.AlgebraicGeometry.IndSheafResolutions
