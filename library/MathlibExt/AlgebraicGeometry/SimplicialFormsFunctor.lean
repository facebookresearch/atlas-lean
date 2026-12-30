/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
public import MathlibExt.LinearAlgebra.ExteriorPowerSemilinear
public import MathlibExt.RingTheory.Kaehler.RingSquare
import MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.CofibrantHomotopyInverse
import MathlibExt.AlgebraicTopology.SimplicialObject.IntervalHomotopy

/-!
# Differential forms as a functor on simplicial algebras

The `p`-forms `⋀ᵖ Ω[B⁄k]` are a functor of the commutative `k`-algebra `B`. The simplicial forms of
a de Rham model of a simplicial algebra are this functor applied in each degree, so the normalized
map of a map of models is the normalized map of the functor.

If two simplicial algebras both have sections of their functorial replacements, every weak
equivalence between them induces a quasi-isomorphism on normalized `p`-forms
(`quasiIso_normalizedForms`). A section of the augmentation of the replacement is a weak equivalence
with cofibrant target, so it has a right inverse up to a homotopy through algebra maps, which forms
preserve. Forms of the replacements are homotopy invariant by the de Rham system.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicTopology
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open scoped Simplicial KaehlerDifferential

namespace MathlibExt.AlgebraicGeometry.SimplicialFormsFunctor

variable {k : Type u} [CommRing k]

section Algebra

variable (k) (B : Type u) [CommRing B] [Algebra k B]

-- The form `b₀ db₁ ∧ ⋯ ∧ db_p`.
def gen (p : ℕ) (b : Fin (p + 1) → B) : ⋀[B]^p (Ω[B⁄k]) :=
  b 0 • exteriorPower.ιMulti B p (fun i => KaehlerDifferential.D k B (b i.succ))

variable {k B}

theorem linearMap_ext_gen {V : Type*} [AddCommGroup V] [Module k V] {p : ℕ}
    {f g : ⋀[B]^p (Ω[B⁄k]) →ₗ[k] V} (h : ∀ b, f (gen k B p b) = g (gen k B p b)) : f = g := by
  have key : ∀ (x : ⋀[B]^p (Ω[B⁄k])) (c : B), f (c • x) = g (c • x) := by
    intro x
    have hx : x ∈ Submodule.span B (exteriorPower.ιMulti B p ''
        {a | Set.range a ⊆ Set.range (KaehlerDifferential.D k B)}) := by
      rw [exteriorPower.ιMulti_span_of_span]
      · exact Submodule.mem_top
      · exact KaehlerDifferential.span_range_derivation k B
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      intro c
      choose b hb using fun i => ha ⟨i, rfl⟩
      have := h (Fin.cons c b)
      simpa [gen, hb] using this
    | zero => intro c; rw [smul_zero, map_zero, map_zero]
    | add y z _ _ hy hz => intro c; rw [smul_add, map_add, map_add, hy, hz]
    | smul r y _ hy => intro c; rw [smul_smul, hy]
  ext x
  simpa using key x 1

variable {C : Type u} [CommRing C] [Algebra k C]

-- Pushforward of forms along an algebra map.
def formsMap (p : ℕ) (f : B →ₐ[k] C) : ⋀[B]^p (Ω[B⁄k]) →ₗ[k] ⋀[C]^p (Ω[C⁄k]) where
  toFun := ExteriorAlgebra.powMapₛₗ p f.toRingHom
    (KaehlerDifferential.mapOfRingSquare k k B C (RingHom.id k) f.toRingHom
      (by ext x; exact f.commutes x))
  map_add' x y := map_add _ x y
  map_smul' r x := by
    have h₁ : r • x = algebraMap k B r • x := (IsScalarTower.algebraMap_smul B r x).symm
    rw [h₁, map_smulₛₗ]
    have h₂ : f.toRingHom (algebraMap k B r) = algebraMap k C r := f.commutes r
    rw [h₂, IsScalarTower.algebraMap_smul, RingHom.id_apply]

theorem formsMap_smul (p : ℕ) (f : B →ₐ[k] C) (b : B) (x : ⋀[B]^p (Ω[B⁄k])) :
    formsMap p f (b • x) = f b • formsMap p f x :=
  map_smulₛₗ (ExteriorAlgebra.powMapₛₗ p f.toRingHom _) b x

theorem formsMap_gen (p : ℕ) (f : B →ₐ[k] C) (b : Fin (p + 1) → B) :
    formsMap p f (gen k B p b) = gen k C p (fun i => f (b i)) := by
  rw [gen, formsMap_smul]
  change f (b 0) • ExteriorAlgebra.powMapₛₗ p f.toRingHom _ _ = _
  rw [ExteriorAlgebra.powMapₛₗ_ιMulti]
  simp only [KaehlerDifferential.mapOfRingSquare_D]
  rfl

theorem formsMap_id (p : ℕ) : formsMap p (AlgHom.id k B) = LinearMap.id :=
  linearMap_ext_gen fun b => by rw [formsMap_gen]; rfl

theorem formsMap_comp {D : Type u} [CommRing D] [Algebra k D] (p : ℕ) (f : B →ₐ[k] C)
    (g : C →ₐ[k] D) : formsMap p (g.comp f) = (formsMap p g).comp (formsMap p f) :=
  linearMap_ext_gen fun b => by
    rw [formsMap_gen, LinearMap.comp_apply, formsMap_gen, formsMap_gen]
    rfl

end Algebra

variable (k) in
-- The functor of `p`-forms on commutative algebras.
def formsFunctor (p : ℕ) : CommAlgCat.{u} k ⥤ ModuleCat.{u} k where
  obj B := ModuleCat.of k (⋀[B]^p (Ω[B⁄k]))
  map f := ModuleCat.ofHom (formsMap p f.hom)
  map_id B := by rw [CommAlgCat.hom_id, formsMap_id]; rfl
  map_comp f g := by rw [CommAlgCat.hom_comp, formsMap_comp]; rfl

-- The forms of a de Rham model are the forms of the underlying simplicial algebra.
def modelIso {A : SAlg k} (M : SimplicialDRModel A) (p : ℕ) :
    M.forms p ≅ A ⋙ formsFunctor k p :=
  NatIso.ofComponents (fun n => M.termIso p n) fun {n m} f => by
    rw [← cancel_epi (M.termIso p n).inv, Iso.inv_hom_id_assoc]
    apply ModuleCat.hom_ext
    apply linearMap_ext_gen
    intro b
    refine (M.map_generator p n m f b).trans ?_
    exact (formsMap_gen p (A.map f).hom b).symm

private theorem modelIso_naturality {A B : SAlg k} {M : SimplicialDRModel A}
    {N : SimplicialDRModel B} {f : A ⟶ B} (g : SimplicialDRMap M N f) (p : ℕ) :
    g.map p ≫ (modelIso N p).hom =
      (modelIso M p).hom ≫ Functor.whiskerRight f (formsFunctor k p) := by
  ext1 n
  change (g.map p).app n ≫ (N.termIso p n).hom =
    (M.termIso p n).hom ≫ (formsFunctor k p).map (f.app n)
  rw [← cancel_epi (M.termIso p n).inv, Iso.inv_hom_id_assoc]
  apply ModuleCat.hom_ext
  apply linearMap_ext_gen
  intro b
  exact (g.generator p n b).trans (formsMap_gen p (f.app n).hom b).symm

-- The normalized complex of forms of a simplicial algebra.
def normalizedFormsFunctor (k : Type u) [CommRing k] (p : ℕ) :
    SAlg k ⥤ ChainComplex (ModuleCat.{u} k) ℕ :=
  (SimplicialObject.whiskering _ _).obj (formsFunctor k p) ⋙ normalizedMooreComplex _

/-- A homotopy through algebra maps, in the form which functors applied in each degree preserve. -/
private def intervalHomotopy {A B : SAlg k} {f g : A ⟶ B} (H : MappingPath.Homotopy f g) :
    SimplicialObject.IntervalHomotopy f g where
  map n τ := H.app (op n) (SSet.stdSimplex.objEquiv.symm τ)
  naturality θ τ := H.naturality θ.op (SSet.stdSimplex.objEquiv.symm τ)
  map_zero n := H.zero (op n)
  map_one n := H.one (op n)

private theorem algebraWeakEquivalence_id (A : SAlg k) : AlgebraWeakEquivalence (𝟙 A) := by
  unfold AlgebraWeakEquivalence WeakEquivalence
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact IsWeakHomotopyEquivalence.ofEquiv (.refl _)

/-- Forms invert the augmentation of a cofibrant replacement which has a section. -/
private theorem quasiIso_normalizedForms_of_section {Q C : SAlg k} (q : Q ⟶ C) (s : C ⟶ Q)
    (hs : s ≫ q = 𝟙 C) (hq : AlgebraWeakEquivalence q) (hQ : IsAlgebraCofibrant Q) (p : ℕ) :
    QuasiIso ((normalizedFormsFunctor k p).map q) := by
  have hs' : AlgebraWeakEquivalence s :=
    (alg_comp_weak_iff q hq).1 (hs ▸ algebraWeakEquivalence_id C)
  obtain ⟨r, -, ⟨H⟩⟩ := MappingPath.right_inverse_up_to_homotopy s hs' hQ
  let G := normalizedFormsFunctor k p
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  -- on homology, `s` followed by `q` and `r` followed by `s` are the identity
  have h₁ : HomologicalComplex.homologyMap (G.map s) n ≫
      HomologicalComplex.homologyMap (G.map q) n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, ← G.map_comp, hs, G.map_id,
      HomologicalComplex.homologyMap_id]
  have h₂ : HomologicalComplex.homologyMap (G.map r) n ≫
      HomologicalComplex.homologyMap (G.map s) n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, ← G.map_comp, ← HomologicalComplex.homologyMap_id,
      ← G.map_id]
    exact ((intervalHomotopy H).whiskerRight
      (formsFunctor k p)).toHomotopy.normalized_homologyMap_eq n
  have h₃ : HomologicalComplex.homologyMap (G.map r) n =
      HomologicalComplex.homologyMap (G.map q) n := by
    rw [← Category.comp_id (HomologicalComplex.homologyMap (G.map r) n), ← h₁, reassoc_of% h₂]
  exact ⟨HomologicalComplex.homologyMap (G.map s) n, h₃ ▸ h₂, h₁⟩

theorem quasiIso_normalizedFormMap_iff {A B : SAlg k} {M : SimplicialDRModel A}
    {N : SimplicialDRModel B} {f : A ⟶ B} (g : SimplicialDRMap M N f) (p : ℕ) :
    QuasiIso (normalizedFormMap g p) ↔ QuasiIso ((normalizedFormsFunctor k p).map f) := by
  have h₁ : QuasiIso (normalizedFormMap g p) ↔
      QuasiIso ((normalizedMooreComplex (ModuleCat.{u} k)).map (g.map p)) :=
    HomologicalComplex.quasiIso_extendMap_iff _ _
  have h : (normalizedMooreComplex (ModuleCat.{u} k)).map (g.map p) ≫
      (normalizedMooreComplex (ModuleCat.{u} k)).map (modelIso N p).hom =
      (normalizedMooreComplex (ModuleCat.{u} k)).map (modelIso M p).hom ≫
        (normalizedFormsFunctor k p).map f := by
    rw [← Functor.map_comp, modelIso_naturality, Functor.map_comp]
    rfl
  rw [h₁, ← quasiIso_iff_comp_right _
    ((normalizedMooreComplex (ModuleCat.{u} k)).map (modelIso N p).hom), h]
  exact quasiIso_iff_comp_left _ _

private theorem quasiIso_map_of_heq
    {G G' H H' : MathlibExt.Algebra.Homology.GradedMixedCochainModels.GradedMixed k}
    (hG : G = G') (hH : H = H') {a : G ⟶ H} {b : G' ⟶ H'} (h : HEq a b) (w : ℤ)
    (ha : QuasiIso (a.map w)) : QuasiIso (b.map w) := by
  subst hG hH
  obtain rfl := eq_of_heq h
  exact ha

private theorem weightQuasiIso {Q : AlgebraReplacementFunctor k} (D : AffineDRSystem Q)
    {A B : SAlg k} (f : A ⟶ B) (hf : AlgebraWeakEquivalence f) (p : ℕ) :
    QuasiIso ((normalizedFormsFunctor k p).map (Q.functor.map f)) := by
  rw [← quasiIso_normalizedFormMap_iff (D.simplicial_map A B f)]
  have h₁ : QuasiIso ((D.map_model A B f).map.map (p : ℤ)) :=
    quasiIso_map_of_heq (D.object_eq A).symm (D.object_eq B).symm (D.map_eq A B f) (p : ℤ)
      (D.homotopy_invariant A B f hf p)
  have h₂ := (D.map_model A B f).weight_eq p
  have h₃ : QuasiIso (((D.model A).weightIso p).hom ≫
      (CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (p : ℤ)).map
        (normalizedFormMap (D.simplicial_map A B f) p)) := by
    rw [← h₂]
    infer_instance
  rw [quasiIso_iff_comp_left] at h₃
  exact (CochainComplex.quasiIso_shift_iff _ _).1 h₃

-- Forms invert every weak equivalence between algebras with sections of their replacements.
theorem quasiIso_normalizedForms {Q : AlgebraReplacementFunctor k} (D : AffineDRSystem Q)
    {A B : SAlg k} (f : A ⟶ B) (hf : AlgebraWeakEquivalence f)
    (s : A ⟶ Q.functor.obj A) (hs : s ≫ Q.augmentation.app A = 𝟙 A)
    (t : B ⟶ Q.functor.obj B) (ht : t ≫ Q.augmentation.app B = 𝟙 B) (p : ℕ) :
    QuasiIso ((normalizedFormsFunctor k p).map f) := by
  have h₁ := quasiIso_normalizedForms_of_section _ s hs (Q.trivialFibration A).2 (Q.cofibrant A) p
  have h₂ := quasiIso_normalizedForms_of_section _ t ht (Q.trivialFibration B).2 (Q.cofibrant B) p
  have h₃ := weightQuasiIso D f hf p
  have h : (normalizedFormsFunctor k p).map (Q.augmentation.app A) ≫
      (normalizedFormsFunctor k p).map f = (normalizedFormsFunctor k p).map (Q.functor.map f) ≫
        (normalizedFormsFunctor k p).map (Q.augmentation.app B) := by
    rw [← Functor.map_comp, ← Functor.map_comp, Q.augmentation.naturality]
    rfl
  have h₄ : QuasiIso ((normalizedFormsFunctor k p).map (Q.augmentation.app A) ≫
      (normalizedFormsFunctor k p).map f) := by
    rw [h]
    infer_instance
  exact quasiIso_of_comp_left ((normalizedFormsFunctor k p).map (Q.augmentation.app A)) _

end MathlibExt.AlgebraicGeometry.SimplicialFormsFunctor
