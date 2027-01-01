/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.HilbertAffineWindow
import MathlibExt.AlgebraicGeometry.ClosedImmersionIsIso

/-!
# Comparing finite families in an affine chart

A morphism compatible with both structure maps identifies a family with
the pullback, since a containment between finite flat families of the same
length is equality. On an affine chart one can therefore compare maps into
the Hilbert scheme using just a homomorphism of the two algebras.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {X S T : Over (Spec (.of k))} {n : ℕ}

/-- A compatible map of total spaces suffices for equality of classifying
maps after base change. The induced map to the pullback is an isomorphism
by `isIso_of_isClosedImmersion_of_finrank_comp_eq`. -/
lemma HilbertPointsModel.classify_of_factor (M : HilbertPointsModel X n)
    (F : PointSubscheme X S n) (G : PointSubscheme X T n) (g : S ⟶ T) (a : F.Z ⟶ G.Z)
    (hp : a ≫ G.projection = F.projection ≫ g.left) (ha : a ≫ G.ambient = F.ambient) :
    M.classify F = g ≫ M.classify G := by
  obtain ⟨H, he⟩ := M.classify_surjective S (g ≫ M.classify G)
  obtain ⟨b, hb, hb'⟩ := (M.classify_eq_comp_iff H G g).mp he
  let l := hb.lift a F.projection hp
  have hl : l ≫ H.projection = F.projection := hb.lift_snd _ _ _
  have hl' : l ≫ H.ambient = F.ambient := by
    rw [← hb', ← Category.assoc, show l ≫ b = a from hb.lift_fst _ _ _, ha]
  have hi : l ≫ H.i = F.i := by
    apply (Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk prod.fst prod.snd)
      (prodIsProd X S)).hom_ext
    · rw [Category.assoc]
      exact hl'
    · rw [Category.assoc]
      exact hl
  have : IsClosedImmersion (l ≫ H.i) := by rw [hi]; infer_instance
  have : IsClosedImmersion l := IsClosedImmersion.of_comp _ H.i
  have : IsIso l := isIso_of_isClosedImmersion_of_finrank_comp_eq l H.projection F.projection hl
    (fun s ↦ (F.length s).trans (H.length s).symm)
  rw [← he, ← Category.id_comp (M.classify H)]
  apply (M.classify_eq_comp_iff _ _ _).mpr
  exact ⟨l, IsPullback.of_horiz_isIso ⟨by rw [hl, Over.id_left, Category.comp_id]⟩, hl'⟩

variable {A R R' B B' : Type u} [CommRing A] [Algebra k A]
    [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    [CommRing B] [Algebra k B] [Algebra R B] [CommRing B'] [Algebra k B'] [Algebra R' B']

/-- Apply `AlgebraicGeometry.algSpec` to an unbundled map of test algebras. -/
abbrev testMap (r : R →ₐ[k] R') : testSpec k R' ⟶ testSpec k R :=
  (algSpec (.of k)).map (CommAlgCat.ofHom r).op

/-- A map to the Hilbert representative classifies the spectrum of `B`
in the chart `j`, with the given restriction of ambient functions and
the given algebra structure over the test ring. -/
def Realizes (M : HilbertPointsModel X n) (j : Spec (.of A) ⟶ X.left)
    (f : testSpec k R ⟶ M.H) (a : A →ₐ[k] B) : Prop :=
  ∃ (F : PointSubscheme X (testSpec k R) n) (e : Spec (.of B) ≅ F.Z),
    M.classify F = f ∧ e.hom ≫ F.projection = Spec.algebraMap R B ∧
      e.hom ≫ F.ambient = Spec.map (CommRingCat.ofHom a.toRingHom) ≫ j

variable {M : HilbertPointsModel X n} {j : Spec (.of A) ⟶ X.left}
  {f : testSpec k R ⟶ M.H} {f' : testSpec k R' ⟶ M.H} {a : A →ₐ[k] B} {a' : A →ₐ[k] B'}

/-- A compatible map of the algebras gives equality after base change,
by `HilbertPointsModel.classify_of_factor`. -/
lemma Realizes.comp_eq (h : Realizes M j f a) (h' : Realizes M j f' a') (r : R →ₐ[k] R')
    (g : B →+* B') (hr : ∀ c, g (algebraMap R B c) = algebraMap R' B' (r c))
    (ha : ∀ x, g (a x) = a' x) : testMap r ≫ f = f' := by
  obtain ⟨F, e, rfl, hp, hF⟩ := h
  obtain ⟨G, d, rfl, hq, hG⟩ := h'
  symm
  apply M.classify_of_factor G F _ (d.inv ≫ Spec.map (CommRingCat.ofHom g) ≫ e.hom)
  · apply (cancel_epi d.hom).mp
    rw [← Category.assoc d.hom, Iso.hom_inv_id_assoc, Category.assoc, hp,
      ← Category.assoc d.hom, hq]
    change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) =
      Spec.map (CommRingCat.ofHom (algebraMap R' B')) ≫ Spec.map (CommRingCat.ofHom r.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun t ↦ Spec.map (CommRingCat.ofHom t)) (RingHom.ext hr)
  · apply (cancel_epi d.hom).mp
    rw [← Category.assoc d.hom, Iso.hom_inv_id_assoc, Category.assoc, hF, hG,
      ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    exact congrArg (fun t ↦ Spec.map (CommRingCat.ofHom t) ≫ j) (RingHom.ext ha)

/-- Suppose two affine families on an open chart have compatible scalar
towers over their test algebras. If their classifying maps agree after
base change, there is an algebra map respecting both the test map and
the restriction of ambient functions, by `Scheme.Spec.map_preimage`. -/
lemma Realizes.exists_map [IsOpenImmersion j] [IsScalarTower k R B] [IsScalarTower k R' B']
    (h : Realizes M j f a) (h' : Realizes M j f' a') (r : R →ₐ[k] R') (he : testMap r ≫ f = f') :
    ∃ g : B →ₐ[k] B', (∀ c, g (algebraMap R B c) = algebraMap R' B' (r c)) ∧ g.comp a = a' := by
  obtain ⟨F, e, rfl, hp, hF⟩ := h
  obtain ⟨G, d, rfl, hq, hG⟩ := h'
  obtain ⟨u, hu, hv⟩ := (M.classify_eq_comp_iff G F (testMap r)).mp he.symm
  let g := (Scheme.Spec.preimage (d.hom ≫ u ≫ e.inv)).unop
  have hg : Spec.map g = d.hom ≫ u ≫ e.inv := Scheme.Spec.map_preimage _
  have h0 : CommRingCat.ofHom (algebraMap R B) ≫ g =
      CommRingCat.ofHom r.toRingHom ≫ CommRingCat.ofHom (algebraMap R' B') := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, hg]
    change _ ≫ Spec.algebraMap R B = Spec.algebraMap R' B' ≫ (testMap r).left
    rw [← hp, ← hq, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hu.w,
      Category.assoc d.hom G.projection]
  have hr (c : R) : g.hom (algebraMap R B c) = algebraMap R' B' (r c) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h0) c
  let l : B →ₐ[k] B' :=
    { g.hom with
      commutes' := fun c ↦ by
        change g.hom (algebraMap k B c) = _
        rw [IsScalarTower.algebraMap_apply k R B, hr, AlgHom.commutes,
          ← IsScalarTower.algebraMap_apply k R' B'] }
  have h1 : CommRingCat.ofHom a.toRingHom ≫ g = CommRingCat.ofHom a'.toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono j).mp
    rw [Spec.map_comp, hg, Category.assoc, ← hF, ← hG, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, hv]
  exact ⟨l, hr, AlgHom.ext fun z ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h1) z⟩

/-- Composition of homomorphisms of test algebras reverses on spectra,
by `Functor.map_comp` for `algSpec`. -/
lemma testMap_comp {R'' : Type u} [CommRing R''] [Algebra k R'']
    (r : R →ₐ[k] R') (s : R' →ₐ[k] R'') : testMap (s.comp r) = testMap s ≫ testMap r :=
  (algSpec (.of k)).map_comp (CommAlgCat.ofHom s).op (CommAlgCat.ofHom r).op

/-- The identity algebra map induces the identity on the affine test,
by `Functor.map_id` for `algSpec`. -/
lemma testMap_id : testMap (AlgHom.id k R) = 𝟙 (testSpec k R) :=
  (algSpec (.of k)).map_id (Opposite.op (CommAlgCat.of k R))

end MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes
