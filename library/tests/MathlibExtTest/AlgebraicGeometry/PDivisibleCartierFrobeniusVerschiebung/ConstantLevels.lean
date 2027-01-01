/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import MathlibExt.AlgebraicGeometry.ConstantGroupScheme
public import MathlibExt.AlgebraicGeometry.PDivisibleGroupSchemes

/-!
# Finite constant schemes used for the étale tower test

Over `𝔽_2`, the constant scheme on a finite label set is finite étale of rank equal to the
number of labels. A map of finite label sets induces a finite étale morphism; an injection
induces a closed immersion and a surjection is surjective on scheme points.
-/

@[expose] public noncomputable section

namespace CartierFVTest

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CartesianMonoidalCategory MonoidalCategory
open scoped CategoryTheory.MonObj

/-- The field of two elements. -/
abbrev k := ZMod 2
/-- The spectrum of the field of two elements. -/
abbrev base := Spec (CommRingCat.of k)
/-- The constant scheme whose components are labeled by `A`. -/
abbrev level (A : Type) := Scheme.constant base A
/-- A scheme-valued point gives a locally constant component label. -/
abbrev points {A : Type} {T : Over base} := Scheme.constantHomEquiv base A T

/-- Relabel the components of a constant scheme. -/
def reindex {A B : Type} (f : A → B) : level A ⟶ level B :=
  points.symm ((Scheme.constantIndex base A).map f)

/-- Relabeling a scheme-valued point composes its label with the given function. -/
theorem label_comp {A B : Type} {T : Over base} (g : T ⟶ level A) (f : A → B) (x : T.left) :
    points (g ≫ reindex f) x = f (points g x) :=
  congrArg (fun a : LocallyConstant (level A).left B => a (g.left x))
    ((points (A := B) (T := level A)).apply_symm_apply ((Scheme.constantIndex base A).map f))

/-- Points of a constant scheme are determined by their labels. -/
theorem label_ext {A : Type} {T : Over base} {g h : T ⟶ level A}
    (w : ∀ x : T.left, points g x = points h x) : g = h := points.injective (LocallyConstant.ext w)

/-- Index functions identify the group law on scheme-valued points. -/
def labels {A : Type} [Group A] (T : Over base) : (T ⟶ level A) ≃* LocallyConstant T.left A :=
  { points with map_mul' := Scheme.constantHomEquiv_mul }

/-- An abelian group of labels gives a commutative group scheme. -/
instance commLevel (A : Type) [CommGroup A] : IsCommMonObj (level A) :=
  (isCommMonObj_iff_isMulCommutative _).mpr fun T => ⟨⟨fun g h => (labels T).injective
    (by simp [mul_comm])⟩⟩

private theorem isMonHom_of_points {M N : Over base} [MonObj M] [MonObj N] (f : M ⟶ N)
    (ho : (1 : 𝟙_ (Over base) ⟶ M) ≫ f = 1)
    (hm : ∀ (T : Over base) (g h : T ⟶ M), (g * h) ≫ f = (g ≫ f) * (h ≫ f)) : IsMonHom f where
  one_hom := by simpa [CategoryTheory.Hom.one_def] using ho
  mul_hom := by
    have h := hm _ (fst M M) (snd M M)
    simpa [CategoryTheory.Hom.mul_def, ← tensorHom_fst, ← tensorHom_snd] using h

/-- A group homomorphism on labels induces a group-scheme morphism. -/
theorem reindex_group {A B : Type} [Group A] [Group B] (f : A →* B) : IsMonHom (reindex f) := by
  apply isMonHom_of_points
  · apply label_ext
    intro x
    rw [label_comp]
    change f (labels _ 1 x) = labels _ 1 x
    simp
  · intro T g h
    apply label_ext
    intro x
    rw [label_comp]
    change f (labels T (g * h) x) = labels T ((g ≫ reindex f) * (h ≫ reindex f)) x
    simp only [map_mul, LocallyConstant.coe_mul, Pi.mul_apply]
    exact congrArg₂ (· * ·) (label_comp g f x).symm (label_comp h f x).symm

/-- Maps between finite constant schemes are finite. -/
theorem constant_finite {A B : Type} [Finite A] [Finite B] (f : level A ⟶ level B) :
    IsFinite f.left := by
  have hf : IsFinite (f.left ≫ (level B).hom) := by rw [Over.w]; infer_instance
  exact IsFinite.of_comp f.left (level B).hom

/-- Maps between finite constant schemes are étale. -/
theorem constant_etale {A B : Type} [Finite A] [Finite B] (f : level A ⟶ level B) :
    Etale f.left := by
  have hf : Etale (f.left ≫ (level B).hom) := by rw [Over.w]; infer_instance
  exact Etale.of_comp f.left (level B).hom

/-- An injection of finite label sets gives a closed immersion. -/
theorem constant_closed {A B : Type} [Finite A] [Finite B] (f : A → B) (hf : Function.Injective f) :
    IsClosedImmersion (reindex f).left := by
  have hm : Mono (reindex f) := ⟨fun g h e => label_ext fun x => hf
    ((label_comp g f x).symm.trans ((congrArg (fun l => points l x) e).trans (label_comp h f x)))⟩
  exact (IsClosedImmersion.iff_isFinite_and_mono _).mpr
    ⟨constant_finite _, Over.mono_left_of_mono _⟩

/-- A surjection on labels is surjective on the underlying schemes. -/
theorem constant_surjective {A B : Type} (f : A → B) (hf : Function.Surjective f) :
    Function.Surjective (reindex f).left := by
  let s := Function.surjInv hf
  have h : reindex s ≫ reindex f = 𝟙 (level B) := label_ext fun x =>
    (label_comp (reindex s) f x).trans ((congrArg f (label_comp (𝟙 (level B)) s x)).trans
      (Function.rightInverse_surjInv hf _))
  intro x
  exact ⟨(reindex s).left x, congrArg (fun u : level B ⟶ level B => u.left x) h⟩

/-- The rank of a finite constant scheme is the number of its labels. -/
theorem constant_rank (A : Type) [Finite A] (s : base) : (level A).hom.finrank s = Nat.card A := by
  classical
  let _fintype : Fintype A := Fintype.ofFinite A
  have hf : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k (A → k)))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have hflat : Flat (Spec.map (CommRingCat.ofHom (algebraMap k (A → k)))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  change (Scheme.constant (Spec (.of k)) A).hom.finrank s = _
  rw [Scheme.constant_hom_eq k A, Scheme.Hom.finrank_comp_left_of_isIso]
  refine (Scheme.Hom.finrank_SpecMap_algebraMap k (A → k) s).trans ?_
  rw [Module.rankAtStalk_eq_finrank_of_free]
  exact (Module.finrank_fintype_fun_eq_card k).trans Nat.card_eq_fintype_card.symm

end CartierFVTest
