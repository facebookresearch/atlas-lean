/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.AffineCovers
public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Countable products of epimorphisms of pro-étale sheaves

A countable product of epimorphisms of abelian sheaves on the pro-étale site is an epimorphism, and
a sequence of affine covers has an affine limit, which is again a cover.
-/

set_option backward.isDefEq.respectTransparency.types false

@[expose] public section

universe u

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

theorem surjective_comp {U V W : X.ProEt} (f : U ⟶ V) (g : V ⟶ W)
    (hf : Function.Surjective ((toScheme X).map f))
      (hg : Function.Surjective ((toScheme X).map g)) :
    Function.Surjective ((toScheme X).map (f ≫ g)) := by
  rw [Functor.map_comp, Scheme.Hom.comp_base]
  exact hg.comp hf

-- The limit of a sequence of surjective morphisms of affine objects, as a cover of each of its
-- terms.
theorem exists_limit_of_sequence (T : ℕ → X.ProEt) (hT : ∀ n, IsAffine (T n).left)
    (g : ∀ n, T (n + 1) ⟶ T n) (hg : ∀ n, Function.Surjective ((toScheme X).map (g n))) :
    ∃ (L : X.ProEt) (p : ∀ n, L ⟶ T n), IsAffine L.left ∧ (∀ n, IsCover (p n)) ∧
      ∀ n, p (n + 1) ≫ g n = p n := by
  let E : ℕᵒᵖ ⥤ X.ProEt := Functor.ofOpSequence g
  let v : (ULift.{u} ℕ)ᵒᵖ ⥤ ℕᵒᵖ :=
    (Monotone.functor (f := fun n : ULift.{u} ℕ ↦ n.down) fun _ _ h ↦ h).op
  let tr : ∀ n k, T (n + k) ⟶ T n := fun n k ↦ E.map (homOfLE (Nat.le_add_right n k)).op
  have hE : ∀ (n k : ℕ), Function.Surjective ((toScheme X).map (tr n k)) := by
    intro n k
    induction k with
    | zero =>
      have h1 : tr n 0 = 𝟙 _ := E.map_id _
      rw [h1, CategoryTheory.Functor.map_id]
      exact Function.surjective_id
    | succ k ih =>
      have h1 : tr n (k + 1) = g (n + k) ≫ tr n k := by
        rw [← Functor.ofOpSequence_map_homOfLE_succ g (n + k)]
        exact E.map_comp (homOfLE (Nat.le_add_right (n + k) 1)).op
          (homOfLE (Nat.le_add_right n k)).op
      rw [h1]
      exact surjective_comp _ _ (hg (n + k)) ih
  have hD : ∀ i, IsAffine ((v ⋙ E).obj i).left := fun i ↦ hT i.unop.down
  have hs : ∀ ⦃i j : (ULift.{u} ℕ)ᵒᵖ⦄ (f : i ⟶ j),
      Function.Surjective ((toScheme X).map ((v ⋙ E).map f)) := by
    rintro ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ f
    have h0 : (⟨j⟩ : ULift.{u} ℕ) ≤ ⟨i⟩ := leOfHom f.unop
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ i from h0)
    exact hE j k
  obtain ⟨c, ⟨hc⟩, -, hc'⟩ := exists_isLimit (v ⋙ E) hD
  let p : ∀ n, c.pt ⟶ T n := fun n ↦ c.π.app (op ⟨n⟩)
  refine ⟨c.pt, p, hc', fun n ↦ isCover_of_surjective _ (hT n) hc'
    (surjective_π _ hD hc hs _), fun n ↦ ?_⟩
  have h0 : (⟨n⟩ : ULift.{u} ℕ) ≤ ⟨n + 1⟩ := Nat.le_succ n
  have h1 : p (n + 1) ≫ E.map (homOfLE (Nat.le_add_right n 1)).op = p n := c.w (homOfLE h0).op
  rwa [Functor.ofOpSequence_map_homOfLE_succ] at h1

-- A countable product of epimorphisms of abelian sheaves on the pro-étale site is an epimorphism.
theorem epi_piMap (X : Scheme.{u}) ⦃F G : ℕ → Sheaf (ProEt.topology X) Ab.{u + 1}⦄
    (f : ∀ j, F j ⟶ G j) (hf : ∀ j, Epi (f j)) : Epi (Limits.Pi.map f) := by
  refine epi_of_forall_affine _ fun V hV σ ↦ ?_
  let L := freeSheaf.{u + 1} (ProEt.topology X)
  -- one step: a cover on which the `j`-th component lifts
  have step : ∀ (j : ℕ) (W : X.ProEt) (_ : IsAffine W.left) (a : W ⟶ V),
      ∃ (W' : X.ProEt) (t : W' ⟶ W) (l : L.obj W' ⟶ F j), IsAffine W'.left ∧
        Function.Surjective ((toScheme X).map t) ∧
          l ≫ f j = L.map (t ≫ a) ≫ σ ≫ Limits.Pi.π G j := by
    intro j W hW a
    let s := freeSheafHomEquiv.{u + 1} _ W (G j) (L.map a ≫ σ ≫ Limits.Pi.π G j)
    have h1 : Presheaf.IsLocallySurjective (ProEt.topology X) (f j).hom :=
      (Sheaf.isLocallySurjective_iff_epi' _ (f j)).2 (hf j)
    obtain ⟨W', t, hW', -, ht, n, T', hT', rfl, h⟩ := exists_affine_cover hW
      (Presheaf.imageSieve (f j).hom s) (Presheaf.imageSieve_mem _ _ _)
    have h2 : ∀ i, ∃ r : (F j).obj.obj (op (T' i)), (f j).hom.app _ r =
        (G j).obj.map (sigmaι T' i ≫ t).op s := fun i ↦ by
      have h3 := h i
      rw [eqToHom_refl, Category.id_comp] at h3
      exact h3
    choose r hr using h2
    obtain ⟨r', hr'⟩ := (bijective_sections_sigmaObj T' hT' (F j)).2 r
    have h4 : (f j).hom.app _ r' = (G j).obj.map t.op s := by
      refine (bijective_sections_sigmaObj T' hT' (G j)).1 (funext fun i ↦ ?_)
      change (G j).obj.map (sigmaι T' i).op _ = (G j).obj.map (sigmaι T' i).op _
      have h5 := ConcreteCategory.congr_hom ((f j).hom.naturality (sigmaι T' i).op) r'
      refine h5.symm.trans ?_
      have h6 : (F j).obj.map (sigmaι T' i).op r' = r i := congrFun hr' i
      refine (congrArg ((f j).hom.app _) h6).trans ((hr i).trans ?_)
      rw [op_comp, Functor.map_comp]
      rfl
    refine ⟨_, t, (freeSheafHomEquiv.{u + 1} _ _ (F j)).symm r', hW', ht, ?_⟩
    apply (freeSheafHomEquiv.{u + 1} _ _ (G j)).injective
    rw [freeSheafHomEquiv_apply_comp, Equiv.apply_symm_apply, h4, Functor.map_comp, Category.assoc,
      freeSheafHomEquiv_naturality]
  choose W' t l hW' ht hl using step
  let P : ℕ → {p : (W : X.ProEt) × (W ⟶ V) // IsAffine p.1.left} := fun n ↦ Nat.rec
    ⟨⟨V, 𝟙 V⟩, hV⟩ (fun j p ↦ ⟨⟨W' j p.1.1 p.2 p.1.2, t j p.1.1 p.2 p.1.2 ≫ p.1.2⟩, hW' _ _ _ _⟩) n
  let T : ℕ → X.ProEt := fun n ↦ (P n).1.1
  let a : ∀ n, T n ⟶ V := fun n ↦ (P n).1.2
  let g : ∀ n, T (n + 1) ⟶ T n := fun n ↦ t n (P n).1.1 (P n).2 (P n).1.2
  have ha : ∀ n, g n ≫ a n = a (n + 1) := fun n ↦ rfl
  let m : ∀ n, L.obj (T (n + 1)) ⟶ F n := fun n ↦ l n (P n).1.1 (P n).2 (P n).1.2
  have hm : ∀ n, m n ≫ f n = L.map (a (n + 1)) ≫ σ ≫ Limits.Pi.π G n := fun n ↦ hl _ _ _ _
  obtain ⟨M, p, hM, hp, hpg⟩ := exists_limit_of_sequence T (fun n ↦ (P n).2) g fun n ↦ ht _ _ _ _
  have hpa : ∀ n, p n ≫ a n = p 0 := by
    intro n
    induction n with
    | zero => exact Category.comp_id _
    | succ n ih => rw [← ha, ← Category.assoc, hpg, ih]
  refine ⟨M, p 0, Limits.Pi.lift fun n ↦ L.map (p (n + 1)) ≫ m n, hp 0, ?_⟩
  refine Limits.Pi.hom_ext _ _ fun n ↦ ?_
  have h1 : Limits.Pi.map f ≫ Limits.Pi.π G n = Limits.Pi.π F n ≫ f n := by simp
  have h2 : Limits.Pi.lift (fun n ↦ L.map (p (n + 1)) ≫ m n) ≫ Limits.Pi.π F n =
      L.map (p (n + 1)) ≫ m n := by simp
  have h3 : L.map (p (n + 1)) ≫ L.map (a (n + 1)) = L.map (p 0) := by
    rw [← L.map_comp, hpa]
  have h4 : (L.map (p (n + 1)) ≫ m n) ≫ f n = L.map (p 0) ≫ σ ≫ Limits.Pi.π G n := by
    rw [Category.assoc, hm, ← h3, Category.assoc]
  refine (Category.assoc _ _ _).trans (h4.symm.trans ?_)
  rw [Category.assoc (Limits.Pi.lift _), h1, ← Category.assoc _ _ (f n), h2]

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
