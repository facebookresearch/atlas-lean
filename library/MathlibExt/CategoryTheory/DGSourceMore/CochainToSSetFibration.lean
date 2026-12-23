/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGSourceMore.CochainToSSet
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import MathlibExt.AlgebraicTopology.Quasicategory.SpecialOuterHorn
import Mathlib.AlgebraicTopology.DoldKan.SplitSimplicialObject

/-!
# Surjections of cochain complexes and fibrations of simplicial sets

The functor `MathlibExt.DGSource.cochainToSSet` sends a cochain complex of modules to the simplicial
set given by its good truncation and the Dold–Kan correspondence. This file shows that it sends the
morphisms which are surjective in every degree to fibrations
(`MathlibExt.DGSource.fibrations_cochainToSSet`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

public section

open CategoryTheory Opposite Simplicial Limits HomotopicalAlgebra SSet SSet.modelCategoryQuillen

universe u

namespace MathlibExt.DGSource

private lemma hornCompat_faces {U : SSet.{u}} {n : ℕ} {i : Fin (n + 2)} (z : U _⦋n + 1⦌) :
    HornCompat (i := i) (fun j _ => U.δ j z) := by
  have h := (hornCompat_iff _).mpr (horn.IsCompatible.of_hom (Λ[n + 1, i].ι ≫ yonedaEquiv.symm z))
  convert h using 3 with j hj
  rw [horn.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]

private lemma exists_filler {X : SSet.{u}} [KanComplex X] {n : ℕ} {i : Fin (n + 2)}
    (x : ∀ j : Fin (n + 2), j ≠ i → X _⦋n⦌) (hx : HornCompat x) :
    ∃ z : X _⦋n + 1⦌, ∀ j hj, X.δ j z = x j hj := by
  have h : HornLift (terminal.from X) n i := by
    rw [hornLift_iff]
    have : Fibration (terminal.from X) := (isFibrant_iff X).mp inferInstance
    infer_instance
  have hs (m : ℕ) : Subsingleton ((⊤_ SSet.{u}) _⦋m⦌) := ⟨fun a b => by
    apply yonedaEquiv.symm.injective
    exact Subsingleton.elim _ _⟩
  obtain ⟨z, hz, -⟩ := h x (yonedaEquiv (terminal.from _)) hx (fun _ _ => Subsingleton.elim _ _)
  exact ⟨z, hz⟩

private lemma fibrations_of_hornLift {U V : SSet.{u}} (p : U ⟶ V) (h : ∀ n i, HornLift p n i) :
    fibrations _ p := by
  rw [fibrations_eq]
  intro _ _ _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  exact (hornLift_iff _ _ _).mp (h n i)

section module
variable {k : Type u} [CommRing k] {M N : SimplicialObject (ModuleCat.{u} k)}

/- The kernel of a map of simplicial modules, as a simplicial subset. -/
private def kerSubcomplex (φ : M ⟶ N) : SSet.Subcomplex.{u} (M ⋙ forget (ModuleCat.{u} k)) where
  obj n := {m | φ.app n m = 0}
  map {a b} θ m hm := by
    change φ.app b (M.map θ m) = 0
    rw [NatTrans.naturality_apply φ θ m, show φ.app a m = 0 from hm, map_zero]

private lemma kanComplex_kerSubcomplex (φ : M ⟶ N) : KanComplex (kerSubcomplex φ : SSet.{u}) :=
  letI (a : SimplexCategoryᵒᵖ) : AddGroup ((kerSubcomplex φ : SSet.{u}).obj a) :=
    inferInstanceAs (AddGroup (LinearMap.ker (φ.app a).hom))
  kanComplex_of_addGroup fun _ _ θ m m' => Subtype.ext (map_add (M.map θ).hom m.1 m'.1)

private lemma fibrations_of_simplicialModule (φ : M ⟶ N)
    (h : ∀ (n : ℕ) (z : N.obj (op ⦋n⦌)) (v : ⦋0⦌ ⟶ ⦋n⦌),
      (∃ y : M.obj (op ⦋0⦌), φ.app _ y = N.map v.op z) → ∃ y : M.obj (op ⦋n⦌), φ.app _ y = z) :
    fibrations SSet.{u} (Functor.whiskerRight φ (forget (ModuleCat.{u} k))) := by
  refine fibrations_of_hornLift _ fun n i x y hx hy => ?_
  let X : SSet.{u} := M ⋙ forget (ModuleCat.{u} k)
  let Y : SSet.{u} := N ⋙ forget (ModuleCat.{u} k)
  change ∀ j : Fin (n + 2), j ≠ i → M.obj (op ⦋n⦌) at x
  change N.obj (op ⦋n + 1⦌) at y
  have hy' : ∀ j hj, φ.app (op ⦋n⦌) (x j hj) = N.δ j y := hy
  obtain ⟨w, hw⟩ := exists_filler (X := X) x hx
  change M.obj (op ⦋n + 1⦌) at w
  have hw' : ∀ j hj, M.δ j w = x j hj := hw
  have hn (j : Fin (n + 2)) (m : M.obj (op ⦋n + 1⦌)) : φ.app _ (M.δ j m) = N.δ j (φ.app _ m) :=
    (NatTrans.naturality_apply φ (SimplexCategory.δ j).op m)
  have hz (j : Fin (n + 2)) (hj : j ≠ i) : N.δ j (y - φ.app _ w) = 0 := by
    rw [map_sub, ← hn, hw' j hj, hy' j hj, sub_self]
  obtain ⟨g, hg⟩ : ∃ g : M.obj (op ⦋n + 1⦌), φ.app _ g = y - φ.app _ w := by
    obtain ⟨j, hj⟩ := exists_ne i
    refine h _ _ (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 ≫ SimplexCategory.δ j) ⟨0, ?_⟩
    rw [map_zero, op_comp, N.map_comp, ConcreteCategory.comp_apply]
    refine ((congrArg _ (hz j hj)).trans (map_zero _)).symm
  let K : X.Subcomplex := kerSubcomplex φ
  have : KanComplex (K : SSet.{u}) := kanComplex_kerSubcomplex φ
  have hgK (j : Fin (n + 2)) (hj : j ≠ i) : φ.app _ (M.δ j g) = 0 := by rw [hn, hg, hz j hj]
  have hc : HornCompat (i := i) (fun j _ => X.δ j g) := hornCompat_faces (U := X) g
  obtain ⟨t, ht⟩ := exists_filler (X := (K : SSet.{u})) (i := i)
    (fun j hj => ⟨M.δ j g, hgK j hj⟩) (by
      obtain _ | n := n
      · trivial
      · exact fun j l hj hl hjl => Subtype.ext (hc j l hj hl hjl))
  let t' : M.obj (op ⦋n + 1⦌) := t.1
  have ht₁ (j hj) : M.δ j t' = M.δ j g := congrArg Subtype.val (ht j hj)
  have ht₂ : φ.app _ t' = 0 := t.2
  refine ⟨w + g - t', fun j hj => ?_, ?_⟩
  · change M.δ j (w + g - t') = x j hj
    rw [map_sub, map_add, ht₁ j hj, hw' j hj, add_sub_cancel_right]
  · change φ.app _ (w + g - t') = y
    rw [map_sub, map_add, ht₂, hg, sub_zero, add_sub_cancel]

open AlgebraicTopology.DoldKan SimplicialObject

private lemma hom_ext_of_len_eq_zero {a b : SimplexCategory} (h : b.len = 0) (f g : a ⟶ b) :
    f = g := by
  ext i
  have h₁ := (f.toOrderHom i).is_lt
  have h₂ := (g.toOrderHom i).is_lt
  exact (Nat.eq_zero_of_le_zero (by omega)).trans (Nat.eq_zero_of_le_zero (by omega)).symm

lemma Γ₀_obj_eq_sum (C : ChainComplex (ModuleCat.{u} k) ℕ) (Δ : SimplexCategoryᵒᵖ)
    (z : (Γ₀.obj C).obj Δ) : z = ∑ a : Splitting.IndexSet Δ,
      ((Γ₀.splitting C).cofan Δ).inj a ((Γ₀.splitting C).πSummand a z) := by
  have h := congrArg (fun f => f.hom z) ((Γ₀.splitting C).decomposition_id Δ)
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply] at h
  exact h

lemma Γ₀_ι_zero_bijective (C : ChainComplex (ModuleCat.{u} k) ℕ) :
    Function.Bijective ((Γ₀.splitting C).ι 0) := by
  constructor
  · intro a b h
    have e (c) : (Γ₀.splitting C).πSummand (Splitting.IndexSet.id (op ⦋0⦌))
        ((Γ₀.splitting C).ι 0 c) = c := by
      have := ConcreteCategory.congr_hom
        ((Γ₀.splitting C).cofan_inj_πSummand_eq_id (Splitting.IndexSet.id (op ⦋0⦌))) c
      rw [Splitting.cofan_inj_id] at this
      exact this
    rw [← e a, h, e b]
  · rw [← ModuleCat.epi_iff_surjective]
    constructor
    intro Z f g h
    apply (Γ₀.splitting C).hom_ext'
    intro A
    have e : A = Splitting.IndexSet.id _ := A.eqId_iff_len_le.mpr (Nat.zero_le _)
    rw [e, Splitting.cofan_inj_id]
    exact h

private lemma fibrations_Γ₀ {A B : ChainComplex (ModuleCat.{u} k) ℕ} (φ : A ⟶ B)
    (hφ : ∀ j, 0 < j → Function.Surjective (φ.f j)) :
    fibrations SSet.{u} (Functor.whiskerRight (Γ₀.map φ) (forget (ModuleCat.{u} k))) := by
  refine fibrations_of_simplicialModule _ fun n z v => ?_
  rintro ⟨y₀, hy₀⟩
  let c : ⦋n⦌ ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0
  have key (z : (Γ₀.obj B).obj (op ⦋n⦌)) :
      ∃ (w : (Γ₀.obj A).obj (op ⦋n⦌)) (y : (Γ₀.obj B).obj (op ⦋0⦌)),
        z = (Γ₀.map φ).app _ w + (Γ₀.obj B).map c.op y := by
    rw [Γ₀_obj_eq_sum B _ z]
    refine Finset.sum_induction _ (fun z =>
      ∃ (w : (Γ₀.obj A).obj (op ⦋n⦌)) (y : (Γ₀.obj B).obj (op ⦋0⦌)),
        z = (Γ₀.map φ).app _ w + (Γ₀.obj B).map c.op y) ?_ ⟨0, 0, by simp⟩ fun a _ => ?_
    · rintro _ _ ⟨w, y, rfl⟩ ⟨w', y', rfl⟩
      exact ⟨w + w', y + y', by rw [map_add, map_add]; abel⟩
    · generalize (Γ₀.splitting B).πSummand a z = b
      by_cases ha : 0 < a.1.unop.len
      · obtain ⟨b', rfl⟩ := hφ _ ha b
        refine ⟨((Γ₀.splitting A).cofan (op ⦋n⦌)).inj a b', 0, ?_⟩
        rw [map_zero, add_zero]
        exact (ConcreteCategory.congr_hom ((Γ₀.splitting A).ι_desc (op ⦋n⦌)
          (fun a => φ.f a.1.unop.len ≫ ((Γ₀.splitting B).cofan _).inj a) a) b').symm
      · refine ⟨0, (Γ₀.obj B).map (SimplexCategory.const ⦋0⦌ a.1.unop 0).op
          ((Γ₀.splitting B).ι _ b), ?_⟩
        rw [map_zero, zero_add, ← ConcreteCategory.comp_apply, ← (Γ₀.obj B).map_comp, ← op_comp,
          Splitting.cofan_inj_eq, ConcreteCategory.comp_apply,
          hom_ext_of_len_eq_zero (Nat.eq_zero_of_not_pos ha) (c ≫ _) a.e]
        rfl
  obtain ⟨w, y, rfl⟩ := key z
  have hvc : v ≫ c = 𝟙 _ := Subsingleton.elim _ _
  have e : (Γ₀.obj B).map v.op ((Γ₀.obj B).map c.op y) = y := by
    rw [← ConcreteCategory.comp_apply, ← (Γ₀.obj B).map_comp, ← op_comp, hvc, op_id,
      (Γ₀.obj B).map_id]; rfl
  rw [map_add, e, ← NatTrans.naturality_apply] at hy₀
  refine ⟨w + (Γ₀.obj A).map c.op (y₀ - (Γ₀.obj A).map v.op w), ?_⟩
  rw [map_add, NatTrans.naturality_apply, map_sub, hy₀, add_sub_cancel_left]

open ComplexShape HomologicalComplex

lemma isIso_truncLE'ToX (L : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℕ) (hn : 0 < n) :
    IsIso (L.truncLE'ToX n) := by
  rw [CochainComplex.truncLE'ToX_def]
  have := L.isIso_truncLE'ToRestriction embeddingDownNat n (by
    rw [boundaryLE_embeddingDownNat_iff]; omega)
  infer_instance

lemma cochainToSSet_eq : cochainToSSet k = embeddingDownNat.truncLE'Functor (ModuleCat.{u} k) ⋙
    Idempotents.DoldKan.Γ ⋙ (Functor.whiskeringRight _ _ _).obj (forget (ModuleCat.{u} k)) :=
  Functor.hext (cochainToSSet_obj k) fun K L f => by rw [cochainToSSet_map]; exact cast_heq _ _

/- The map of simplicial sets induced by a morphism of cochain complexes which is surjective in
every degree is a fibration. -/
theorem fibrations_cochainToSSet {K L : CochainComplex (ModuleCat.{u} k) ℤ} (p : K ⟶ L)
    (hp : ∀ n, Function.Surjective (p.f n)) : fibrations SSet.{u} ((cochainToSSet k).map p) := by
  rw [cochainToSSet_eq]
  change fibrations SSet.{u} (Functor.whiskerRight (Γ₀.map (truncLE'Map p embeddingDownNat))
    (forget (ModuleCat.{u} k)))
  refine fibrations_Γ₀ _ fun j hj => ?_
  have := isIso_truncLE'ToX K j hj
  have := isIso_truncLE'ToX L j hj
  intro y
  obtain ⟨x, hx⟩ := hp _ (L.truncLE'ToX j y)
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (K.truncLE'ToX j)).mp inferInstance x
  refine ⟨x, (ModuleCat.mono_iff_injective (L.truncLE'ToX j)).mp inferInstance ?_⟩
  rw [← hx, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    CochainComplex.truncLE'Map_f_truncLE'ToX]

end module

end MathlibExt.DGSource
