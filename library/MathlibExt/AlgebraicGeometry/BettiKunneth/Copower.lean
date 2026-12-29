/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BettiKunneth.CompactAcyclicity
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic

/-!
# Copowers of a rational sheaf

The copower `(cop Λ).obj A` is the coproduct of copies of `A` indexed by a type `Λ`. It has a
projection `copProj s` onto the summands indexed by each subset `s` of `Λ`. On a compact Hausdorff
space, every cohomology class with coefficients in a copower of a rational sheaf is supported on
finitely many summands (`exists_finset_ext_copProj`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BettiKunneth

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat Opposite CategoryTheory.Abelian
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes

section General

variable {C : Type*} [Category* C] (Λ : Type) [HasColimitsOfShape (Discrete Λ) C]

/-- The copower functor `A ↦ ∐_Λ A`. -/
def cop : C ⥤ C := Functor.const (Discrete Λ) ⋙ colim

/-- The inclusion of the `l`-th summand. -/
def copι (l : Λ) : 𝟭 C ⟶ cop Λ where
  app A := colimit.ι ((Functor.const (Discrete Λ)).obj A) ⟨l⟩
  naturality A B f := by
    simp [cop]

variable {Λ}

/-- Two morphisms out of a copower that agree on every summand are equal. -/
theorem cop_hom_ext {A B : C} {f g : (cop Λ).obj A ⟶ B}
    (h : ∀ l, (copι Λ l).app A ≫ f = (copι Λ l).app A ≫ g) : f = g :=
  colimit.hom_ext fun ⟨l⟩ => h l

/-- The morphism out of a copower given by a family of morphisms. -/
def copDesc {A B : C} (f : Λ → (A ⟶ B)) : (cop Λ).obj A ⟶ B :=
  colimit.desc ((Functor.const (Discrete Λ)).obj A)
    { pt := B
      ι := Discrete.natTrans fun l => f l.as }

/-- The morphism given by a family restricts to the member `f l` on the `l`-th summand. -/
theorem copι_copDesc {A B : C} (f : Λ → (A ⟶ B)) (l : Λ) :
    (copι Λ l).app A ≫ copDesc f = f l :=
  colimit.ι_desc _ _

variable [HasZeroMorphisms C]

open Classical in
/-- The projection of a copower onto the summands indexed by `s`. -/
def copProj (s : Set Λ) : cop Λ ⟶ (cop Λ : C ⥤ C) where
  app A := copDesc fun l => if l ∈ s then (copι Λ l).app A else 0
  naturality A B f := by
    apply cop_hom_ext
    intro l
    have h1 := (copι Λ l).naturality f
    rw [← Category.assoc, ← Category.assoc, copι_copDesc, ← h1]
    dsimp only [Functor.id_obj, Functor.id_map]
    rw [Category.assoc, copι_copDesc]
    split_ifs with h
    · exact h1
    · rw [comp_zero, zero_comp]

/-- The projection onto the summands indexed by `s` is the identity on them. -/
theorem copι_copProj_of_mem {s : Set Λ} {l : Λ} (h : l ∈ s) (A : C) :
    (copι Λ l).app A ≫ (copProj s).app A = (copι Λ l).app A := by
  dsimp only [copProj]
  rw [copι_copDesc, ite_eq_left h]

/-- The projection onto the summands indexed by `s` is zero on the other summands. -/
theorem copι_copProj_of_notMem {s : Set Λ} {l : Λ} (h : l ∉ s) (A : C) :
    (copι Λ l).app A ≫ (copProj s).app A = 0 := by
  dsimp only [copProj]
  rw [copι_copDesc, ite_eq_right h]

/-- The projection onto the summands indexed by `s`, followed by the one for a larger set, is the
projection for `s`. -/
theorem copProj_comp_copProj {s t : Set Λ} (h : s ⊆ t) (A : C) :
    (copProj s).app A ≫ (copProj t).app A = (copProj s).app A := by
  apply cop_hom_ext
  intro l
  rw [← Category.assoc]
  by_cases hl : l ∈ s
  · rw [copι_copProj_of_mem hl, copι_copProj_of_mem (h hl)]
  · rw [copι_copProj_of_notMem hl, zero_comp]

open Classical in
/-- The projection of a copower onto the `l`-th summand. -/
def copπ (l : Λ) (A : C) : (cop Λ).obj A ⟶ A := copDesc fun m => if m = l then 𝟙 A else 0

/-- The `l`-th inclusion followed by the `l`-th projection is the identity. -/
theorem copι_copπ_self (l : Λ) (A : C) : (copι Λ l).app A ≫ copπ l A = 𝟙 A := by
  dsimp only [copπ]
  rw [copι_copDesc, ite_eq_left rfl]

/-- The inclusion of another summand followed by the `l`-th projection is zero. -/
theorem copι_copπ_of_ne {l m : Λ} (h : m ≠ l) (A : C) : (copι Λ m).app A ≫ copπ l A = 0 := by
  dsimp only [copπ]
  rw [copι_copDesc, ite_eq_right h]

end General

section Preadditive

variable {C : Type*} [Category* C] [Preadditive C] {Λ : Type} [HasColimitsOfShape (Discrete Λ) C]

/-- The projection onto finitely many summands is the sum, over these summands, of the projection
onto the summand followed by its inclusion. -/
theorem copProj_eq_sum (s : Finset Λ) (A : C) :
    (copProj (s : Set Λ)).app A = ∑ l ∈ s, copπ l A ≫ (copι Λ l).app A := by
  classical
  apply cop_hom_ext
  intro m
  rw [Preadditive.comp_sum]
  simp_rw [← Category.assoc]
  by_cases hm : m ∈ s
  · rw [copι_copProj_of_mem (Finset.mem_coe.mpr hm), Finset.sum_eq_single_of_mem m hm,
      copι_copπ_self]
    · exact (Category.id_comp _).symm
    · intro l _ hl
      rw [copι_copπ_of_ne hl.symm, zero_comp]
  · rw [copι_copProj_of_notMem (fun h => hm (Finset.mem_coe.mp h))]
    refine (Finset.sum_eq_zero fun l hl => ?_).symm
    rw [copι_copπ_of_ne (fun h => hm (by rwa [h])), zero_comp]

/-- The copower functor is additive. -/
instance cop_additive : (cop Λ : C ⥤ C).Additive where
  map_add {A B f g} := by
    apply cop_hom_ext
    intro l
    have h1 := (copι Λ l).naturality f
    have h2 := (copι Λ l).naturality g
    have h3 := (copι Λ l).naturality (f + g)
    rw [Preadditive.comp_add, ← h1, ← h2, ← h3]
    exact Preadditive.add_comp _ _ _ _ _ _

end Preadditive

section Sheaves

/- The preadditive structure underlying the abelian structure is the one `Ext` uses. -/
attribute [local instance high] CategoryTheory.Abelian.toPreadditive


variable {Z : TopCat.{0}} {Λ : Type}

private theorem hasColimitsOfShape_rationalSheaf (Z : TopCat.{0}) (K : Type) [SmallCategory K] :
    HasColimitsOfShape K (RationalSheaf Z) :=
  hasColimitsOfShape_of_reflective (sheafToPresheaf _ _)

private theorem hasFiniteBiproducts_rationalSheaf (Z : TopCat.{0}) :
    HasFiniteBiproducts (RationalSheaf Z) := Abelian.hasFiniteBiproducts

private theorem isGrothendieckAbelian_rationalSheaf (Z : TopCat.{0}) :
    IsGrothendieckAbelian.{0} (RationalSheaf Z) := inferInstance

private theorem hasExactColimitsOfShape_finset (Z : TopCat.{0}) (Λ : Type) :
    @HasExactColimitsOfShape (Finset (Discrete Λ)) _ (RationalSheaf Z) _
      (hasColimitsOfShape_rationalSheaf Z _) :=
  (isGrothendieckAbelian_rationalSheaf Z).ab5OfSize.ofShape _

private theorem hasExactColimitsOfShape_discrete_aux (Z : TopCat.{0}) (Λ : Type)
    (h : @HasExactColimitsOfShape (Finset (Discrete Λ)) _ (RationalSheaf Z) _
      (hasColimitsOfShape_rationalSheaf Z _)) :
    @HasExactColimitsOfShape (Discrete Λ) _ (RationalSheaf Z) _
      (hasColimitsOfShape_rationalSheaf Z _) := by
  have := hasFiniteBiproducts_rationalSheaf Z
  have := hasColimitsOfShape_rationalSheaf Z (Discrete Λ)
  have := hasColimitsOfShape_rationalSheaf Z (Finset (Discrete Λ))
  exact hasExactColimitsOfShape_discrete_of_hasExactColimitsOfShape_finset_discrete _ _

/-- Rational sheaves have small coproducts. -/
instance hasColimitsOfShape_discrete (Z : TopCat.{0}) (Λ : Type) :
    HasColimitsOfShape (Discrete Λ) (RationalSheaf Z) := hasColimitsOfShape_rationalSheaf Z _

private theorem hasExactColimitsOfShape_discrete (Z : TopCat.{0}) (Λ : Type) :
    HasExactColimitsOfShape (Discrete Λ) (RationalSheaf Z) :=
  hasExactColimitsOfShape_discrete_aux Z Λ (hasExactColimitsOfShape_finset Z Λ)

private theorem cop_preservesFiniteLimits (Z : TopCat.{0}) (Λ : Type) :
    PreservesFiniteLimits (cop Λ : RationalSheaf Z ⥤ RationalSheaf Z) := by
  have := (hasExactColimitsOfShape_discrete Z Λ).preservesFiniteLimits
  have h : PreservesLimitsOfSize.{0, 0}
      (Functor.const (Discrete Λ) : RationalSheaf Z ⥤ Discrete Λ ⥤ RationalSheaf Z) :=
    colimConstAdj.rightAdjoint_preservesLimits
  have : PreservesFiniteLimits
      (Functor.const (Discrete Λ) : RationalSheaf Z ⥤ Discrete Λ ⥤ RationalSheaf Z) :=
    PreservesLimitsOfSize.preservesFiniteLimits _
  exact comp_preservesFiniteLimits _ _

private theorem cop_preservesFiniteColimits (Z : TopCat.{0}) (Λ : Type) :
    PreservesFiniteColimits (cop Λ : RationalSheaf Z ⥤ RationalSheaf Z) := by
  have : HasLimitsOfShape (Discrete Λ) (RationalSheaf Z) := inferInstance
  have h : PreservesColimitsOfSize.{0, 0}
      (Functor.const (Discrete Λ) : RationalSheaf Z ⥤ Discrete Λ ⥤ RationalSheaf Z) :=
    constLimAdj.leftAdjoint_preservesColimits
  have h' : PreservesColimitsOfSize.{0, 0} (colim : (Discrete Λ ⥤ RationalSheaf Z) ⥤ _) :=
    colimConstAdj.leftAdjoint_preservesColimits
  have : PreservesFiniteColimits
      (Functor.const (Discrete Λ) : RationalSheaf Z ⥤ Discrete Λ ⥤ RationalSheaf Z) :=
    PreservesColimitsOfSize.preservesFiniteColimits _
  have : PreservesFiniteColimits (colim : (Discrete Λ ⥤ RationalSheaf Z) ⥤ _) :=
    PreservesColimitsOfSize.preservesFiniteColimits _
  exact comp_preservesFiniteColimits _ _

/-- A copower of a sheaf has zero stalks where the sheaf has zero stalks. -/
theorem isZero_st_cop {Z : TopCat.{0}} (Λ : Type) {A : RationalSheaf Z} {z : Z}
    (h : IsZero ((st z).obj A)) : IsZero ((st z).obj ((cop Λ).obj A)) := by
  have := st_preservesColimitsOfShape z (Discrete Λ)
  rw [IsZero.iff_id_eq_zero]
  refine (isColimitOfPreserves (st z)
    (colimit.isColimit ((Functor.const (Discrete Λ)).obj A))).hom_ext fun l => ?_
  exact h.eq_of_src _ _

/-- Every germ of a copower is supported on finitely many summands. -/
theorem exists_finset_st_copProj {Z : TopCat.{0}} {Λ : Type} {A : RationalSheaf Z} (z : Z)
    (x : (st z).obj ((cop Λ).obj A)) :
    ∃ s : Finset Λ, (st z).map ((copProj (s : Set Λ)).app A) x = x := by
  classical
  let P (s : Finset Λ) : (st z).obj ((cop Λ).obj A) →ₗ[ℚ] (st z).obj ((cop Λ).obj A) :=
    ((st z).map ((copProj (s : Set Λ)).app A)).hom
  have hP (s t : Finset Λ) (h : s ⊆ t) (x : (st z).obj ((cop Λ).obj A)) (hx : P s x = x) :
      P t x = x := by
    have h1 := copProj_comp_copProj (s := (s : Set Λ)) (t := (t : Set Λ)) (by exact_mod_cast h) A
    have h2 : P t (P s x) = P s x := by
      exact ConcreteCategory.congr_hom (((st z).map_comp _ _).symm.trans
        (congrArg (fun f => (st z).map f) h1)) x
    rwa [hx] at h2
  let R : Submodule ℚ ((st z).obj ((cop Λ).obj A)) :=
    { carrier := {x | ∃ s, P s x = x}
      add_mem' := by
        rintro a b ⟨s, hs⟩ ⟨t, ht⟩
        refine ⟨s ∪ t, ?_⟩
        rw [map_add, hP s _ Finset.subset_union_left a hs, hP t _ Finset.subset_union_right b ht]
      zero_mem' := ⟨∅, map_zero _⟩
      smul_mem' := by
        rintro c a ⟨s, hs⟩
        exact ⟨s, by rw [map_smul, hs]⟩ }
  have := st_preservesColimitsOfShape z (Discrete Λ)
  have hq : ModuleCat.ofHom R.mkQ = 0 := by
    refine (isColimitOfPreserves (st z)
      (colimit.isColimit ((Functor.const (Discrete Λ)).obj A))).hom_ext fun l => ?_
    refine Eq.trans ?_ comp_zero.symm
    ext a
    refine (Submodule.Quotient.mk_eq_zero R).mpr ⟨{l.as}, ?_⟩
    have h1 := copι_copProj_of_mem (s := (({l.as} : Finset Λ) : Set Λ)) (l := l.as) (by simp) A
    exact ConcreteCategory.congr_hom (((st z).map_comp _ _).symm.trans
      (congrArg (fun f => (st z).map f) h1)) a
  exact (Submodule.Quotient.mk_eq_zero R).mp (ConcreteCategory.congr_hom hq x)

/-- A copower of a sheaf split by covers is split by covers. -/
theorem SplitByCovers.cop {Z : TopCat.{0}} {A : RationalSheaf Z} (h : SplitByCovers A)
    (Λ : Type) : SplitByCovers ((BettiKunneth.cop Λ).obj A) := by
  intro ι _ N hN
  obtain ⟨r, hr⟩ := h ι N hN
  have hd (i : ι) : ∃ d : (BettiKunneth.restr (N i)).obj ((BettiKunneth.cop Λ).obj A) ⟶
      (BettiKunneth.cop Λ).obj ((BettiKunneth.restr (N i)).obj A),
      (toRestr (N i)).app _ ≫ d = (BettiKunneth.cop Λ).map ((toRestr (N i)).app A) :=
    (isRestr_toRestr (N i) _).exists_desc _ fun z hz =>
      isZero_st_cop Λ ((isRestr_toRestr (N i) A).zero z hz)
  choose d hd using hd
  refine ⟨fun i => d i ≫ (BettiKunneth.cop Λ).map (r i), ?_⟩
  simp_rw [← Category.assoc, hd, ← Functor.map_comp]
  rw [← Functor.map_sum, hr]
  exact (BettiKunneth.cop Λ).map_id A

/-- On a compact Hausdorff space, a cohomology class with coefficients in a copower is supported
on finitely many summands. -/
theorem exists_finset_ext_copProj {Z : TopCat.{0}} [CompactSpace Z] [T2Space Z] {Λ : Type} (n : ℕ) :
    ∀ {A : RationalSheaf Z} (β : Ext (rationalConstantSheaf Z) ((cop Λ).obj A) n),
    ∃ s : Finset Λ, β.comp (Ext.mk₀ ((copProj (s : Set Λ)).app A)) (add_zero n) = β := by
  classical
  induction n with
  | zero =>
    intro A β
    obtain ⟨a, rfl⟩ := Ext.addEquiv₀.symm.surjective β
    have hloc (z : Z) : ∃ O : Opens Z, z ∈ O ∧ ∀ S : Closeds Z, (S : Set Z) ⊆ O →
        ∃ s : Finset Λ, ∀ z' ∈ (S : Set Z),
          val (a ≫ (copProj (s : Set Λ)).app A) z' = val a z' := by
      obtain ⟨s, hs⟩ := exists_finset_st_copProj z (val a z)
      obtain ⟨O, hO, h⟩ := exists_open_val_eq_zero (a ≫ (copProj (s : Set Λ)).app A - a) z (by
        rw [val_sub, val_comp, hs]
        exact sub_self _)
      refine ⟨O, hO, fun S hS => ⟨s, fun z' hz' => ?_⟩⟩
      have h1 := h z' (hS hz')
      rw [val_sub] at h1
      exact sub_eq_zero.mp h1
    obtain ⟨ι, _, N, hN, hc⟩ := exists_closed_cover _ hloc
    choose s hs using hN
    refine ⟨Finset.univ.biUnion s, ?_⟩
    change (Ext.mk₀ a).comp (Ext.mk₀ _) _ = Ext.mk₀ a
    rw [Ext.mk₀_comp_mk₀]
    refine congrArg Ext.mk₀ (val_ext fun z => ?_)
    obtain ⟨i, hi⟩ := hc z
    have h1 : (s i : Set Λ) ⊆ (Finset.univ.biUnion s : Finset Λ) := by
      intro l hl
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hl⟩)
    have h2 := hs i z hi
    rw [val_comp, ← h2, ← val_comp, Category.assoc, copProj_comp_copProj h1]
  | succ n ih =>
    intro A β
    obtain ⟨I, G, i, p, w, hI, hS⟩ := exists_injSeq A
    have := cop_preservesFiniteLimits Z Λ
    have := cop_preservesFiniteColimits Z Λ
    have hS' := hS.map_of_exact (BettiKunneth.cop Λ)
    have hsplit : SplitByCovers ((BettiKunneth.cop Λ).obj I) :=
      (splitByCovers_of_injective I).cop Λ
    obtain ⟨γ, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS' β (hsplit.ext_eq_zero _) rfl
    obtain ⟨s, hs⟩ := ih γ
    refine ⟨s, ?_⟩
    have hn := ShortComplex.ShortExact.extClass_naturality hS' hS'
      ((ShortComplex.mk i p w).mapNatTrans (copProj (s : Set Λ)))
    refine (Ext.comp_assoc _ _ _ rfl (add_zero 1) (by omega)).trans ?_
    refine (congrArg (fun y => γ.comp y rfl) hn).trans ?_
    refine (Ext.comp_assoc _ _ _ (add_zero n) (zero_add 1) (by omega)).symm.trans ?_
    exact congrArg (fun y => Ext.comp y hS'.extClass rfl) hs

end Sheaves

end MathlibExt.AlgebraicGeometry.BettiKunneth
