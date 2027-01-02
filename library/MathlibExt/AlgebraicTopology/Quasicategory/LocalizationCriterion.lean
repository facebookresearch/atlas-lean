/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.Quasicategory.EquivalenceHomotopy

/-!
# A criterion for localizations of simplicial sets

Let `r : A ⟶ K` be a map from a simplicial set `A` to a quasicategory `K`, and let `W` be a
predicate on the edges of `A`. For a quasicategory `C`, restriction along `r` sends the functor
quasicategory of maps `K ⟶ C` to the full simplicial subset of the maps `A ⟶ C` which send the edges
in `W` to equivalences. `SSet.categoricalWeakEquivalence_restriction` gives sufficient conditions
for this map to be a categorical weak equivalence.

The conditions involve an auxiliary quasicategory `X` which contains `K` as a full simplicial
subset, and a map `c : A ⟶ X` which is surjective on vertices and has an extension property
(`SSet.ExtendsInverting`): every map from `A` to a quasicategory which inverts the edges in a
smaller class `H` extends along `c`, also relatively to inner fibrations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
open CategoryTheory.Limits
open MathlibExt.AlgebraicTopology.QuasicategoricalModels
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels

universe u

namespace SSet

variable {A X K C D : SSet.{u}}

private lemma boundary_one_const {n : SimplexCategoryᵒᵖ} (t : (∂Δ[1] : SSet.{u}).obj n)
    (i j : Fin (n.unop.len + 1)) : stdSimplex.asOrderHom t.1 i = stdSimplex.asOrderHom t.1 j := by
  have h : ¬ Function.Surjective (stdSimplex.asOrderHom t.1) := t.2
  by_contra hij
  refine h fun k => ?_
  by_cases hk : stdSimplex.asOrderHom t.1 i = k
  · exact ⟨i, hk⟩
  · exact ⟨j, by
      have : (stdSimplex.asOrderHom t.1 i : ℕ) ≠ (stdSimplex.asOrderHom t.1 j : ℕ) :=
        fun h => hij (Fin.ext h)
      have : (stdSimplex.asOrderHom t.1 i : ℕ) ≠ (k : ℕ) := fun h => hk (Fin.ext h)
      exact Fin.ext (by omega)⟩

/- The map `∂Δ[1] ⊗ X ⟶ D` whose restrictions to the vertices `0` and `1` of `Δ[1]` are `s₀` and
`s₁`. -/
private noncomputable def boundaryPair (s₀ s₁ : X ⟶ D) : (∂Δ[1] : SSet.{u}) ⊗ X ⟶ D where
  app n := ↾fun z => if stdSimplex.asOrderHom z.1.1 0 = 0 then s₀.app n z.2 else s₁.app n z.2
  naturality n m f := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    obtain ⟨t, x⟩ := z
    change (if stdSimplex.asOrderHom t.1 (f.unop.toOrderHom 0) = 0 then s₀.app m (X.map f x)
      else s₁.app m (X.map f x)) =
        D.map f (if stdSimplex.asOrderHom t.1 0 = 0 then s₀.app n x else s₁.app n x)
    rw [boundary_one_const t _ 0]
    split
    · exact NatTrans.naturality_apply s₀ f x
    · exact NatTrans.naturality_apply s₁ f x

/- Let `c : A ⟶ X` be a map of simplicial sets and `H` a predicate on the edges of `A`. The map `c`
satisfies `ExtendsInverting c H` if, for every inner fibration `p : U ⟶ V` over a quasicategory `V`,
every commutative square with left side `c`, right side `p` and top side a map `f : A ⟶ U` which
sends the edges in `H` to equivalences has a diagonal filler. -/
@[expose]
def ExtendsInverting (c : A ⟶ X) (H : A _⦋1⦌ → Prop) : Prop :=
  ∀ {U V : SSet.{u}} (p : U ⟶ V) [InnerFibration p] [Quasicategory V] (f : A ⟶ U) (g : X ⟶ V),
    f ≫ p = c ≫ g → (∀ e, H e → IsEquivalenceEdge U (f.app _ e)) →
      ∃ F : X ⟶ U, c ≫ F = f ∧ F ≫ p = g

namespace ExtendsInverting

variable {c : A ⟶ X} {H : A _⦋1⦌ → Prop} (hc : ExtendsInverting c H)
include hc

lemma exists_extension [Quasicategory D] (f : A ⟶ D)
    (hf : ∀ e, H e → IsEquivalenceEdge D (f.app _ e)) : ∃ F : X ⟶ D, c ≫ F = f := by
  have : Quasicategory (⊤_ SSet.{u}) := by
    rw [quasicategory_iff_innerFibration, Subsingleton.elim (terminal.from _) (𝟙 _),
      innerFibration_iff]
    exact innerFibrations.id_mem _
  obtain ⟨F, hF, -⟩ := hc (terminal.from D) f (terminal.from X) (Subsingleton.elim _ _) hf
  exact ⟨F, hF⟩

/- Let `D` be a quasicategory and `s₀ s₁ : X ⟶ D` maps whose restrictions along `c` send the edges
in `H` to equivalences. Every homotopy between the restrictions of `s₀` and `s₁` along `c` is the
restriction of a homotopy from `s₀` to `s₁`. -/
lemma exists_homotopy [Quasicategory D] (s₀ s₁ : X ⟶ D) (h : A ⊗ Δ[1] ⟶ D) (h₀ : ι₀ ≫ h = c ≫ s₀)
    (h₁ : ι₁ ≫ h = c ≫ s₁) (hs₀ : ∀ e, H e → IsEquivalenceEdge D ((c ≫ s₀).app _ e))
    (hs₁ : ∀ e, H e → IsEquivalenceEdge D ((c ≫ s₁).app _ e)) :
    ∃ h' : X ⊗ Δ[1] ⟶ D, ι₀ ≫ h' = s₀ ∧ ι₁ ≫ h' = s₁ ∧ c ▷ Δ[1] ≫ h' = h := by
  have h0 {n : SimplexCategoryᵒᵖ} (a : A.obj n) (t : (Δ[1] : SSet.{u}).obj n)
      (ht : ∀ k, stdSimplex.asOrderHom t k = 0) :
      h.app n ((a, t) : (A ⊗ Δ[1] : SSet.{u}).obj n) = s₀.app n (c.app n a) := by
    have : t = (ι₀.app n a).2 :=
      stdSimplex.objEquiv.injective (by ext k; exact congrArg Fin.val (ht k))
    subst this
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ n) a
  have h1 {n : SimplexCategoryᵒᵖ} (a : A.obj n) (t : (Δ[1] : SSet.{u}).obj n)
      (ht : ∀ k, stdSimplex.asOrderHom t k = 1) :
      h.app n ((a, t) : (A ⊗ Δ[1] : SSet.{u}).obj n) = s₁.app n (c.app n a) := by
    have : t = (ι₁.app n a).2 :=
      stdSimplex.objEquiv.injective (by ext k; exact congrArg Fin.val (ht k))
    subst this
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) a
  let f : A ⟶ (ihom Δ[1]).obj D := curry ((β_ Δ[1] A).hom ≫ h)
  let g : X ⟶ (ihom (∂Δ[1] : SSet.{u})).obj D := curry (boundaryPair s₀ s₁)
  obtain ⟨F, hF, hF'⟩ := hc ((pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app D) f g (by
      rw [curry_pre_app, ← curry_natural_left]
      congr 1
      refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_)
      obtain ⟨t, a⟩ := z
      change h.app n ((a, t.1) : (A ⊗ Δ[1] : SSet.{u}).obj n) =
        if stdSimplex.asOrderHom t.1 0 = 0 then s₀.app n (c.app n a) else s₁.app n (c.app n a)
      split
      next h' => exact h0 _ _ fun k => (boundary_one_const t k 0).trans h'
      next h' => exact h1 _ _ fun k => (boundary_one_const t k 0).trans (by
        have : (stdSimplex.asOrderHom t.1 0 : ℕ) ≠ 0 := fun h => h' (Fin.ext h)
        exact Fin.ext (show (stdSimplex.asOrderHom t.1 0 : ℕ) = 1 by omega)))
    (fun e he => by
      rw [isEquivalenceEdge_app_iff]
      intro s
      rw [uncurry_curry]
      obtain ⟨s, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
      change IsEquivalenceEdge D (h.app _ ((e, _) : (A ⊗ Δ[1] : SSet.{u}) _⦋1⦌))
      fin_cases s
      · rw [h0]
        · exact hs₀ e he
        · intro k; rfl
      · rw [h1]
        · exact hs₁ e he
        · intro k; rfl)
  have hF'' : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ X ≫ uncurry F = boundaryPair s₀ s₁ := by
    rw [← uncurry_pre_app, hF', uncurry_curry]
  have hb (n : SimplexCategoryᵒᵖ) (t : (∂Δ[1] : SSet.{u}).obj n) (x : X.obj n) :
      (uncurry F).app n ((t.1, x) : (Δ[1] ⊗ X : SSet.{u}).obj n) =
        if stdSimplex.asOrderHom t.1 0 = 0 then s₀.app n x else s₁.app n x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hF'' n) ((t, x) : ((∂Δ[1] : SSet.{u}) ⊗ X).obj n)
  refine ⟨(β_ X Δ[1]).hom ≫ uncurry F, ?_, ?_, ?_⟩
  · refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine (hb n ⟨(ι₀.app n x).2, fun hs => ?_⟩ x).trans ?_
    · obtain ⟨k, hk⟩ := hs 1
      exact absurd hk (by change (0 : Fin 2) ≠ 1; decide)
    · rfl
  · refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine (hb n ⟨(ι₁.app n x).2, fun hs => ?_⟩ x).trans ?_
    · obtain ⟨k, hk⟩ := hs 0
      exact absurd hk (by change (1 : Fin 2) ≠ 0; decide)
    · rfl
  · rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, hF, uncurry_curry,
      SymmetricCategory.symmetry_assoc]

end ExtendsInverting

section criterion

variable {c : A ⟶ X} {H W : A _⦋1⦌ → Prop} {i : K ⟶ X} [Mono i] [Quasicategory X] [Quasicategory K]
  {r : A ⟶ K} {ρ : A ⟶ A}

/- **A criterion for localizations.** Let `c : A ⟶ X` be a map to a quasicategory which is
surjective on vertices, and let `H ⊆ W` be classes of edges of `A` such that `c` sends the edges in
`H` to equivalences and such that maps inverting `H` extend along `c` (`ExtendsInverting c H`). Let
`K` be a quasicategory, `i : K ⟶ X` the inclusion of a full simplicial subset, and `r : A ⟶ K` a map
which sends the edges in `W` to equivalences. Let `ρ : A ⟶ A` be a map with `r ≫ i = ρ ≫ c`, and `η`
a homotopy from `𝟙 A` to `ρ` whose edge at every vertex `a` of `A` belongs to `W`, and to `H` if
`c a` belongs to `K`.

Let `C` be a quasicategory, and `P` the predicate satisfied by the vertices of the functor
quasicategory `mapping A C` which send the edges in `W` to equivalences. Then the restriction along
`r`, from `mapping K C` to the full simplicial subset of `mapping A C` given by `P`, is a
categorical weak equivalence. -/
theorem categoricalWeakEquivalence_restriction (hc : ExtendsInverting c H)
    (hc₀ : Function.Surjective (c.app (op ⦋0⦌))) (hcH : ∀ e, H e → IsEquivalenceEdge X (c.app _ e))
    (hHW : ∀ e, H e → W e)
    (hi : X.fullEnhancedSubcategory (fun x => x ∈ Set.range (i.app (op ⦋0⦌))) ≤ Subcomplex.range i)
    (hr : r ≫ i = ρ ≫ c) (hrW : ∀ e, W e → IsEquivalenceEdge K (r.app _ e))
    (η : A ⊗ Δ[1] ⟶ A) (hη₀ : ι₀ ≫ η = 𝟙 A) (hη₁ : ι₁ ≫ η = ρ)
    (hηW : ∀ a : A _⦋0⦌, W (η.app _ ((A.σ 0 a, edgeId) : (A ⊗ Δ[1] : SSet.{u}) _⦋1⦌)))
    (hηH : ∀ a : A _⦋0⦌, c.app _ a ∈ Set.range (i.app (op ⦋0⦌)) →
      H (η.app _ ((A.σ 0 a, edgeId) : (A ⊗ Δ[1] : SSet.{u}) _⦋1⦌)))
    (C : SSet.{u}) [Quasicategory C] (P : (mapping A C) _⦋0⦌ → Prop)
    (hP : ∀ a, P a ↔ ∀ e, W e → IsEquivalenceEdge C (((mappingZero A C).symm a).app (op ⦋1⦌) e))
    (hrP : Subcomplex.range (precomposition r C) ≤ (mapping A C).fullEnhancedSubcategory P) :
    CategoricalWeakEquivalence (Subcomplex.lift (precomposition r C) hrP) := by
  let Q := (mapping A C).fullEnhancedSubcategory P
  let ιQ : (Q : SSet.{u}) ⟶ (ihom A).obj C := Q.ι
  let fQ : A ⟶ (ihom (Q : SSet.{u})).obj C := ihomSwap ιQ
  have hfQ (e) (he : W e) : IsEquivalenceEdge _ (fQ.app _ e) := by
    rw [isEquivalenceEdge_app_iff]
    intro q
    rw [uncurry_ihomSwap]
    have hq := (hP q.1).mp ((mem_fullEnhancedSubcategory_obj_zero_iff P _).mp q.2) e he
    rw [mappingZero_symm_app] at hq
    rw [uncurry_eq]
    exact hq
  obtain ⟨S, hS⟩ := hc.exists_extension fQ fun e he => hfQ e (hHW e he)
  obtain ⟨r', hr'⟩ := hc.exists_extension r fun e he => hrW e (hHW e he)
  let E : (ihom K).obj C ⟶ (Q : SSet.{u}) := Subcomplex.lift (precomposition r C) hrP
  have hE : E ≫ ιQ = (pre r).app C := precomposition_eq r C
  let G : (Q : SSet.{u}) ⟶ (ihom K).obj C := ihomSwap S ≫ (pre i).app C
  have hS' : ihomSwap S ≫ (pre c).app C = ιQ := by rw [← ihomSwap_comp, hS, ihomSwap_ihomSwap]
  refine categoricalWeakEquivalence_of_equivHomotopic E G ((pre (i ≫ r')).app C) ?_ ?_ ?_
  · have e₁ : (pre (i ≫ r')).app C = (pre r').app C ≫ (pre i).app C := by rw [pre_map]; rfl
    have e₂ : E ≫ G = (E ≫ ihomSwap S) ≫ (pre i).app C := (Category.assoc _ _ _).symm
    rw [e₁, e₂]
    refine EquivHomotopic.comp_right ?_ _
    have e₃ : E ≫ ihomSwap S = ihomSwap (S ≫ (pre E).app C) := (ihomSwap_comp_pre E S).symm
    have e₄ : (pre r').app C = ihomSwap (r' ≫ ihomSwap (𝟙 _)) := by
      rw [ihomSwap_comp, ihomSwap_ihomSwap, Category.id_comp]
    rw [e₃, e₄]
    apply EquivHomotopic.ihomSwap
    have e₅ : c ≫ S ≫ (pre E).app C = c ≫ r' ≫ ihomSwap (𝟙 _) := by
      rw [← Category.assoc, hS, ← Category.assoc, hr', ← ihomSwap_comp_pre, Category.id_comp, ← hE]
      exact (ihomSwap_comp E ιQ).symm
    have e₆ (e) (he : H e) : IsEquivalenceEdge _ ((c ≫ S ≫ (pre E).app C).app _ e) := by
      rw [← Category.assoc, hS]
      exact (hfQ e (hHW e he)).map ((pre E).app C)
    obtain ⟨h', h₀, h₁, h₂⟩ := hc.exists_homotopy (S ≫ (pre E).app C) (r' ≫ ihomSwap (𝟙 _))
      (fst _ _ ≫ c ≫ S ≫ (pre E).app C) (by rw [ι₀_fst_assoc]) (by rw [ι₁_fst_assoc, e₅]) e₆
      (fun e he => by rw [← e₅]; exact e₆ e he)
    refine ⟨h', h₀, h₁, fun x => ?_⟩
    obtain ⟨a, rfl⟩ := hc₀ x
    have := ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋1⦌))
      ((A.σ 0 a, edgeId) : (A ⊗ Δ[1] : SSet.{u}) _⦋1⦌)
    rw [← σ_naturality_apply]
    refine (congrArg (IsEquivalenceEdge _) this).mpr ?_
    have := isEquivalenceEdge_σ ((c ≫ S ≫ (pre E).app C).app _ a)
    rw [← σ_naturality_apply] at this
    exact this
  · have : EquivHomotopic (𝟙 K) (i ≫ r') := by
      apply EquivHomotopic.of_full i hi
      obtain ⟨h', h₀, h₁, h₂⟩ := hc.exists_homotopy (𝟙 X) (r' ≫ i) (η ≫ c)
        (by rw [← Category.assoc, hη₀, Category.id_comp, Category.comp_id])
        (by rw [← Category.assoc, hη₁, ← Category.assoc, hr', hr])
        (fun e he => by rw [Category.comp_id]; exact hcH e he)
        (fun e he => by rw [← Category.assoc, hr']; exact (hrW e (hHW e he)).map i)
      refine ⟨i ▷ Δ[1] ≫ h', ?_, ?_, fun k => ?_⟩
      · rw [ι₀_comp_assoc, h₀, Category.comp_id, Category.id_comp]
      · rw [ι₁_comp_assoc, h₁, Category.assoc]
      · obtain ⟨a, ha⟩ := hc₀ (i.app _ k)
        have := ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋1⦌))
          ((A.σ 0 a, edgeId) : (A ⊗ Δ[1] : SSet.{u}) _⦋1⦌)
        have h₃ : IsEquivalenceEdge X
            (h'.app _ ((X.σ 0 (c.app _ a), edgeId) : (X ⊗ Δ[1] : SSet.{u}) _⦋1⦌)) := by
          rw [← σ_naturality_apply]
          exact (congrArg (IsEquivalenceEdge X) this).mpr (hcH _ (hηH a ⟨k, ha.symm⟩))
        rw [ha, ← σ_naturality_apply] at h₃
        exact h₃
    have h := this.pre C
    rw [pre_id] at h
    exact h
  · apply EquivHomotopic.of_full ιQ (by
      rintro n x hx
      refine ⟨⟨x, (mem_fullEnhancedSubcategory_obj_iff P x).mpr fun v => ?_⟩, rfl⟩
      obtain ⟨q, hq⟩ := (mem_fullEnhancedSubcategory_obj_iff _ x).mp hx v
      have := (mem_fullEnhancedSubcategory_obj_zero_iff P _).mp q.2
      exact (congrArg P hq).mp this)
    have e₁ : (G ≫ E) ≫ ιQ = ιQ ≫ (pre ρ).app C := by
      rw [Category.assoc, hE]
      change (ihomSwap S ≫ (pre i).app C) ≫ (pre r).app C = _
      have e₂ : (pre i).app C ≫ (pre r).app C = (pre c).app C ≫ (pre ρ).app C := by
        have e₃ := congrArg (fun t => (pre t).app C) hr
        simp only [pre_map] at e₃
        exact e₃
      rw [Category.assoc, e₂, ← Category.assoc, hS']
    rw [e₁, Category.id_comp]
    have e₃ : ιQ = ihomSwap (𝟙 A ≫ fQ) := by rw [Category.id_comp, ihomSwap_ihomSwap]
    have e₄ : ιQ ≫ (pre ρ).app C = ihomSwap (ρ ≫ fQ) := by rw [ihomSwap_comp, ihomSwap_ihomSwap]
    rw [e₄, e₃]
    apply EquivHomotopic.ihomSwap
    exact ⟨η ≫ fQ, by rw [← Category.assoc, hη₀], by rw [← Category.assoc, hη₁],
      fun a => hfQ _ (hηW a)⟩

end criterion

end SSet
