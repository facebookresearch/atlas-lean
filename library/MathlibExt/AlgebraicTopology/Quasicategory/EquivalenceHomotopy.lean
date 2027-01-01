/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.Quasicategory.PointwiseEquivalence
public import MathlibExt.AlgebraicTopology.FullEnhancedSubcategory
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Homotopy
import MathlibExt.Topology.Homotopy.BasepointChange
import MathlibExt.Topology.Homotopy.WeakHomotopyEquivalence

/-!
# Homotopies through equivalences

Two maps `f g : M ⟶ N` of simplicial sets are related by `SSet.EquivHomotopic` when there is a
homotopy `M ⊗ Δ[1] ⟶ N` from `f` to `g` which sends `{m} × Δ[1]` to an equivalence of `N`, for every
vertex `m` of `M`. This relation is compatible with the exchange of variables in functor objects,
with restriction maps between functor quasicategories, and with full inclusions.

If `f` and `g` are related in this way, then for every quasicategory `Z` the restriction maps along
`f` and `g` induce homotopic maps on the geometric realizations of the cores of the functor
quasicategories. Hence a map which has an inverse up to such homotopies is a categorical weak
equivalence (`SSet.categoricalWeakEquivalence_of_equivHomotopic`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
open MathlibExt.AlgebraicTopology.QuasicategoricalModels
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels

universe u

namespace SSet

variable {M N M' N' S T C : SSet.{u}}

/-! ### Edges -/

/- The nondegenerate edge of `Δ[1]`. -/
abbrev edgeId : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _)

private lemma eq_edgeId_or_degenerate (t : (Δ[1] : SSet.{u}) _⦋1⦌) :
    t = edgeId ∨ ∃ t₀, t = Δ[1].σ 0 t₀ := by
  let f := (stdSimplex.objEquiv t).toOrderHom
  by_cases h : f 0 = f 1
  · refine .inr ⟨stdSimplex.obj₀Equiv.symm (f 0), ?_⟩
    apply stdSimplex.objEquiv.injective
    ext j
    fin_cases j
    · rfl
    · exact congrArg Fin.val h.symm
  · refine .inl ?_
    apply stdSimplex.objEquiv.injective
    have h₂ : (f 1 : ℕ) < 2 := (f 1).isLt
    have h₃ : f 0 < f 1 := lt_of_le_of_ne (f.monotone (by decide)) h
    have h₄ : (f 0 : ℕ) < (f 1 : ℕ) := h₃
    ext j
    fin_cases j
    · exact show (f 0 : ℕ) = 0 by omega
    · exact show (f 1 : ℕ) = 1 by omega

lemma isEquivalenceEdge_σ (x : S _⦋0⦌) : IsEquivalenceEdge S (S.σ 0 x) := by
  have h₀ : S.δ 0 (S.σ 0 x) = x := δ_comp_σ_self_apply (S := S) (0 : Fin 1) x
  have h₁ : S.δ 1 (S.σ 0 x) = x := δ_comp_σ_succ_apply (S := S) (0 : Fin 1) x
  have h₂ : S.δ 2 (S.σ 0 (S.σ 0 x)) = S.σ 0 x :=
    (δ_comp_σ_of_gt_apply (S := S) (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans
      (by rw [show S.δ 1 (S.σ 0 x) = x from h₁])
  refine ⟨S.σ 0 x, S.σ 0 (S.σ 0 x), S.σ 0 (S.σ 0 x), h₂, ?_, ?_, h₂, ?_, ?_⟩
  · exact δ_comp_σ_self_apply (S := S) (0 : Fin 2) _
  · rw [h₁]; exact δ_comp_σ_succ_apply (S := S) (0 : Fin 2) _
  · exact δ_comp_σ_self_apply (S := S) (0 : Fin 2) _
  · rw [h₀]; exact δ_comp_σ_succ_apply (S := S) (0 : Fin 2) _

private lemma isEquivalenceEdge_prod {x : S _⦋1⦌} {y : T _⦋1⦌} (hx : IsEquivalenceEdge S x)
    (hy : IsEquivalenceEdge T y) : IsEquivalenceEdge (S ⊗ T) ((x, y) : (S ⊗ T) _⦋1⦌) := by
  obtain ⟨g, a, b, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hx
  obtain ⟨g', a', b', h₁', h₂', h₃', h₄', h₅', h₆'⟩ := hy
  exact ⟨(g, g'), (a, a'), (b, b'), Prod.ext h₁ h₁', Prod.ext h₂ h₂', Prod.ext h₃ h₃',
    Prod.ext h₄ h₄', Prod.ext h₅ h₅', Prod.ext h₆ h₆'⟩

/-! ### Exchange of variables -/

/- The map `S ⟶ (ihom T).obj C` obtained from a map `T ⟶ (ihom S).obj C` by exchanging the two
variables. -/
noncomputable def ihomSwap (f : T ⟶ (ihom S).obj C) : S ⟶ (ihom T).obj C :=
  curry ((β_ T S).hom ≫ uncurry f)

lemma uncurry_ihomSwap (f : T ⟶ (ihom S).obj C) :
    uncurry (ihomSwap f) = (β_ T S).hom ≫ uncurry f :=
  uncurry_curry _

@[simp] lemma ihomSwap_ihomSwap (f : T ⟶ (ihom S).obj C) : ihomSwap (ihomSwap f) = f := by
  rw [ihomSwap, uncurry_ihomSwap, SymmetricCategory.symmetry_assoc, curry_uncurry]

lemma ihomSwap_comp (c : S ⟶ T) (f : T ⟶ (ihom M).obj C) :
    ihomSwap (c ≫ f) = ihomSwap f ≫ (pre c).app C := by
  rw [ihomSwap, ihomSwap, curry_pre_app, uncurry_natural_left,
    BraidedCategory.braiding_naturality_left_assoc]

lemma ihomSwap_comp_pre (c : S ⟶ T) (f : M ⟶ (ihom T).obj C) :
    ihomSwap (f ≫ (pre c).app C) = c ≫ ihomSwap f := by
  rw [show f ≫ (pre c).app C = ihomSwap (c ≫ ihomSwap f) from by
    rw [ihomSwap_comp, ihomSwap_ihomSwap], ihomSwap_ihomSwap]

lemma isEquivalenceEdge_app_iff [Quasicategory C] (b : T ⟶ (ihom S).obj C) (x : T _⦋1⦌) :
    IsEquivalenceEdge ((ihom S).obj C) (b.app _ x) ↔
      ∀ s : S _⦋0⦌, IsEquivalenceEdge C ((uncurry b).app _ ((S.σ 0 s, x) : (S ⊗ T) _⦋1⦌)) := by
  refine ⟨fun h s => ?_, fun h => isEquivalenceEdge_of_pointwise _ fun s => ?_⟩
  · rw [← evalAt_app]; exact h.map _
  · rw [evalAt_app]; exact h s

/-! ### Homotopies through equivalences -/

/- Two maps `f g : M ⟶ N` of simplicial sets are homotopic through equivalences if there is a
homotopy `M ⊗ Δ[1] ⟶ N` from `f` to `g` which sends the edge `{m} × Δ[1]` to an equivalence of `N`
for every vertex `m` of `M`. -/
@[expose]
def EquivHomotopic (f g : M ⟶ N) : Prop :=
  ∃ h : M ⊗ Δ[1] ⟶ N, ι₀ ≫ h = f ∧ ι₁ ≫ h = g ∧
    ∀ m : M _⦋0⦌, IsEquivalenceEdge N (h.app _ ((M.σ 0 m, edgeId) : (M ⊗ Δ[1] : SSet.{u}) _⦋1⦌))

namespace EquivHomotopic

lemma comp_right {f g : M ⟶ N} (h : EquivHomotopic f g) (k : N ⟶ N') :
    EquivHomotopic (f ≫ k) (g ≫ k) := by
  obtain ⟨h, h₀, h₁, he⟩ := h
  exact ⟨h ≫ k, by rw [← Category.assoc, h₀], by rw [← Category.assoc, h₁], fun m => (he m).map k⟩

lemma ihomSwap [Quasicategory C] {f g : T ⟶ (ihom S).obj C} (h : EquivHomotopic f g) :
    EquivHomotopic (SSet.ihomSwap f) (SSet.ihomSwap g) := by
  obtain ⟨h, rfl, rfl, he⟩ := h
  let ex : T ⊗ (S ⊗ Δ[1]) ⟶ S ⊗ (T ⊗ Δ[1]) :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))
  refine ⟨curry (ex ≫ uncurry h), ?_, ?_, fun s => ?_⟩
  · rw [← curry_natural_left, SSet.ihomSwap, uncurry_natural_left]
    rfl
  · rw [← curry_natural_left, SSet.ihomSwap, uncurry_natural_left]
    rfl
  · rw [isEquivalenceEdge_app_iff]
    intro t
    rw [uncurry_curry]
    exact (isEquivalenceEdge_app_iff h _).mp (he t) s

end EquivHomotopic

/-! ### Restriction maps -/

section restriction

private noncomputable def homotopyPre (κ : M ⊗ Δ[1] ⟶ N) (Z : SSet.{u}) :
    (ihom N).obj Z ⊗ Δ[1] ⟶ (ihom M).obj Z :=
  curry (lift (lift (fst M ((ihom N).obj Z ⊗ Δ[1])) (snd _ _ ≫ snd _ _) ≫ κ) (snd _ _ ≫ fst _ _) ≫
    (ihom.ev N).app Z)

private lemma ι₀_homotopyPre (κ : M ⊗ Δ[1] ⟶ N) (Z : SSet.{u}) :
    ι₀ ≫ homotopyPre κ Z = (pre (ι₀ ≫ κ)).app Z := by
  apply uncurry_injective
  rw [homotopyPre, uncurry_natural_left, uncurry_curry, uncurry_pre]
  rfl

private lemma ι₁_homotopyPre (κ : M ⊗ Δ[1] ⟶ N) (Z : SSet.{u}) :
    ι₁ ≫ homotopyPre κ Z = (pre (ι₁ ≫ κ)).app Z := by
  apply uncurry_injective
  rw [homotopyPre, uncurry_natural_left, uncurry_curry, uncurry_pre]
  rfl

private lemma isEquivalenceEdge_homotopyPre {κ : M ⊗ Δ[1] ⟶ N} {Z : SSet.{u}} [Quasicategory Z]
    (h : ∀ m : M _⦋0⦌, IsEquivalenceEdge N
      (κ.app _ ((M.σ 0 m, edgeId) : (M ⊗ Δ[1] : SSet.{u}) _⦋1⦌)))
    {φ : ((ihom N).obj Z) _⦋1⦌} (hφ : IsEquivalenceEdge _ φ) (t : (Δ[1] : SSet.{u}) _⦋1⦌) :
    IsEquivalenceEdge _
      ((homotopyPre κ Z).app _ ((φ, t) : ((ihom N).obj Z ⊗ Δ[1] : SSet.{u}) _⦋1⦌)) := by
  rw [isEquivalenceEdge_app_iff]
  intro m
  rw [homotopyPre, uncurry_curry]
  have h' : IsEquivalenceEdge N (κ.app _ ((M.σ 0 m, t) : (M ⊗ Δ[1] : SSet.{u}) _⦋1⦌)) := by
    obtain rfl | ⟨t₀, rfl⟩ := eq_edgeId_or_degenerate t
    · exact h m
    · have := isEquivalenceEdge_σ (κ.app _ ((m, t₀) : (M ⊗ Δ[1] : SSet.{u}) _⦋0⦌))
      rw [← σ_naturality_apply] at this
      exact this
  exact (isEquivalenceEdge_prod h' hφ).map ((ihom.ev N).app Z)

lemma EquivHomotopic.pre {f g : M ⟶ N} (h : EquivHomotopic f g) (Z : SSet.{u}) [Quasicategory Z] :
    EquivHomotopic ((MonoidalClosed.pre f).app Z) ((MonoidalClosed.pre g).app Z) := by
  obtain ⟨κ, rfl, rfl, hκ⟩ := h
  exact ⟨homotopyPre κ Z, ι₀_homotopyPre κ Z, ι₁_homotopyPre κ Z, fun φ =>
    isEquivalenceEdge_homotopyPre hκ (isEquivalenceEdge_σ φ) _⟩

lemma precomposition_eq (f : M ⟶ N) (Z : SSet.{u}) : precomposition f Z = (pre f).app Z := by
  apply uncurry_injective
  rw [uncurry_pre, uncurry_eq]
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  obtain ⟨x, a⟩ := x
  rfl

lemma mappingZero_symm_app (a : (mapping S C) _⦋0⦌) (e : S _⦋1⦌) :
    ((mappingZero S C).symm a).app (op ⦋1⦌) e =
      ((ihom.ev S).app C).app (op ⦋1⦌)
        ((e, (mapping S C).σ 0 a) : (S ⊗ (ihom S).obj C) _⦋1⦌) := by
  obtain ⟨g, rfl⟩ := (mappingZero S C).surjective a
  rw [Equiv.symm_apply_apply]
  rfl

end restriction

/-! ### Full inclusions -/

section full

variable (j : M' ⟶ M)
  (hj : M.fullEnhancedSubcategory (fun x => x ∈ Set.range (j.app (op ⦋0⦌))) ≤ Subcomplex.range j)
include hj

private lemma exists_factor_of_full [Mono j] (f : T ⟶ M)
    (hf : ∀ t, f.app (op ⦋0⦌) t ∈ Set.range (j.app (op ⦋0⦌))) : ∃ f' : T ⟶ M', f' ≫ j = f := by
  have h : Subcomplex.range f ≤ Subcomplex.range j :=
    ((range_le_fullEnhancedSubcategory_iff _ f).mpr hf).trans hj
  refine ⟨Subcomplex.lift f h ≫ inv (Subcomplex.toRange j), ?_⟩
  rw [Category.assoc, show inv (Subcomplex.toRange j) ≫ j = (Subcomplex.range j).ι from by
    rw [IsIso.inv_comp_eq]; rfl]
  rfl

private lemma mem_range_of_full (x : M _⦋2⦌) {y₀ y₂ : M' _⦋1⦌} (h₂ : M.δ 2 x = j.app _ y₂)
    (h₀ : M.δ 0 x = j.app _ y₀) : ∃ y, j.app _ y = x := by
  refine hj _ ((mem_fullEnhancedSubcategory_obj_iff _ _).mpr fun v => ?_)
  obtain ⟨i, hi⟩ : ∃ i, v.toOrderHom 0 = i := ⟨_, rfl⟩
  have key (k : Fin 3) (w : ⦋0⦌ ⟶ ⦋1⦌) (hw : w ≫ SimplexCategory.δ k = v) (y : M' _⦋1⦌)
      (hy : M.δ k x = j.app _ y) : M.map v.op x ∈ Set.range (j.app (op ⦋0⦌)) := by
    refine ⟨M'.map w.op y, ?_⟩
    rw [NatTrans.naturality_apply, ← hy, ← hw]
    exact (M.map_comp_apply _ _ x).symm
  have hv (w : ⦋0⦌ ⟶ ⦋1⦌) (k : Fin 3) (h : k.succAbove (w.toOrderHom 0) = v.toOrderHom 0) :
      w ≫ SimplexCategory.δ k = v := by
    ext t
    fin_cases t
    exact congrArg Fin.val h
  fin_cases i
  · exact key 2 (SimplexCategory.const _ _ 0) (hv _ _ (by rw [hi]; rfl)) y₂ h₂
  · exact key 2 (SimplexCategory.const _ _ 1) (hv _ _ (by rw [hi]; rfl)) y₂ h₂
  · exact key 0 (SimplexCategory.const _ _ 1) (hv _ _ (by rw [hi]; rfl)) y₀ h₀

lemma isEquivalenceEdge_of_full [Mono j] (e : M' _⦋1⦌)
    (h : IsEquivalenceEdge M (j.app _ e)) : IsEquivalenceEdge M' e := by
  have inj (n : SimplexCategoryᵒᵖ) : Function.Injective (j.app n) := by
    have : Mono (j.app n) := inferInstance
    exact (CategoryTheory.mono_iff_injective _).mp this
  obtain ⟨g, a, b, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  have hv (v : ⦋0⦌ ⟶ ⦋1⦌) : M.map v.op g ∈ Set.range (j.app (op ⦋0⦌)) := by
    obtain ⟨i, hi⟩ : ∃ i, v.toOrderHom 0 = i := ⟨_, rfl⟩
    fin_cases i
    · have : v = SimplexCategory.δ 1 := by
        ext t
        fin_cases t
        exact congrArg Fin.val hi
      subst this
      refine ⟨M'.δ 0 e, ?_⟩
      rw [δ_naturality_apply, ← h₁, ← h₂]
      exact δ_zero_δ_two _ _
    · have : v = SimplexCategory.δ 0 := by
        ext t
        fin_cases t
        exact congrArg Fin.val hi
      subst this
      refine ⟨M'.δ 1 e, ?_⟩
      rw [δ_naturality_apply, ← h₂]
      exact ((δ_zero_δ_one _ _).symm.trans ((congrArg (M.δ 0) h₃).trans
        (δ_comp_σ_self_apply (S := M) (0 : Fin 1) _))).symm
  obtain ⟨g, rfl⟩ := hj _ ((mem_fullEnhancedSubcategory_obj_iff _ _).mpr hv)
  obtain ⟨a, rfl⟩ := mem_range_of_full j hj a h₁ h₂
  obtain ⟨b, rfl⟩ := mem_range_of_full j hj b h₄ h₅
  simp only [← δ_naturality_apply, ← σ_naturality_apply] at h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨g, a, b, inj _ h₁, inj _ h₂, inj _ h₃, inj _ h₄, inj _ h₅, inj _ h₆⟩

end full

lemma EquivHomotopic.of_full (j : N' ⟶ N) [Mono j]
    (hj : N.fullEnhancedSubcategory (fun x => x ∈ Set.range (j.app (op ⦋0⦌))) ≤
      Subcomplex.range j)
    {f g : M ⟶ N'} (h : EquivHomotopic (f ≫ j) (g ≫ j)) : EquivHomotopic f g := by
  obtain ⟨h, h₀, h₁, he⟩ := h
  obtain ⟨h', rfl⟩ := exists_factor_of_full j hj h (by
    rintro ⟨m, t⟩
    obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    have h₀' := ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) m
    have h₁' := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) m
    fin_cases t
    · exact ⟨f.app _ m, h₀'.symm⟩
    · exact ⟨g.app _ m, h₁'.symm⟩)
  refine ⟨h', ?_, ?_, fun m => isEquivalenceEdge_of_full j hj _ (he m)⟩
  · rw [← cancel_mono j, Category.assoc, h₀]
  · rw [← cancel_mono j, Category.assoc, h₁]

/-! ### Categorical weak equivalences -/

section core

private lemma EquivHomotopic.nonempty_homotopy_core {f g : M ⟶ N} (h : EquivHomotopic f g)
    (Z : SSet.{u}) [Quasicategory Z] :
    Nonempty (Homotopy (coreMap (precomposition f Z)) (coreMap (precomposition g Z))) := by
  obtain ⟨κ, rfl, rfl, hκ⟩ := h
  let H : core (mapping N Z) ⊗ Δ[1] ⟶ (ihom M).obj Z :=
    (coreSubcomplex (mapping N Z)).ι ▷ Δ[1] ≫ homotopyPre κ Z
  have hH : Subcomplex.range H ≤ coreSubcomplex (mapping M Z) := by
    rintro n _ ⟨⟨φ, t⟩, rfl⟩ i j hij
    have := isEquivalenceEdge_homotopyPre hκ (φ.2 i j hij)
      (Δ[1].map (edgeInclusion i j hij).op t)
    have e := NatTrans.naturality_apply H (edgeInclusion i j hij).op
      ((φ, t) : (core (mapping N Z) ⊗ Δ[1]).obj n)
    exact (congrArg (IsEquivalenceEdge ((ihom M).obj Z)) e).mp this
  refine ⟨{ h := Subcomplex.lift H hH, h₀ := ?_, h₁ := ?_, rel := by ext _ ⟨⟨_, ⟨⟩⟩, _⟩ }⟩
  · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι]
    refine (congrArg (fun t => (coreSubcomplex (mapping N Z)).ι ≫ t) (ι₀_homotopyPre κ Z)).trans ?_
    rw [← precomposition_eq]
    rfl
  · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι]
    refine (congrArg (fun t => (coreSubcomplex (mapping N Z)).ι ≫ t) (ι₁_homotopyPre κ Z)).trans ?_
    rw [← precomposition_eq]
    rfl

private lemma weakEquivalence_of_homotopic (f : S ⟶ T) (g : T ⟶ S)
    (h₁ : ((toTop.map g).hom.comp (toTop.map f).hom).Homotopic (ContinuousMap.id _))
    (h₂ : ((toTop.map f).hom.comp (toTop.map g).hom).Homotopic (ContinuousMap.id _)) :
    WeakEquivalence f := by
  refine (isWeakHomotopyEquivalence_iff_bijective _).mpr ⟨?_, fun x n =>
    HomotopyGroup.mapOfEqMonoidHom_bijective_of_homotopyEquiv
      ⟨(toTop.map f).hom, (toTop.map g).hom, h₁, h₂⟩ n x⟩
  refine Function.bijective_iff_has_inverse.mpr
    ⟨TopCat.zerothHomotopyMap (toTop.map g), fun a => ?_, fun a => ?_⟩
  · obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
    exact Quotient.sound ⟨h₁.some.evalAt x⟩
  · obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
    exact Quotient.sound ⟨h₂.some.evalAt x⟩

private lemma precomposition_id (M Z : SSet.{u}) : precomposition (𝟙 M) Z = 𝟙 _ := by
  rw [precomposition_eq, pre_id]; rfl

private lemma precomposition_comp (f : M ⟶ N) (g : N ⟶ T) (Z : SSet.{u}) :
    precomposition (f ≫ g) Z = precomposition g Z ≫ precomposition f Z := by
  rw [precomposition_eq, precomposition_eq, precomposition_eq, pre_map]; rfl

/- Let `E : M ⟶ N` and `G : N ⟶ M` be maps of simplicial sets such that `𝟙 N` is homotopic through
equivalences to `G ≫ E`, and such that `E ≫ G` and `𝟙 M` are homotopic through equivalences to a
common map `e`. Then `E` is a categorical weak equivalence. -/
theorem categoricalWeakEquivalence_of_equivHomotopic (E : M ⟶ N) (G : N ⟶ M) (e : M ⟶ M)
    (h₁ : EquivHomotopic (E ≫ G) e) (h₂ : EquivHomotopic (𝟙 M) e)
    (h₃ : EquivHomotopic (𝟙 N) (G ≫ E)) : CategoricalWeakEquivalence E := by
  intro Z _
  have a := (h₁.nonempty_homotopy_core Z).some.homotopic_toTop.trans
    (h₂.nonempty_homotopy_core Z).some.homotopic_toTop.symm
  have b := (h₃.nonempty_homotopy_core Z).some.homotopic_toTop.symm
  rw [precomposition_comp, precomposition_id, coreMap_comp, coreMap_id,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at a b
  exact weakEquivalence_of_homotopic _ (coreMap (precomposition G Z)) b a

end core

end SSet
