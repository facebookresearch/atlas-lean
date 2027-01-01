/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.FiberwiseEquiv
public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Levelled

/-!
# Maps with natural homotopies between simplices over the same simplex

A map of simplicial sets which is surjective on simplices, with natural homotopies over the target
between any two simplices having the same image, realizes to a homotopy equivalence.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory

namespace SSet

open BasePullback

/-- Maps homotopic to an equivalence are equivalences. -/
private lemma RealizationEquiv.of_homotopic {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : (toTop.map f).hom.Homotopic (toTop.map g).hom) (hg : RealizationEquiv g) :
    RealizationEquiv f := by
  obtain ⟨e, he⟩ := hg
  rw [← he] at h
  exact ⟨⟨(toTop.map f).hom, e.invFun, (ContinuousMap.Homotopic.comp (.refl _) h).trans e.left_inv,
    (ContinuousMap.Homotopic.comp h (.refl _)).trans e.right_inv⟩, rfl⟩

/-- The map at one end of a simplicial homotopy realizes to a homotopy equivalence if and only if
the map at the other end does. -/
lemma RealizationEquiv.end_iff {X Y : SSet.{u}} (H : X ⊗ Δ[1] ⟶ Y) :
    RealizationEquiv (ι₀ ≫ H) ↔ RealizationEquiv (ι₁ ≫ H) :=
  have h := Realization.realizingHomotopic _ _ H rfl rfl
  ⟨.of_homotopic h.symm, .of_homotopic h⟩

/-- **Two out of six.** Let `f`, `g` and `h` be composable maps of simplicial sets. If `f ≫ g` and
`g ≫ h` realize to homotopy equivalences, then so does `g`. -/
lemma RealizationEquiv.of_two_of_six {W X Y Z : SSet.{u}} {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z}
    (hfg : RealizationEquiv (f ≫ g)) (hgh : RealizationEquiv (g ≫ h)) : RealizationEquiv g := by
  obtain ⟨a, ha⟩ := hfg
  obtain ⟨b, hb⟩ := hgh
  let G := (toTop.map g).hom
  let r : C(toTop.obj Y, toTop.obj X) := (toTop.map f).hom.comp a.invFun
  let l : C(toTop.obj Y, toTop.obj X) := b.invFun.comp (toTop.map h).hom
  have hr : (G.comp r).Homotopic (.id _) := by
    have e : G.comp r = a.toFun.comp a.invFun := by rw [ha, Functor.map_comp]; rfl
    rw [e]; exact a.right_inv
  have hl : (l.comp G).Homotopic (.id _) := by
    have e : l.comp G = b.invFun.comp b.toFun := by rw [hb, Functor.map_comp]; rfl
    rw [e]; exact b.left_inv
  have hrl : r.Homotopic l := by
    have h1 : (l.comp (G.comp r)).Homotopic l := by
      simpa using ContinuousMap.Homotopic.comp (.refl l) hr
    have h2 : ((l.comp G).comp r).Homotopic r := by
      simpa using ContinuousMap.Homotopic.comp hl (.refl r)
    exact h2.symm.trans h1
  exact ⟨⟨G, r, (ContinuousMap.Homotopic.comp hrl (.refl G)).trans hl, hr⟩, rfl⟩

/-- Let `f` and `g` be maps of simplicial sets with `f ≫ e = g ≫ e` for a map `e` which realizes to
a homotopy equivalence. Then `f` and `g` realize to homotopic maps. -/
lemma RealizationEquiv.homotopic_of_comp_eq {X Y Z : SSet.{u}} {f g : X ⟶ Y} {e : Y ⟶ Z}
    (he : RealizationEquiv e) (h : f ≫ e = g ≫ e) :
    (toTop.map f).hom.Homotopic (toTop.map g).hom := by
  obtain ⟨a, ha⟩ := he
  have key (f : X ⟶ Y) : (a.invFun.comp (toTop.map (f ≫ e)).hom).Homotopic (toTop.map f).hom := by
    have e1 : a.invFun.comp (toTop.map (f ≫ e)).hom =
        (a.invFun.comp a.toFun).comp (toTop.map f).hom := by rw [ha, Functor.map_comp]; rfl
    rw [e1]
    simpa using ContinuousMap.Homotopic.comp a.left_inv (.refl (toTop.map f).hom)
  exact (key f).symm.trans (h ▸ key g)

/-- Let `s : A ⟶ P` be a map of simplicial sets with a retraction `r`. If there is a simplicial
homotopy from the identity of `P` to `r ≫ s`, then `s` realizes to a homotopy equivalence. -/
lemma realizationEquiv_of_homotopy {A P : SSet.{u}} (s : A ⟶ P) (r : P ⟶ A) (hs : s ≫ r = 𝟙 A)
    (H : P ⊗ Δ[1] ⟶ P) (h₀ : ι₀ ≫ H = 𝟙 P) (h₁ : ι₁ ≫ H = r ≫ s) :
    RealizationEquiv s :=
  realizationEquiv_of_zigzag s r (r ≫ s) hs H (fst _ _ ≫ r ≫ s) h₀ h₁ rfl rfl

/-- **Mixing simplices.** Let `π : E ⟶ B` be a map of simplicial sets which is surjective on
simplices. Suppose given, for all simplices `z` and `z'` of `E` with the same image and every
simplex `χ` of `Δ[1]` of the same dimension, a simplex of `E` with the same image, equal to `z` if
all vertices of `χ` are zero and to `z'` if they are all one, in a way compatible with the
simplicial operators. Then `π` realizes to a homotopy equivalence. -/
theorem realizationEquiv_of_mixing {E B : SSet.{u}} (π : E ⟶ B)
    (lift : ∀ {k : ℕ} (τ : B _⦋k⦌), ∃ z : E _⦋k⦌, π.app _ z = τ)
    (M : ∀ {k : ℕ} (z z' : E _⦋k⦌), π.app _ z = π.app _ z' → (Δ[1] : SSet.{u}) _⦋k⦌ → E _⦋k⦌)
    (hπ : ∀ {k : ℕ} (z z' : E _⦋k⦌) (h) (χ), π.app _ (M z z' h χ) = π.app _ z)
    (h₀ : ∀ {k : ℕ} (z z' : E _⦋k⦌) (h) (χ : (Δ[1] : SSet.{u}) _⦋k⦌), (∀ i, χ i = 0) →
      M z z' h χ = z)
    (h₁ : ∀ {k : ℕ} (z z' : E _⦋k⦌) (h) (χ : (Δ[1] : SSet.{u}) _⦋k⦌), (∀ i, χ i = 1) →
      M z z' h χ = z')
    (nat : ∀ {k l : ℕ} (θ : ⦋l⦌ ⟶ ⦋k⦌) (z z' : E _⦋k⦌) (h) (h') (χ),
      E.map θ.op (M z z' h χ) =
        M (E.map θ.op z) (E.map θ.op z') h' ((Δ[1] : SSet.{u}).map θ.op χ)) :
    RealizationEquiv π := by
  refine realizationEquiv_of_contractible_parts π fun n σ => ?_
  obtain ⟨ε, hε⟩ := lift (yonedaEquiv σ)
  let T := pullback π σ
  have w : yonedaEquiv.symm ε ≫ π = σ := by
    rw [yonedaEquiv_symm_comp, hε, Equiv.symm_apply_apply]
  let s : Δ[n] ⟶ T := pullback.lift (yonedaEquiv.symm ε) (𝟙 _) (by rw [w, Category.id_comp])
  let f : T ⟶ E := pullback.fst π σ
  let g : T ⟶ E := pullback.snd π σ ≫ yonedaEquiv.symm ε
  have hfg : f ≫ π = g ≫ π := by
    change pullback.fst π σ ≫ π = (pullback.snd π σ ≫ yonedaEquiv.symm ε) ≫ π
    rw [Category.assoc, w, pullback.condition]
  have hfg' {k : ℕ} (t : T _⦋k⦌) : π.app _ (f.app _ t) = π.app _ (g.app _ t) :=
    congr($hfg |>.app _ t)
  have hσ {k : ℕ} (t : T _⦋k⦌) (χ) : π.app _ (M (f.app _ t) (g.app _ t) (hfg' t) χ) =
      σ.app _ ((pullback.snd π σ).app _ t) :=
    (hπ _ _ _ _).trans congr($(pullback.condition (f := π) (g := σ)) |>.app _ t)
  let H₀ {k : ℕ} (t : T _⦋k⦌) (χ : (Δ[1] : SSet.{u}) _⦋k⦌) : T _⦋k⦌ :=
    pt π σ (M (f.app _ t) (g.app _ t) (hfg' t) χ) ((pullback.snd π σ).app _ t) (hσ t χ)
  have hH₁ {k : ℕ} (t : T _⦋k⦌) (χ) : (pullback.fst π σ).app _ (H₀ t χ) =
      M (f.app _ t) (g.app _ t) (hfg' t) χ := fst_pt _ _ _ _ _
  have hH₂ {k : ℕ} (t : T _⦋k⦌) (χ) : (pullback.snd π σ).app _ (H₀ t χ) =
      (pullback.snd π σ).app _ t := snd_pt _ _ _ _ _
  have M_congr {k : ℕ} {z z' w w' : E _⦋k⦌} (h₁ : z = w) (h₂ : z' = w') (h) (h') (χ) :
      M z z' h χ = M w w' h' χ := by subst h₁ h₂; rfl
  let H : T ⊗ Δ[1] ⟶ T :=
    { app := fun k => ↾fun x => H₀ (k := k.unop.len) x.1 x.2
      naturality := fun k l θ => by
        obtain ⟨⟨k⟩⟩ := k
        obtain ⟨⟨l⟩⟩ := l
        refine ConcreteCategory.hom_ext _ _ fun x => pt_ext π σ ?_ ?_
        · refine (hH₁ (T.map θ x.1) ((Δ[1] : SSet.{u}).map θ x.2)).trans ?_
          refine Eq.trans ?_ (NatTrans.naturality_apply (pullback.fst π σ) θ (H₀ x.1 x.2)).symm
          rw [hH₁]
          have h1 := NatTrans.naturality_apply f θ x.1
          have h2 := NatTrans.naturality_apply g θ x.1
          have h3 : π.app _ (E.map θ (f.app _ x.1)) = π.app _ (E.map θ (g.app _ x.1)) := by
            rw [← h1, ← h2]; exact hfg' _
          exact (M_congr h1 h2 _ h3 _).trans (nat θ.unop _ _ _ h3 x.2).symm
        · refine (hH₂ (T.map θ x.1) ((Δ[1] : SSet.{u}).map θ x.2)).trans ?_
          refine Eq.trans ?_ (NatTrans.naturality_apply (pullback.snd π σ) θ (H₀ x.1 x.2)).symm
          rw [hH₂]
          exact NatTrans.naturality_apply (pullback.snd π σ) θ x.1 }
  have hs₁ : s ≫ pullback.fst π σ = yonedaEquiv.symm ε := pullback.lift_fst _ _ _
  have hs₂ : s ≫ pullback.snd π σ = 𝟙 _ := pullback.lift_snd _ _ _
  have h0 : ι₀ ≫ H = 𝟙 T := by
    refine hom_ext_deg fun k t => pt_ext _ _ ?_ ?_
    · exact (hH₁ t _).trans (h₀ _ _ _ _ fun i => rfl)
    · exact hH₂ t _
  have h1 : ι₁ ≫ H = pullback.snd π σ ≫ s := by
    refine hom_ext_deg fun k t => pt_ext _ _ ?_ ?_
    · refine (hH₁ t _).trans ((h₁ _ _ _ _ fun i => rfl).trans ?_)
      exact congr($hs₁ |>.app _ ((pullback.snd π σ).app _ t)).symm
    · refine (hH₂ t _).trans ?_
      exact congr($hs₂ |>.app _ ((pullback.snd π σ).app _ t)).symm
  exact (realizationEquiv_of_homotopy s (pullback.snd π σ) hs₂ H h0 h1).contractibleSpace'

end SSet
