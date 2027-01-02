/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.Points
public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.MVSquare

/-!
# Mayer–Vietoris for Nisnevich squares

A class vanishing on an open `O` and on an étale `W` whose off-diagonal points lie over `O` comes
from the fibre product of `O` and `W`, naturally in `W`.
-/

set_option backward.isDefEq.respectTransparency.types false

@[expose] public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Abelian
open TopologicalSpace

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

section

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {ℓ : ℕ} [Fact ℓ.Prime]

theorem restrictι_mono {U : X.left.ProEt} (N : ((toScheme X.left).obj U).Opens) :
    Mono (restrictι U N) :=
  mono_of_isOpenImmersion _ (inferInstanceAs (IsOpenImmersion N.ι))

theorem isOpenImmersion_restrictι {U : X.left.ProEt} (N : ((toScheme X.left).obj U).Opens) :
    IsOpenImmersion ((toScheme X.left).map (restrictι U N)) :=
  inferInstanceAs (IsOpenImmersion N.ι)

theorem range_restrictι {U : X.left.ProEt} (N : ((toScheme X.left).obj U).Opens) :
    Set.range ((toScheme X.left).map (restrictι U N)) = N :=
  Scheme.Opens.range_ι N

-- The lift of a morphism into an open subobject.
noncomputable def liftTo {U V : X.left.ProEt} (N : ((toScheme X.left).obj U).Opens) (f : V ⟶ U)
    (hf : Set.range ((toScheme X.left).map f) ⊆ N) : V ⟶ restrictObj U N :=
  liftOpen (restrictι U N) (isOpenImmersion_restrictι N) f (by rwa [range_restrictι])

@[simp]
theorem liftTo_fac {U V : X.left.ProEt} (N : ((toScheme X.left).obj U).Opens) (f : V ⟶ U)
    (hf : Set.range ((toScheme X.left).map f) ⊆ N) : liftTo N f hf ≫ restrictι U N = f :=
  liftOpen_fac _ _ _ _

theorem ext_restrictι {U V : X.left.ProEt} (N : ((toScheme X.left).obj U).Opens)
    {f₁ f₂ : V ⟶ restrictObj U N} (h : f₁ ≫ restrictι U N = f₂ ≫ restrictι U N) : f₁ = f₂ :=
  (restrictι_mono N).right_cancellation _ _ h

theorem map_liftTo_apply {U V : X.left.ProEt} (N : ((toScheme X.left).obj U).Opens) (f : V ⟶ U)
    (hf : Set.range ((toScheme X.left).map f) ⊆ N) (v : (toScheme X.left).obj V) :
    (toScheme X.left).map (restrictι U N) ((toScheme X.left).map (liftTo N f hf) v) =
      (toScheme X.left).map f v := by
  rw [← Scheme.Hom.comp_apply, ← Functor.map_comp, liftTo_fac]

theorem injective_restrictι {U : X.left.ProEt} (N : ((toScheme X.left).obj U).Opens) :
    Function.Injective ((toScheme X.left).map (restrictι U N)) :=
  have := isOpenImmersion_restrictι N
  ((toScheme X.left).map (restrictι U N)).isOpenEmbedding.injective

theorem mem_range_liftTo {U : X.left.ProEt} {O N : ((toScheme X.left).obj U).Opens} (hON : O ≤ N)
    (d : (toScheme X.left).obj (restrictObj U N))
    (hd : (toScheme X.left).map (restrictι U N) d ∈ O) :
    d ∈ Set.range ((toScheme X.left).map
      (liftTo N (restrictι U O) (by rw [range_restrictι]; exact hON))) := by
  refine ⟨⟨_, hd⟩, injective_restrictι N ?_⟩
  rw [map_liftTo_apply]
  rfl

-- The image of an open subset under an open map.
noncomputable def imgOpen {U W : X.left.ProEt} (g : W ⟶ U)
    (hg : IsOpenMap ((toScheme X.left).map g))
    (W₁ : ((toScheme X.left).obj W).Opens) : ((toScheme X.left).obj U).Opens :=
  ⟨(toScheme X.left).map g '' W₁, hg _ W₁.isOpen⟩

theorem range_restrictι_comp {U W : X.left.ProEt} (g : W ⟶ U)
    (hg : IsOpenMap ((toScheme X.left).map g)) (W₁ : ((toScheme X.left).obj W).Opens) :
    Set.range ((toScheme X.left).map (restrictι W W₁ ≫ g)) = imgOpen g hg W₁ := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(toScheme X.left).map (restrictι W W₁) x, x.2, ?_⟩
    rw [Functor.map_comp, Scheme.Hom.comp_apply]
  · rintro ⟨w', hw', rfl⟩
    refine ⟨⟨w', hw'⟩, ?_⟩
    rw [Functor.map_comp, Scheme.Hom.comp_apply]
    rfl

-- The Mayer–Vietoris square of `O` and the part `W₁` of `W`.
@[reducible] noncomputable def square {U W : X.left.ProEt} (g : W ⟶ U)
    (hg : IsOpenMap ((toScheme X.left).map g))
    (O : ((toScheme X.left).obj U).Opens) (hN : OffDiagIn X g O)
    (W₁ : ((toScheme X.left).obj W).Opens) : MVSquare X.left where
  D := restrictObj U (O ⊔ imgOpen g hg W₁)
  A := restrictObj U O
  B := restrictObj W W₁
  a := liftTo _ (restrictι U O) (by rw [range_restrictι]; exact le_sup_left)
  b := liftTo _ (restrictι W W₁ ≫ g) (by rw [range_restrictι_comp]; exact le_sup_right)
  isOpenImmersion_a := by
    have h := liftTo_fac (O ⊔ imgOpen g hg W₁) (restrictι U O)
      (by rw [range_restrictι]; exact le_sup_left)
    have h1 := isOpenImmersion_restrictι (O ⊔ imgOpen g hg W₁)
    have h2 : IsOpenImmersion ((toScheme X.left).map (liftTo _ (restrictι U O)
        (by rw [range_restrictι]; exact le_sup_left)) ≫
          (toScheme X.left).map (restrictι U (O ⊔ imgOpen g hg W₁))) := by
      rw [← Functor.map_comp, h]
      exact isOpenImmersion_restrictι O
    exact IsOpenImmersion.of_comp _ ((toScheme X.left).map (restrictι U (O ⊔ imgOpen g hg W₁)))
  isOpenMap_b := by
    intro V hV
    have h1 : (toScheme X.left).map (liftTo (O ⊔ imgOpen g hg W₁) (restrictι W W₁ ≫ g)
        (by rw [range_restrictι_comp]; exact le_sup_right)) '' V =
        (toScheme X.left).map (restrictι U (O ⊔ imgOpen g hg W₁)) ⁻¹'
          ((toScheme X.left).map (restrictι W W₁ ≫ g) '' V) := by
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv, (map_liftTo_apply _ _ _ v).symm⟩
      · rintro ⟨v, hv, hvy⟩
        refine ⟨v, hv, injective_restrictι _ ?_⟩
        rw [map_liftTo_apply, hvy]
    rw [h1]
    refine IsOpen.preimage (Scheme.Hom.continuous _) ?_
    have h2 := isOpenImmersion_restrictι W₁
    rw [Functor.map_comp, Scheme.Hom.comp_base, TopCat.coe_comp, Set.image_comp]
    exact hg _ (((toScheme X.left).map (restrictι W W₁)).isOpenEmbedding.isOpenMap _ hV)
  covers := by
    intro d
    have hd : (toScheme X.left).map (restrictι U (O ⊔ imgOpen g hg W₁)) d ∈
        O ⊔ imgOpen g hg W₁ := by
      rw [← SetLike.mem_coe, ← range_restrictι]
      exact ⟨d, rfl⟩
    rcases TopologicalSpace.Opens.mem_sup.1 hd with h | ⟨w₁, hw₁, e⟩
    · exact Or.inl (mem_range_liftTo le_sup_left d h)
    · refine Or.inr ⟨⟨w₁, hw₁⟩, injective_restrictι _ ?_⟩
      rw [map_liftTo_apply, ← e, Functor.map_comp, Scheme.Hom.comp_apply]
      rfl
  offDiag := by
    intro Z f₁ f₂ hf z
    have e : (f₁ ≫ restrictι W W₁) ≫ g = (f₂ ≫ restrictι W W₁) ≫ g := by
      rw [Category.assoc, Category.assoc,
        ← liftTo_fac (O ⊔ imgOpen g hg W₁) (restrictι W W₁ ≫ g)
          (by rw [range_restrictι_comp]; exact le_sup_right),
        ← Category.assoc, hf, Category.assoc]
    rcases hN (f₁ ≫ restrictι W W₁) (f₂ ≫ restrictι W W₁) e z with h | ⟨V, hzV, hV⟩
    · refine Or.inl (mem_range_liftTo le_sup_left _ ?_)
      rw [← Scheme.Hom.comp_apply, ← Functor.map_comp, Category.assoc, liftTo_fac,
        ← Category.assoc]
      exact h
    · refine Or.inr ⟨V, hzV, (restrictι_mono W₁).right_cancellation _ _ ?_⟩
      simpa only [Category.assoc] using hV

section SquareFacts

variable {U W : X.left.ProEt} (g : W ⟶ U) (hg : IsOpenMap ((toScheme X.left).map g))
  (O : ((toScheme X.left).obj U).Opens) (hN : OffDiagIn X g O)
    (W₁ : ((toScheme X.left).obj W).Opens)

theorem square_a_fac : (square g hg O hN W₁).a ≫ restrictι U (O ⊔ imgOpen g hg W₁) =
    restrictι U O := liftTo_fac _ _ (by rw [range_restrictι]; exact le_sup_left)

theorem square_b_fac : (square g hg O hN W₁).b ≫ restrictι U (O ⊔ imgOpen g hg W₁) =
    restrictι W W₁ ≫ g := liftTo_fac _ _ (by rw [range_restrictι_comp]; exact le_sup_right)

end SquareFacts

-- **Mayer–Vietoris.** A class on `U` vanishing on `O` and on an étale `W` whose off-diagonal points
-- lie over `O` is the image of a class `y` on `O ×_U W`; it vanishes near `O ∪ g(W'')` as soon as
-- `y` vanishes on `O ×_U W''`.
theorem mv_step {U W : X.left.ProEt} (hU : Good X U) (hW : Good X W)
    (g : W ⟶ U) (O : ((toScheme X.left).obj U).Opens) (hN : OffDiagIn X g O)
    (w : (toScheme X.left).obj W) {m : ℕ} (x : HH X ℓ U (m + 1))
    (hO : resH X ℓ (restrictι U O) x = 0) (hWx : resH X ℓ g x = 0)
    (hy : ∀ y : HH X ℓ (pullback (restrictι U O) g) m, ∃ W'' : ((toScheme X.left).obj W).Opens,
      w ∈ W'' ∧ resH X ℓ (pullback.map (restrictι U O) (restrictι W W'' ≫ g) (restrictι U O) g
        (𝟙 _) (restrictι W W'') (𝟙 _) (by simp) (by simp)) y = 0) :
    ∃ N : ((toScheme X.left).obj U).Opens, O ≤ N ∧ (toScheme X.left).map g w ∈ N ∧
      resH X ℓ (restrictι U N) x = 0 := by
  have hg : IsOpenMap ((toScheme X.left).map g) := by
    have h3 : (toScheme X.left).map g ≫ (U.hom : (toScheme X.left).obj U ⟶ X.left) = W.hom :=
      Over.w ((ProEt.forget X.left).map g)
    have hU1 : Etale (U.hom : (toScheme X.left).obj U ⟶ X.left) := hU.1
    have : Etale ((toScheme X.left).map g ≫ (U.hom : (toScheme X.left).obj U ⟶ X.left)) := by
      rw [h3]; exact hW.1
    have : Etale ((toScheme X.left).map g) :=
      MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) _
        (U.hom : (toScheme X.left).obj U ⟶ X.left) hU1 this
    exact ((toScheme X.left).map g).isOpenMap
  have hx₀a : res _ _ (square g hg O hN ⊤).a
    (resH X ℓ (restrictι U (O ⊔ imgOpen g hg ⊤)) x) = 0 := by
    rw [← res_comp, square_a_fac]
    exact hO
  have hx₀b : res _ _ (square g hg O hN ⊤).b
    (resH X ℓ (restrictι U (O ⊔ imgOpen g hg ⊤)) x) = 0 := by
    rw [← res_comp, square_b_fac, res_comp]
    exact (congrArg _ hWx).trans (map_zero _)
  obtain ⟨y₀, hy₀⟩ := (square g hg O hN ⊤).exists_connect_eq _ _ hx₀a hx₀b
  let sTop : W ⟶ restrictObj W ⊤ := liftTo ⊤ (𝟙 W) (fun _ _ ↦ trivial)
  have hsTop : sTop ≫ restrictι W ⊤ = 𝟙 W := liftTo_fac _ _ _
  have hψ : pullback.fst (restrictι U O) g ≫ (square g hg O hN ⊤).a =
      (pullback.snd (restrictι U O) g ≫ sTop) ≫ (square g hg O hN ⊤).b := by
    apply ext_restrictι (O ⊔ imgOpen g hg ⊤)
    rw [Category.assoc, Category.assoc, Category.assoc, square_a_fac, square_b_fac,
      ← Category.assoc sTop, hsTop, Category.id_comp, pullback.condition]
  let ψ₀ : pullback (restrictι U O) g ⟶ pullback (square g hg O hN ⊤).a (square g hg O hN ⊤).b :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ sTop) hψ
  obtain ⟨W'', hwW'', hW''⟩ := hy (res _ _ ψ₀ y₀)
  have hNN₀ : O ⊔ imgOpen g hg W'' ≤ O ⊔ imgOpen g hg ⊤ :=
    sup_le_sup_left (fun u ⟨w', _, e⟩ ↦ ⟨w', trivial, e⟩) O
  refine ⟨O ⊔ imgOpen g hg W'', le_sup_left,
    TopologicalSpace.Opens.mem_sup.2 (Or.inr ⟨w, hwW'', rfl⟩), ?_⟩
  -- the morphism of squares
  let d₀ : restrictObj U (O ⊔ imgOpen g hg W'') ⟶ restrictObj U (O ⊔ imgOpen g hg ⊤) :=
    liftTo _ (restrictι U (O ⊔ imgOpen g hg W'')) (by rw [range_restrictι]; exact hNN₀)
  have hd₀ : d₀ ≫ restrictι U (O ⊔ imgOpen g hg ⊤) = restrictι U (O ⊔ imgOpen g hg W'') :=
    liftTo_fac _ _ _
  let β₀ : restrictObj W W'' ⟶ restrictObj W ⊤ := liftTo ⊤ (restrictι W W'') (fun _ _ ↦ trivial)
  have hβ₀ : β₀ ≫ restrictι W ⊤ = restrictι W W'' := liftTo_fac _ _ _
  let φ : MVSquare.Hom (square g hg O hN W'') (square g hg O hN ⊤) :=
    { d := d₀
      α := 𝟙 _
      β := β₀
      wa := by
        apply ext_restrictι (O ⊔ imgOpen g hg ⊤)
        rw [Category.assoc, Category.assoc, hd₀, square_a_fac, Category.id_comp, square_a_fac]
      wb := by
        apply ext_restrictι (O ⊔ imgOpen g hg ⊤)
        rw [Category.assoc, Category.assoc, hd₀, square_b_fac, square_b_fac, ← Category.assoc,
          hβ₀] }
  have h1 := MVSquare.res_connect φ (contSheaf X.left (ZMod ℓ)) y₀
  have h2 : res _ _ φ.d (resH X ℓ (restrictι U (O ⊔ imgOpen g hg ⊤)) x) =
      resH X ℓ (restrictι U (O ⊔ imgOpen g hg W'')) x := by
    change res _ _ d₀ _ = _
    rw [← res_comp, hd₀]
  -- the class `y₀` vanishes on the small square
  have hχ : pullback.fst (square g hg O hN W'').a (square g hg O hN W'').b ≫ restrictι U O =
      pullback.snd (square g hg O hN W'').a (square g hg O hN W'').b ≫ (restrictι W W'' ≫ g) := by
    rw [← square_a_fac g hg O hN W'', ← square_b_fac g hg O hN W'', ← Category.assoc,
      pullback.condition, Category.assoc]
  let χ := pullback.lift _ _ hχ
  have h3 : pullback.map (square g hg O hN W'').a (square g hg O hN W'').b
      (square g hg O hN ⊤).a (square g hg O hN ⊤).b φ.α φ.β φ.d φ.wa φ.wb =
      χ ≫ pullback.map (restrictι U O) (restrictι W W'' ≫ g) (restrictι U O) g
        (𝟙 _) (restrictι W W'') (𝟙 _) (by simp) (by simp) ≫ ψ₀ := by
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, ψ₀, pullback.lift_fst, χ, pullback.lift_fst_assoc, φ]
    · simp only [Category.assoc, ψ₀, pullback.lift_snd, χ, φ, pullback.lift_snd_assoc]
      congr 1
      apply ext_restrictι ⊤
      rw [hβ₀, Category.assoc, hsTop, Category.comp_id]
  have h4 : res _ _ (pullback.map (square g hg O hN W'').a (square g hg O hN W'').b
      (square g hg O hN ⊤).a (square g hg O hN ⊤).b φ.α φ.β φ.d φ.wa φ.wb) y₀ = 0 := by
    rw [h3, res_comp, res_comp]
    exact (congrArg _ hW'').trans (map_zero _)
  rw [← h2, ← hy₀, h1, h4]
  exact connect_zero _




end

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
