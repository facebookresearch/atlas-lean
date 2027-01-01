/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SphericalTwists.TensorIdeal
public import MathlibExt.AlgebraicGeometry.SphericalTwists.FlatBaseChange

/-!
# The kernel of the restriction of a pullback to a closed section

For a closed section `s` of a morphism of schemes `q : Y ⟶ X` with ideal sheaf `I`, the kernel of
`q^* M ⟶ s_* M` is `q^* M ⊗ I` when `q^* M` is flat (`isIso_kM`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
  TopologicalSpace AlgebraicGeometry TensorProduct

universe u

namespace MathlibExt.AlgebraicGeometry.IdealComparison

open TensorSheaf UnitComparison SectionMap PullbackSections KernelFunctor PullbackStalk TensorIdeal
  SectionExt

noncomputable section

variable {X Y : Scheme.{u}} (q : Y ⟶ X) (s : X ⟶ Y) (hs : s ≫ q = 𝟙 X)

-- The restriction of functions.
abbrev eS : OO Y ⟶ (Scheme.Modules.pushforward s).obj (OO X) :=
  SheafOfModules.unitToPushforwardObjUnit s.toRingCatSheafHom

-- The ideal sheaf.
abbrev IS : Y.Modules := kernel (eS s)

-- The inclusion of the ideal sheaf.
abbrev ιS : IS s ⟶ OO Y := kernel.ι (eS s)

lemma exists_IS (W : Y.Opens) (a : Γ(Y, W)) (h : s.app W a = 0) :
    ∃ i : Γ(IS s, W), (ιS s).app W i = a := by
  let φ : Zf W ⟶ OO Y := (secEquiv W (OO Y)).symm a
  have hφ : secEquiv W (OO Y) φ = a := Equiv.apply_symm_apply _ _
  have h1 : φ ≫ eS s = 0 := by
    apply (secEquiv W _).injective
    rw [secEquiv_comp, hφ, secEquiv_eq]
    exact h
  refine ⟨secEquiv W _ (kernel.lift _ φ h1), ?_⟩
  rw [← secEquiv_comp, kernel.lift_ι]
  exact hφ

lemma app_ιS (W : Y.Opens) (i : Γ(IS s, W)) :
    s.app W (show Γ(Y, W) from (ιS s).app W i) = 0 :=
  congr($(congrArg (fun c => Scheme.Modules.Hom.app c W) (kernel.condition (eS s))) i)

variable (M : X.Modules)

-- The pullback.
abbrev NN : Y.Modules := (Scheme.Modules.pullback q).obj M

-- The restriction.
abbrev rr : NN q M ⟶ (Scheme.Modules.pushforward s).obj M := (rmap q s hs).app M

lemma μ_rr : μ (ιS s) (NN q M) ≫ rr q s hs M = 0 := by
  apply μ_comp_zero
  intro W n i
  have h1 : (show Γ(Y, W) from (ιS s).app W i) • (rr q s hs M).app W n =
      (show Γ(M, s ⁻¹ᵁ W) from s.app W (show Γ(Y, W) from (ιS s).app W i) •
        (show Γ(M, s ⁻¹ᵁ W) from (rr q s hs M).app W n)) := rfl
  rw [h1, app_ιS]
  exact zero_smul Γ(X, s ⁻¹ᵁ W) (show Γ(M, s ⁻¹ᵁ W) from (rr q s hs M).app W n)

-- The comparison map.
def kM : ((tB Y).obj (NN q M)).obj (IS s) ⟶ (kerF (rmap q s hs)).obj M :=
  kerLift (rmap q s hs) (μ (ιS s) (NN q M)) (μ_rr q s hs M)

lemma kM_ι : kM q s hs M ≫ (kerι (rmap q s hs)).app M = μ (ιS s) (NN q M) := kerLift_ι _ _ _

-- The sum of a pulled back section and a section in the image of the ideal.
def spl {U : X.Opens} {W : Y.Opens} (h : W ≤ q ⁻¹ᵁ U) (m : Γ(M, U))
    (t : Γ(((tB Y).obj (NN q M)).obj (IS s), W)) : Γ(NN q M, W) :=
  pull q h M m + (μ (ιS s) (NN q M)).app W t

lemma spl_res {U U' : X.Opens} {W W' : Y.Opens} (h : W ≤ q ⁻¹ᵁ U) (h' : W' ≤ q ⁻¹ᵁ U')
    (i : U' ≤ U) (j : W' ≤ W) (m : Γ(M, U)) (t : Γ(((tB Y).obj (NN q M)).obj (IS s), W)) :
    (NN q M).presheaf.map (homOfLE j).op (spl q s M h m t) =
      spl q s M h' (M.presheaf.map (homOfLE i).op m)
        ((((tB Y).obj (NN q M)).obj (IS s)).presheaf.map (homOfLE j).op t) := by
  refine (map_add _ _ _).trans (congrArg₂ (· + ·) (FlatBaseChange.pull_res q h h' i j M m) ?_)
  exact congr($((μ (ιS s) (NN q M)).mapPresheaf.naturality (homOfLE j).op) t).symm

lemma germ_spl {U U' : X.Opens} {W W' : Y.Opens} (h : W ≤ q ⁻¹ᵁ U) (h' : W' ≤ q ⁻¹ᵁ U')
    (i : U' ≤ U) (j : W' ≤ W) (y : Y) (hy : y ∈ W') (m : Γ(M, U))
    (t : Γ(((tB Y).obj (NN q M)).obj (IS s), W)) :
    (NN q M).presheaf.germ W' y hy (spl q s M h' (M.presheaf.map (homOfLE i).op m)
        ((((tB Y).obj (NN q M)).obj (IS s)).presheaf.map (homOfLE j).op t)) =
      (NN q M).presheaf.germ W y (j hy) (spl q s M h m t) := by
  rw [← spl_res q s M h h' i j]
  exact (NN q M).presheaf.germ_res_apply (homOfLE j) y hy _

include hs in
-- Restricting a pulled back function to the section restricts the function.
lemma appLE_app {W₂ : Y.Opens} {U₂ : X.Opens} (h₂ : W₂ ≤ q ⁻¹ᵁ U₂) :
    q.appLE U₂ W₂ h₂ ≫ s.app W₂ = X.presheaf.map (homOfLE (pre_le q s hs h₂)).op := by
  have h1 : ∀ (f : X ⟶ X) (hf : f = 𝟙 X) (U V : X.Opens) (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ U),
      f.appLE U V e = X.presheaf.map (homOfLE e').op := by
    rintro _ rfl U V e e'
    rw [Scheme.Hom.appLE, Scheme.Hom.id_app]
    exact Category.id_comp _
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  exact h1 _ hs _ _ _ _

include hs in
lemma app_sub_eq_zero {W₁ W₂ : Y.Opens} {U₂ : X.Opens} (a : Γ(Y, W₁)) (i₂ : W₂ ≤ W₁)
    (j : U₂ ≤ s ⁻¹ᵁ W₁) (h₂ : W₂ ≤ q ⁻¹ᵁ U₂) :
    s.app W₂ (Y.presheaf.map (homOfLE i₂).op a -
      q.appLE U₂ W₂ h₂ (X.presheaf.map (homOfLE j).op (s.app W₁ a))) = 0 := by
  have h4 := congr($(appLE_app q s hs h₂) (X.presheaf.map (homOfLE j).op (s.app W₁ a)))
  have h5 := congr($(s.naturality (homOfLE i₂).op) a)
  rw [map_sub, sub_eq_zero]
  refine h5.trans (Eq.trans ?_ h4.symm)
  exact congr($((X.presheaf.map_comp (homOfLE j).op (homOfLE (pre_le q s hs h₂)).op))
    (s.app W₁ a))

include hs in
-- Every germ of the pullback at a point of the section is the sum of a pulled back germ and a germ
-- in the image of the ideal.
lemma exists_split (x : X) (g : (NN q M).presheaf.stalk (s x)) :
    ∃ (U : X.Opens) (W : Y.Opens) (hW : s x ∈ W) (h : W ≤ q ⁻¹ᵁ U) (m : Γ(M, U))
      (t : Γ(((tB Y).obj (NN q M)).obj (IS s), W)),
      (NN q M).presheaf.germ W (s x) hW (spl q s M h m t) = g := by
  have hx : q (s x) = x := by
    rw [← Scheme.Hom.comp_apply, hs]
    rfl
  let S : Submodule (Y.presheaf.stalk (s x)) ((NN q M).presheaf.stalk (s x)) :=
    { carrier := {g | ∃ (U : X.Opens) (W : Y.Opens) (hW : s x ∈ W) (h : W ≤ q ⁻¹ᵁ U) (m : Γ(M, U))
        (t : Γ(((tB Y).obj (NN q M)).obj (IS s), W)),
        (NN q M).presheaf.germ W (s x) hW (spl q s M h m t) = g}
      zero_mem' := ⟨⊤, ⊤, trivial, le_rfl, 0, 0, by
        simp only [spl, map_zero, add_zero]⟩
      add_mem' := by
        rintro _ _ ⟨U₁, W₁, hW₁, h₁, m₁, t₁, rfl⟩ ⟨U₂, W₂, hW₂, h₂, m₂, t₂, rfl⟩
        have h : W₁ ⊓ W₂ ≤ q ⁻¹ᵁ (U₁ ⊓ U₂) := fun z hz => ⟨h₁ hz.1, h₂ hz.2⟩
        refine ⟨U₁ ⊓ U₂, W₁ ⊓ W₂, ⟨hW₁, hW₂⟩, h, M.presheaf.map (homOfLE inf_le_left).op m₁ +
          M.presheaf.map (homOfLE inf_le_right).op m₂,
          (((tB Y).obj (NN q M)).obj (IS s)).presheaf.map (homOfLE inf_le_left).op t₁ +
            (((tB Y).obj (NN q M)).obj (IS s)).presheaf.map (homOfLE inf_le_right).op t₂, ?_⟩
        rw [← germ_spl q s M h₁ h inf_le_left inf_le_left (s x) ⟨hW₁, hW₂⟩ m₁ t₁,
          ← germ_spl q s M h₂ h inf_le_right inf_le_right (s x) ⟨hW₁, hW₂⟩ m₂ t₂, ← map_add]
        congr 1
        simp only [spl, map_add]
        abel
      smul_mem' := by
        rintro r _ ⟨U, W, hW, h, m, t, rfl⟩
        obtain ⟨W₁, hW₁, a, rfl⟩ := Y.presheaf.exists_germ_eq r
        let U₂ : X.Opens := U ⊓ s ⁻¹ᵁ W₁
        let W₂ : Y.Opens := (W ⊓ W₁) ⊓ q ⁻¹ᵁ U₂
        have hx₂ : s x ∈ W₂ := by
          refine ⟨⟨hW, hW₁⟩, ?_⟩
          change q (s x) ∈ U₂
          refine ⟨h hW, ?_⟩
          rw [hx]
          exact hW₁
        have h₂ : W₂ ≤ q ⁻¹ᵁ U₂ := inf_le_right
        have i₁ : W₂ ≤ W := inf_le_left.trans inf_le_left
        have i₂ : W₂ ≤ W₁ := inf_le_left.trans inf_le_right
        let a₂ : Γ(Y, W₂) := Y.presheaf.map (homOfLE i₂).op a
        let c : Γ(X, U₂) := X.presheaf.map (homOfLE inf_le_right).op (s.app W₁ a)
        let b : Γ(Y, W₂) := a₂ - q.appLE U₂ W₂ h₂ c
        have hb : s.app W₂ b = 0 := app_sub_eq_zero q s hs a i₂ inf_le_right h₂
        obtain ⟨i, hi⟩ := exists_IS s W₂ b hb
        let m₂ : Γ(M, U₂) := M.presheaf.map (homOfLE inf_le_left).op m
        let t₂ := (((tB Y).obj (NN q M)).obj (IS s)).presheaf.map (homOfLE i₁).op t
        obtain ⟨t', ht'⟩ := exists_μ (ιS s) (NN q M) W₂ (pull q h₂ M m₂) i
        have ht'' : (μ (ιS s) (NN q M)).app W₂ t' = b • pull q h₂ M m₂ := by
          rw [ht']
          exact congrArg (· • pull q h₂ M m₂) hi
        refine ⟨U₂, W₂, hx₂, h₂, c • m₂, t' + a₂ • t₂, ?_⟩
        rw [← germ_spl q s M h h₂ inf_le_left i₁ (s x) hx₂ m t,
          ← Y.presheaf.germ_res_apply (homOfLE i₂) (s x) hx₂ a]
        refine Eq.trans ?_ (Scheme.Modules.germ_smul (NN q M) (s x) W₂ hx₂ a₂ (spl q s M h₂ m₂ t₂))
        congr 1
        rw [spl, spl, pull_smul, map_add, ht'', Scheme.Modules.Hom.app_smul, smul_add, sub_smul]
        abel }
  have hS : (⊤ : Submodule _ _) ≤ S := by
    rw [← span_pullbackStalkMap q (s x) M, Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    obtain ⟨U, hU, m, rfl⟩ := M.presheaf.exists_germ_eq z
    refine ⟨U, q ⁻¹ᵁ U, hU, le_rfl, m, 0, ?_⟩
    rw [pullbackStalkMap_germ, spl, map_zero, add_zero]
    congr 1
    exact congr($((NN q M).presheaf.map_id _) _)
  exact hS (Submodule.mem_top : g ∈ ⊤)

include hs in
-- Local form.
lemma exists_split_section {V : Y.Opens} (n : Γ(NN q M, V)) (x : X) (hx : s x ∈ V) :
    ∃ (U : X.Opens) (W : Y.Opens) (hWV : W ≤ V) (_ : s x ∈ W) (h : W ≤ q ⁻¹ᵁ U) (m : Γ(M, U))
      (t : Γ(((tB Y).obj (NN q M)).obj (IS s), W)),
      (NN q M).presheaf.map (homOfLE hWV).op n = spl q s M h m t := by
  obtain ⟨U, W, hW, h, m, t, ht⟩ := exists_split q s hs M x ((NN q M).presheaf.germ V (s x) hx n)
  obtain ⟨W', hW', i, j, hij⟩ := (NN q M).presheaf.germ_eq (s x) hW hx _ _ ht
  refine ⟨U, W', leOfHom j, hW', (leOfHom i).trans h, M.presheaf.map (homOfLE le_rfl).op m,
    (((tB Y).obj (NN q M)).obj (IS s)).presheaf.map (homOfLE (leOfHom i)).op t, ?_⟩
  rw [← spl_res q s M h ((leOfHom i).trans h) le_rfl (leOfHom i)]
  exact hij.symm

-- The comparison map is an epimorphism.
lemma epi_kM [IsClosedImmersion s] : Epi (kM q s hs M) := by
  refine (Scheme.Modules.Hom.epi_iff_locallySurjective _).2 fun V t y hy => ?_
  let n : Γ(NN q M, V) := ((kerι (rmap q s hs)).app M).app V t
  have hn : (rr q s hs M).app V n = 0 :=
    congr($(congrArg (fun c => Scheme.Modules.Hom.app c V) (kerι_r (rmap q s hs) M)) t)
  suffices h : ∃ (W : Y.Opens) (i : W ≤ V) (_ : y ∈ W)
      (t' : Γ(((tB Y).obj (NN q M)).obj (IS s), W)),
      (μ (ιS s) (NN q M)).app W t' = (NN q M).presheaf.map (homOfLE i).op n by
    obtain ⟨W, i, hyW, t', ht'⟩ := h
    refine ⟨W, i, hyW, t', ?_⟩
    apply injective_app_of_mono ((kerι (rmap q s hs)).app M) W
    refine Eq.trans ?_ (ht'.trans ?_)
    · exact congr($(congrArg (fun c => Scheme.Modules.Hom.app c W) (kM_ι q s hs M)) t')
    · exact congr($(((kerι (rmap q s hs)).app M).mapPresheaf.naturality (homOfLE i).op) t).symm
  by_cases hys : y ∈ Set.range s
  · obtain ⟨x, rfl⟩ := hys
    obtain ⟨U, W, hWV, hxW, h, m, t', ht'⟩ := exists_split_section q s hs M n x hy
    have hx : q (s x) = x := by
      rw [← Scheme.Hom.comp_apply, hs]
      rfl
    have h1 : (rr q s hs M).app W ((NN q M).presheaf.map (homOfLE hWV).op n) = 0 := by
      have h2 := congr($((rr q s hs M).mapPresheaf.naturality (homOfLE hWV).op) n)
      refine h2.trans ?_
      refine (congrArg (((Scheme.Modules.pushforward s).obj M).presheaf.map (homOfLE hWV).op)
        hn).trans (map_zero _)
    have h3 : (rr q s hs M).app W ((μ (ιS s) (NN q M)).app W t') = 0 :=
      congr($(congrArg (fun c => Scheme.Modules.Hom.app c W) (μ_rr q s hs M)) t')
    have h4 : M.presheaf.map (homOfLE (pre_le q s hs h)).op m = 0 := by
      rw [← rmap_pull q s hs h M m]
      rw [ht', spl, map_add, h3, add_zero] at h1
      exact h1
    let W' : Y.Opens := W ⊓ q ⁻¹ᵁ (s ⁻¹ᵁ W)
    have hW' : s x ∈ W' := ⟨hxW, by
      change q (s x) ∈ s ⁻¹ᵁ W
      rw [hx]
      exact hxW⟩
    refine ⟨W', inf_le_left.trans hWV, hW',
      (((tB Y).obj (NN q M)).obj (IS s)).presheaf.map (homOfLE inf_le_left).op t', ?_⟩
    have h5 : (NN q M).presheaf.map (homOfLE (inf_le_left.trans hWV : W' ≤ V)).op n =
        (NN q M).presheaf.map (homOfLE (inf_le_left : W' ≤ W)).op
          ((NN q M).presheaf.map (homOfLE hWV).op n) :=
      congr($((NN q M).presheaf.map_comp (homOfLE hWV).op
        (homOfLE (inf_le_left : W' ≤ W)).op) n)
    rw [h5, ht', spl_res q s M h (inf_le_right : W' ≤ q ⁻¹ᵁ (s ⁻¹ᵁ W)) (pre_le q s hs h)
      inf_le_left, h4, spl, map_zero, zero_add]
  · let W : Y.Opens := V ⊓ offO s
    have h1 : s.app W (1 : Γ(Y, W)) = 0 :=
      eq_of_forall_notMem (OO X) (notMem_pre_offO s inf_le_right) _ _
    obtain ⟨i, hi⟩ := exists_IS s W 1 h1
    obtain ⟨t', ht'⟩ := exists_μ (ιS s) (NN q M) W
      ((NN q M).presheaf.map (homOfLE inf_le_left).op n) i
    refine ⟨W, inf_le_left, ⟨hy, hys⟩, t', ht'.trans ?_⟩
    refine (congrArg (fun a : Γ(Y, W) => a • (NN q M).presheaf.map
      (homOfLE (inf_le_left : W ≤ V)).op n) hi).trans ?_
    exact one_smul Γ(Y, W) _

/-- **Kernel of the restriction to a closed section.** Let `q : Y ⟶ X` be a morphism of schemes,
`s : X ⟶ Y` a section of it that is a closed immersion, `I` the kernel of `𝒪_Y ⟶ s_* 𝒪_X`, and `M` a
module sheaf on `X` such that `N ↦ q^* M ⊗ N` preserves finite limits. Multiplication gives an
isomorphism from the sheafified tensor product `q^* M ⊗ I` to the kernel of `q^* M ⟶ s_* M`. -/
theorem isIso_kM [IsClosedImmersion s] [PreservesFiniteLimits ((tB Y).obj (NN q M))] :
    IsIso (kM q s hs M) := by
  have h1 := epi_kM q s hs M
  have h2 : Mono (kM q s hs M) := by
    have h3 : Mono (kM q s hs M ≫ (kerι (rmap q s hs)).app M) := by
      rw [kM_ι]
      exact μ_mono (ιS s) (NN q M)
    exact mono_of_mono _ ((kerι (rmap q s hs)).app M)
  exact isIso_of_mono_of_epi _

lemma kM_naturality {M M' : X.Modules} (f : M ⟶ M') :
    ((tB Y).map ((Scheme.Modules.pullback q).map f)).app (IS s) ≫ kM q s hs M' =
      kM q s hs M ≫ (kerF (rmap q s hs)).map f := by
  rw [← cancel_mono ((kerι (rmap q s hs)).app M'), Category.assoc, kM_ι, μ_naturality,
    Category.assoc, (kerι (rmap q s hs)).naturality, ← Category.assoc, kM_ι]

end

end MathlibExt.AlgebraicGeometry.IdealComparison
