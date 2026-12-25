/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.Dimension
public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.MayerVietoris
public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.Nisnevich
public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.LocalVanishing

/-!
# Vanishing of pro-étale cohomology above twice the dimension

For a scheme `X` smooth of relative dimension `d` over an algebraically closed field `k` and a
prime `ℓ` invertible in `k`, the pro-étale cohomology of `X` with coefficients `ℤ/ℓ` vanishes in
degrees `> 2d`.
-/

set_option backward.isDefEq.respectTransparency.types false

@[expose] public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Abelian
open TopologicalSpace

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

section Topology

variable {α : Type*} [TopologicalSpace α]

-- A closed subset of a noetherian quasi-sober space has finitely many maximal points.
theorem finite_maximal [NoetherianSpace α] [QuasiSober α] (Z : Set α)
    (hZ : IsClosed Z) : {z | z ∈ Z ∧ ∀ z' ∈ Z, z' ⤳ z → z' = z}.Finite := by
  obtain ⟨T, hT, hTc, hTi, hTZ⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  refine (hT.dependent_image fun t ht ↦ (hTi t ht).genericPoint).subset fun z ⟨hz, hmax⟩ ↦ ?_
  obtain ⟨t, ht, hzt⟩ : ∃ t ∈ T, z ∈ t := by
    rw [hTZ] at hz
    exact Set.mem_sUnion.1 hz
  have hg := (hTi t ht).isGenericPoint_genericPoint_closure
  rw [(hTc t ht).closure_eq] at hg
  refine ⟨t, ht, hmax _ ?_ (hg.specializes hzt)⟩
  rw [hTZ]
  exact Set.mem_sUnion.2 ⟨t, ht, hg.mem⟩

-- In a noetherian quasi-sober space, a point in the closure of a closed subset of an open subset is
-- a specialisation of a point of that subset.
theorem exists_specializes_of_mem_closure [NoetherianSpace α] [QuasiSober α] {Y K : Set α}
    (hY : IsOpen Y) (hK : IsClosed K) {a : α} (ha : a ∈ closure (Y ∩ K)) :
    ∃ c ∈ Y ∩ K, c ⤳ a := by
  obtain ⟨T, hT, hTc, hTi, hTZ⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (isClosed_closure (s := Y ∩ K))
  let T' : Set (Set α) := {t | t ∈ T ∧ (t ∩ Y).Nonempty}
  have h1 : Y ∩ K ⊆ ⋃₀ T' := fun x hx ↦ by
    have hx' : x ∈ ⋃₀ T := hTZ ▸ subset_closure hx
    obtain ⟨t, ht, hxt⟩ := Set.mem_sUnion.1 hx'
    exact Set.mem_sUnion.2 ⟨t, ⟨ht, x, hxt, hx.1⟩, hxt⟩
  have h2 : IsClosed (⋃₀ T') :=
    (hT.subset fun t (ht : t ∈ T') ↦ ht.1).isClosed_sUnion fun t (ht : t ∈ T') ↦ hTc t ht.1
  obtain ⟨t, ⟨ht, htY⟩, hat⟩ := Set.mem_sUnion.1 (closure_minimal h1 h2 ha)
  have hg := (hTi t ht).isGenericPoint_genericPoint_closure
  rw [(hTc t ht).closure_eq] at hg
  have htK : t ⊆ K := fun x hx ↦ (closure_minimal Set.inter_subset_right hK)
    (hTZ ▸ Set.mem_sUnion.2 ⟨t, ht, hx⟩)
  exact ⟨_, ⟨(hg.mem_open_set_iff hY).2 htY, htK hg.mem⟩, hg.specializes hat⟩

end Topology

section Terminal

universe w v₀ u₀

variable {C : Type u₀} [Category.{v₀} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{max w v₀}] [HasExt.{w} (Sheaf J AddCommGrpCat.{max w v₀})]

-- Sheaf cohomology vanishes when the cohomology of a terminal object does.
theorem subsingleton_sheafH {T : C} (hT : IsTerminal T) (F : Sheaf J AddCommGrpCat.{max w v₀})
    (n : ℕ) (h : ∀ x : Ext.{w} ((freeSheaf.{w} J).obj T) F n, x = 0) : Subsingleton
      (Sheaf.H F n) := by
  let C₀ := (constantSheaf J AddCommGrpCat.{max w v₀}).obj (AddCommGrpCat.of (ULift ℤ))
  let FT := (freeSheaf.{w} J).obj T
  let adj := constantSheafAdj J AddCommGrpCat.{max w v₀} hT
  let s₀ : FT.obj.obj (op T) := freeSheafHomEquiv.{w} J T FT (𝟙 FT)
  let a : AddCommGrpCat.of (ULift ℤ) ⟶ ((sheafSections J _).obj (op T)).obj FT :=
    (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm s₀
  let φ : C₀ ⟶ FT := (adj.homEquiv _ _).symm a
  let s₁ : C₀.obj.obj (op T) := AddCommGrpCat.uliftZMultiplesAddEquiv _ (adj.unit.app _)
  let ψ : FT ⟶ C₀ := (freeSheafHomEquiv.{w} J T C₀).symm s₁
  have hφψ : φ ≫ ψ = 𝟙 C₀ := by
    apply (adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Adjunction.homEquiv_id]
    apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
    change ψ.hom.app (op T) ((AddCommGrpCat.uliftZMultiplesAddEquiv (FT.obj.obj (op T))) a) = s₁
    have h0 : (AddCommGrpCat.uliftZMultiplesAddEquiv (FT.obj.obj (op T))) a = s₀ :=
      AddEquiv.apply_symm_apply (AddCommGrpCat.uliftZMultiplesAddEquiv (FT.obj.obj (op T))) s₀
    rw [h0]
    have h1 := freeSheafHomEquiv_apply_comp.{w} J T ψ (𝟙 FT)
    rw [Category.id_comp, Equiv.apply_symm_apply] at h1
    exact h1.symm
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  have h1 : z = pull φ (pull ψ z) := by
    rw [← pull_comp, hφψ, pull_id]
  rw [h1, h (pull ψ z), map_zero]

end Terminal

section Global

variable {k : Type u} [Field k] (X : Over (Spec (.of k)))

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Assembly

variable {X ℓ}

theorem lt_natCast_succ_iff (a : Cardinal) (e : ℕ) : a < ((e + 1 : ℕ) : Cardinal) ↔ a ≤ e := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.1 (h.trans (Cardinal.natCast_lt_aleph0 (n := e + 1)))
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast h)
  · intro h
    exact h.trans_lt (by exact_mod_cast Nat.lt_succ_self e)

-- One point of degree `e` can be added to the open set on which a class vanishes.
theorem exists_enlarge [IsAlgClosed k] [LocallyOfFiniteType X.hom] (hℓ : (ℓ : k) ≠ 0) {d e : ℕ}
    (he : e ≤ d) (h : VanishAway X ℓ d (e + 1)) {U : X.left.ProEt} (hU : Good X U) {m : ℕ}
    (hm : 2 * d < m + e) (x : HH X ℓ U m) (O : ((toScheme X.left).obj U).Opens)
    (hxO : resH X ℓ (restrictι U O) x = 0)
    (hOz : ∀ z, z ∉ O → trdegAt X U z < ((e + 1 : ℕ) : Cardinal))
    (z : (toScheme X.left).obj U) (hz : z ∉ O) (hze : trdegAt X U z = e) :
    ∃ O' : ((toScheme X.left).obj U).Opens, O ≤ O' ∧ z ∈ O' ∧
      resH X ℓ (restrictι U O') x = 0 := by
  have hme : e < m := by omega
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hmax : ∀ z', z' ⤳ z → z' ∉ O → z' = z := by
    intro z' hz' hz'O
    by_contra hne
    have h1 := trdegAt_lt_of_specializes hU hz' hne
    have h2 := (lt_natCast_succ_iff _ _).1 (hOz z' hz'O)
    rw [hze] at h1
    exact absurd h1 (not_lt.2 h2)
  obtain ⟨V₀, hV₀, hu, E, hxW⟩ := exists_nisnevich_res_eq_zero hℓ z
    (by rw [hze]; exact_mod_cast hme) x
  obtain ⟨W', hwW', hN⟩ := exists_offDiagIn hU hV₀ E O hmax
  let W := nbhdObj hV₀ E
  let g : W ⟶ U := nbhdMap hV₀ E
  let w : (toScheme X.left).obj W := nbhdPt hV₀ E
  have hW : Good X W := good_nbhdObj hV₀ E hU
  have hgw : (toScheme X.left).map g w = z := map_nbhdPt hV₀ E
  let W₁ := restrictObj W W'
  let g₁ : W₁ ⟶ U := restrictι W W' ≫ g
  let w₁ : (toScheme X.left).obj W₁ := ⟨w, hwW'⟩
  have hW₁ : Good X W₁ := good_restrict hW W'
  have hxW₁ : resH X ℓ g₁ x = 0 := by
    change res _ _ (restrictι W W' ≫ g) x = 0
    rw [res_comp]
    exact (congrArg _ hxW).trans (map_zero _)
  have hw₁e : trdegAt X W₁ w₁ = e := by
    rw [trdegAt_restrict W' w₁, ← hze]
    exact trdegAt_nbhdPt hV₀ E
  obtain ⟨N, hON, hzN, hxN⟩ := mv_step hU hW₁ g₁ O hN w₁ x hxO hxW₁ fun y ↦ by
    have hY : Good X (pullback (restrictι U O) g₁) := good_pullback hW₁ O g₁
    obtain ⟨P, hyP, hPz⟩ := h _ hY m (by omega) y
    let q := (toScheme X.left).map (pullback.snd (restrictι U O) g₁)
    have hq := isOpenEmbedding_pullback_snd O g₁
    let C : Set ((toScheme X.left).obj W₁) := q '' (P : Set _)ᶜ
    have hNW₁ := noetherianSpace_of_good hW₁
    refine ⟨⟨(closure C)ᶜ, isClosed_closure.isOpen_compl⟩, fun hw ↦ ?_, ?_⟩
    · -- `w₁` is not in the closure of the image of the complement of `P`
      have hCY : C ⊆ Set.range q ∩ closure C := fun c hc ↦ ⟨Set.image_subset_range _ _ hc,
        subset_closure hc⟩
      obtain ⟨c, ⟨⟨p, rfl⟩, hcC⟩, hcw⟩ := exists_specializes_of_mem_closure hq.isOpen_range
        isClosed_closure (closure_mono hCY hw)
      have hpP : p ∉ P := by
        intro hp
        have h1 := hq.isInducing.closure_eq_preimage_closure_image (s := (P : Set _)ᶜ)
        have h2 : p ∈ closure ((P : Set _)ᶜ) := by rw [h1]; exact hcC
        rw [(P.isOpen.isClosed_compl).closure_eq] at h2
        exact h2 hp
      have hne : q p ≠ w₁ := by
        intro hpw
        have h1 := map_pullback_snd_mem O g₁ p
        rw [hpw] at h1
        have h2 : (toScheme X.left).map g₁ w₁ = z := by
          change (toScheme X.left).map (restrictι W W' ≫ g) w₁ = z
          rw [Functor.map_comp, Scheme.Hom.comp_apply]
          exact hgw
        exact hz (h2 ▸ h1)
      have h1 := trdegAt_lt_of_specializes hW₁ hcw hne
      have h2 := (lt_natCast_succ_iff _ _).1 (hPz p hpP)
      rw [trdegAt_pullback_snd O g₁ p] at h2
      rw [hw₁e] at h1
      exact absurd (h1.trans_le h2) (lt_irrefl _)
    · refine resH_eq_zero_of_range_subset P hyP _ ?_
      rintro _ ⟨p, rfl⟩
      by_contra hp
      let W'' : ((toScheme X.left).obj W₁).Opens := ⟨(closure C)ᶜ, isClosed_closure.isOpen_compl⟩
      have h1 : pullback.map (restrictι U O) (restrictι W₁ W'' ≫ g₁) (restrictι U O) g₁ (𝟙 _)
          (restrictι W₁ W'') (𝟙 _) (by simp) (by simp) ≫ pullback.snd (restrictι U O) g₁ =
          pullback.snd _ _ ≫ restrictι W₁ W'' := pullback.lift_snd _ _ _
      have h2 := congrArg (fun t ↦ (toScheme X.left).map t p) h1
      simp only [Functor.map_comp, Scheme.Hom.comp_apply] at h2
      have h3 : q ((toScheme X.left).map (pullback.map (restrictι U O) (restrictι W₁ W'' ≫ g₁)
          (restrictι U O) g₁ (𝟙 _) (restrictι W₁ W'') (𝟙 _) (by simp) (by simp)) p) ∈ W'' := by
        rw [h2]
        exact ((toScheme X.left).map (pullback.snd (restrictι U O) (restrictι W₁ W'' ≫ g₁)) p).2
      exact h3 (subset_closure ⟨_, hp, rfl⟩)
  have h2 : (toScheme X.left).map g₁ w₁ = z := by
    change (toScheme X.left).map (restrictι W W' ≫ g) w₁ = z
    rw [Functor.map_comp, Scheme.Hom.comp_apply]
    exact hgw
  exact ⟨N, hON, h2 ▸ hzN, hxN⟩

-- **Descending step.**
theorem vanishAway_step [IsAlgClosed k] [LocallyOfFiniteType X.hom] (hℓ : (ℓ : k) ≠ 0) {d e : ℕ}
    (he : e ≤ d) (h : VanishAway X ℓ d (e + 1)) : VanishAway X ℓ d e := by
  intro U hU m hm x
  have hN := noetherianSpace_of_good hU
  suffices H : ∀ (n : ℕ) (O : ((toScheme X.left).obj U).Opens),
      resH X ℓ (restrictι U O) x = 0 → (∀ z, z ∉ O → trdegAt X U z < ((e + 1 : ℕ) : Cardinal)) →
        {z | z ∉ O ∧ trdegAt X U z = e}.ncard ≤ n →
          ∃ O' : ((toScheme X.left).obj U).Opens, resH X ℓ (restrictι U O') x = 0 ∧
            ∀ z, z ∉ O' → trdegAt X U z < e by
    obtain ⟨O, hxO, hOz⟩ := h U hU m (by omega) x
    exact H _ O hxO hOz le_rfl
  intro n
  induction n with
  | zero =>
    intro O hxO hOz hcard
    refine ⟨O, hxO, fun z hz ↦ ?_⟩
    have hfin : {z | z ∉ O ∧ trdegAt X U z = e}.Finite := by
      refine (finite_maximal _ (O.isOpen.isClosed_compl)).subset fun z ⟨hz, hze⟩ ↦ ⟨hz, ?_⟩
      intro z' hz' hz'z
      by_contra hne
      have h1 := trdegAt_lt_of_specializes hU hz'z hne
      have h2 := (lt_natCast_succ_iff _ _).1 (hOz z' hz')
      rw [hze] at h1
      exact absurd h1 (not_lt.2 h2)
    have h0 : {z | z ∉ O ∧ trdegAt X U z = e} = ∅ :=
      (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hcard)
    have h1 := (lt_natCast_succ_iff _ _).1 (hOz z hz)
    refine lt_of_le_of_ne h1 fun hze ↦ ?_
    have : z ∈ ({z | z ∉ O ∧ trdegAt X U z = e} : Set _) := ⟨hz, hze⟩
    rw [h0] at this
    exact this
  | succ n ih =>
    intro O hxO hOz hcard
    by_cases hex : ∃ z, z ∉ O ∧ trdegAt X U z = e
    · obtain ⟨z, hz, hze⟩ := hex
      obtain ⟨O', hOO', hzO', hxO'⟩ := exists_enlarge hℓ he h hU hm x O hxO hOz z hz hze
      have hfin : {z | z ∉ O ∧ trdegAt X U z = e}.Finite := by
        refine (finite_maximal _ (O.isOpen.isClosed_compl)).subset fun z ⟨hz, hze⟩ ↦ ⟨hz, ?_⟩
        intro z' hz' hz'z
        by_contra hne
        have h1 := trdegAt_lt_of_specializes hU hz'z hne
        have h2 := (lt_natCast_succ_iff _ _).1 (hOz z' hz')
        rw [hze] at h1
        exact absurd h1 (not_lt.2 h2)
      refine ih O' hxO' (fun z' hz' ↦ hOz z' fun h ↦ hz' (hOO' h)) ?_
      have hlt : {z | z ∉ O' ∧ trdegAt X U z = e}.ncard < {z | z ∉ O ∧ trdegAt X U z = e}.ncard :=
        Set.ncard_lt_ncard ⟨fun z' ⟨hz', hz'e⟩ ↦ ⟨fun h ↦ hz' (hOO' h), hz'e⟩,
          fun hsub ↦ (hsub ⟨hz, hze⟩).1 hzO'⟩ hfin
      omega
    · push Not at hex
      refine ⟨O, hxO, fun z hz ↦ ?_⟩
      exact lt_of_le_of_ne ((lt_natCast_succ_iff _ _).1 (hOz z hz)) (hex z hz)

theorem vanishAway_top (d : ℕ) [SmoothOfRelativeDimension d X.hom] : VanishAway X ℓ d (d + 1) := by
  intro U hU m hm x
  refine ⟨⊥, resH_eq_zero_of_isEmpty _ ?_ x, fun z _ ↦ ?_⟩
  · exact ⟨fun p ↦ p.2⟩
  · exact (trdegAt_le d hU z).trans_lt (by exact_mod_cast Nat.lt_succ_self d)

-- **Vanishing above twice the dimension.**
theorem eq_zero_of_two_mul_lt [IsAlgClosed k] (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (hℓ : (ℓ : k) ≠ 0) {U : X.left.ProEt} (hU : Good X U) {m : ℕ} (hm : 2 * d < m)
    (x : HH X ℓ U m) : x = 0 := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth d X.hom
  have hfin : LocallyOfFiniteType X.hom := inferInstance
  have H : ∀ j, j ≤ d + 1 → VanishAway X ℓ d (d + 1 - j) := by
    intro j
    induction j with
    | zero => exact fun _ ↦ vanishAway_top d
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 : d + 1 - j = d + 1 - (j + 1) + 1 := by omega
      rw [h2] at h1
      exact vanishAway_step hℓ (by omega) h1
  obtain ⟨O, hxO, hOz⟩ := H (d + 1) le_rfl U hU m (by omega) x
  have hO : O = ⊤ := by
    refine eq_top_iff.2 fun z _ ↦ ?_
    by_contra hz
    have := hOz z hz
    simp at this
  subst hO
  exact eq_zero_of_resH_top x hxO

end Assembly

end Global

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
