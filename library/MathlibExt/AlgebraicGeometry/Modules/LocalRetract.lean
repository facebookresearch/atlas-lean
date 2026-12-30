/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Modules.CechOne
public import MathlibExt.AlgebraicGeometry.Modules.IsoLocus

import Mathlib.Tactic

/-!
# Sheaves of modules that are retracts of a power of another over an open subset

Let `P` and `M` be sheaves of modules on a scheme `X` and `U` an open subset of `X`. This file
considers sheaves `M` that are, over `U`, retracts of a finite power of `P` by morphisms `P ⟶ M`
defined on all of `X`, and transfers from `P` to `M` the vanishing of first cohomology classes.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.IsRetractOn`

## Main results

* `AlgebraicGeometry.Scheme.Modules.isRetractOn_of_isColimit_cokernelCofork`: for an additive right
  exact functor `G` and the cokernel `T` of a morphism `e : O ⟶ E` to a retract `E` of a finite
  power of `L`, the sheaf `G(T)` is a retract of a finite power of `G(O)` over the open subsets
  where `G` sends the composite of `e` with some morphism `E ⟶ L` to an isomorphism.
* `AlgebraicGeometry.Scheme.Modules.CechVanishes.of_isRetractOn`: transfer of the vanishing of Čech
  classes of degree one for families whose different members meet inside `U`.
* `AlgebraicGeometry.Scheme.Modules.surjective_app_of_isRetractOn`: lifting of sections along the
  epimorphisms with kernel `M`, over the quasi-compact open subsets of `U` over which the first
  cohomology of `P` vanishes.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The condition that, over an open subset `U` of `X`, the sheaf of modules `M` is a retract of a
finite power of `P` by morphisms `P ⟶ M` defined on all of `X`: there are finitely many morphisms
`φ l : P ⟶ M` on `X`, and `σ l` from `M` to `P` over `U`, such that the sum of the composites
`σ l ≫ φ l` is the identity of `M` over `U`. -/
@[expose] def IsRetractOn (P M : X.Modules) (U : X.Opens) : Prop :=
  ∃ (n : ℕ) (φ : Fin n → (P ⟶ M))
    (σ : Fin n → ((restrictFunctor U.ι).obj M ⟶ (restrictFunctor U.ι).obj P)),
    ∑ l, σ l ≫ (restrictFunctor U.ι).map (φ l) = 𝟙 _

/-- Let `P` and `P'` be isomorphic sheaves of modules on `X`. If, over an open subset `U`, the sheaf
of modules `M` is a retract of a finite power of `P` by morphisms `P ⟶ M` defined on `X`
(`IsRetractOn`), then, over `U`, it is a retract of a finite power of `P'` by morphisms `P' ⟶ M`
defined on `X`. -/
theorem IsRetractOn.of_iso {P P' M : X.Modules} {U : X.Opens} (h : IsRetractOn P M U)
    (e : P ≅ P') : IsRetractOn P' M U := by
  obtain ⟨n, φ, σ, hσ⟩ := h
  refine ⟨n, fun l ↦ e.inv ≫ φ l, fun l ↦ σ l ≫ (restrictFunctor U.ι).map e.hom, ?_⟩
  rw [← hσ]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Category.assoc, ← Functor.map_comp, e.hom_inv_id_assoc]

section Cokernel

variable {A : Type*} [Category* A] [Preadditive A] (G : A ⥤ X.Modules) [G.Additive]
  [PreservesFiniteColimits G]

/-- In a preadditive category, let `E` be a retract of a finite power of `L`, by morphisms `π l` and
`ι l` with `∑ l, π l ≫ ι l = 𝟙 E`, let `T` be the cokernel of a morphism `e : O ⟶ E`, and let
`τ : E ⟶ L` be a morphism. If an additive right exact functor `G` to the sheaves of modules on `X`
sends `e ≫ τ` to an isomorphism over `U`, then over `U` the sheaf `G(T)` is a retract of a finite
power of `G(O)` by morphisms `G(O) ⟶ G(T)` defined on `X` (`IsRetractOn`). -/
theorem isRetractOn_of_isColimit_cokernelCofork {O E L T : A} (e : O ⟶ E) (p : E ⟶ T)
    (hep : e ≫ p = 0) (hp : IsColimit (CokernelCofork.ofπ p hep)) {n : ℕ} (π : Fin n → (E ⟶ L))
    (ι : Fin n → (L ⟶ E)) (hπι : ∑ l, π l ≫ ι l = 𝟙 E) (τ : E ⟶ L) {U : X.Opens}
    (hU : IsIsoOn (G.map (e ≫ τ)) U) :
    IsRetractOn (G.obj O) (G.obj T) U := by
  let R := restrictFunctor U.ι
  have hR : R.Additive := ⟨by intros; rfl⟩
  let G' : A ⥤ (U : Scheme.{u}).Modules := G ⋙ R
  have hG' : G'.Additive := inferInstance
  have hx : IsIso (G'.map (e ≫ τ)) := isIsoOn_iff_isIso_restrictFunctor.mp hU
  have hG'p : PreservesColimit (parallelPair e 0) G' := inferInstance
  let c := (CokernelCofork.ofπ p hep).map G'
  have hc : IsColimit c := CokernelCofork.mapIsColimit _ hp G'
  -- `G'(e)` is split by `G'(τ)`
  let ρ : G'.obj E ⟶ G'.obj E := 𝟙 _ - G'.map τ ≫ inv (G'.map (e ≫ τ)) ≫ G'.map e
  have hρ : G'.map e ≫ ρ = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, ← G'.map_comp,
      IsIso.hom_inv_id_assoc, sub_self]
  have hepi : Epi (G'.map p) := Cofork.IsColimit.epi hc
  obtain ⟨s, hs⟩ : ∃ s : G'.obj T ⟶ G'.obj E, G'.map p ≫ s = ρ :=
    ⟨hc.desc (CokernelCofork.ofπ ρ hρ), hc.fac _ WalkingParallelPair.one⟩
  have hsp : s ≫ G'.map p = 𝟙 _ := by
    rw [← cancel_epi (G'.map p), ← Category.assoc, hs, Preadditive.sub_comp, Category.id_comp,
      Category.assoc, Category.assoc, ← G'.map_comp, hep, G'.map_zero, comp_zero, comp_zero,
      sub_zero, Category.comp_id]
  refine ⟨n, fun l ↦ G.map ((e ≫ τ) ≫ ι l ≫ p), fun l ↦ s ≫ G'.map (π l) ≫ inv (G'.map (e ≫ τ)), ?_⟩
  have h1 : ∀ l, (s ≫ G'.map (π l) ≫ inv (G'.map (e ≫ τ))) ≫ R.map (G.map ((e ≫ τ) ≫ ι l ≫ p)) =
      s ≫ G'.map (π l ≫ ι l) ≫ G'.map p := fun l ↦ by
    change _ ≫ G'.map ((e ≫ τ) ≫ ι l ≫ p) = _
    rw [G'.map_comp (e ≫ τ), Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, G'.map_comp,
      G'.map_comp, Category.assoc]
  refine (Finset.sum_congr rfl fun l _ ↦ h1 l).trans ?_
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← G'.map_sum, hπι, G'.map_id,
    Category.id_comp, hsp]
  rfl

end Cokernel

section Sections

variable {P M : X.Modules} {U : X.Opens}

/-- A morphism between the restrictions of two sheaves of modules to `U`, on the sections over an
open subset of `U`. -/
private noncomputable def appOn (σ : (restrictFunctor U.ι).obj M ⟶ (restrictFunctor U.ι).obj P)
    {V : X.Opens} (hV : V ≤ U) : Γ(M, V) →+ Γ(P, V) :=
  (P.restr (show V ≤ U.ι ''ᵁ (U.ι ⁻¹ᵁ V) from fun x hx ↦ ⟨⟨x, hV hx⟩, hx, rfl⟩)).comp
    ((σ.app (U.ι ⁻¹ᵁ V)).hom.comp (M.restr (U.ι.image_preimage_le V)))

private theorem appOn_restr (σ : (restrictFunctor U.ι).obj M ⟶ (restrictFunctor U.ι).obj P)
    {V W : X.Opens} (hV : V ≤ U) (hW : W ≤ V) (m : Γ(M, V)) :
    appOn σ (hW.trans hV) (M.restr hW m) = P.restr hW (appOn σ hV m) := by
  have h1 := app_restr σ (U.ι.preimage_mono hW) (M.restr (U.ι.image_preimage_le V) m)
  have hle : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) ≤ U.ι ''ᵁ (U.ι ⁻¹ᵁ V) := U.ι.image_mono (U.ι.preimage_mono hW)
  have h2 : M.restr (U.ι.image_preimage_le W) (M.restr hW m) =
      M.restr hle (M.restr (U.ι.image_preimage_le V) m) := by
    rw [restr_restr, restr_restr]
  let y : Γ(P, U.ι ''ᵁ (U.ι ⁻¹ᵁ V)) := σ.app (U.ι ⁻¹ᵁ V) (M.restr (U.ι.image_preimage_le V) m)
  refine (congrArg (fun t : Γ(M, U.ι ''ᵁ (U.ι ⁻¹ᵁ W)) ↦ P.restr (show W ≤ U.ι ''ᵁ (U.ι ⁻¹ᵁ W) from
    fun x hx ↦ ⟨⟨x, hV (hW hx)⟩, hx, rfl⟩) (σ.app (U.ι ⁻¹ᵁ W) t)) h2).trans ?_
  refine (congrArg (P.restr (show W ≤ U.ι ''ᵁ (U.ι ⁻¹ᵁ W) from
    fun x hx ↦ ⟨⟨x, hV (hW hx)⟩, hx, rfl⟩)) h1).trans ?_
  change P.restr _ (P.restr hle y) = P.restr hW (P.restr _ y)
  rw [restr_restr, restr_restr]

private theorem sum_app_appOn {n : ℕ} (φ : Fin n → (P ⟶ M))
    (σ : Fin n → ((restrictFunctor U.ι).obj M ⟶ (restrictFunctor U.ι).obj P))
    (h : ∑ l, σ l ≫ (restrictFunctor U.ι).map (φ l) = 𝟙 _) {V : X.Opens} (hV : V ≤ U)
    (m : Γ(M, V)) : ∑ l, (φ l).app V (appOn (σ l) hV m) = m := by
  have hle : V ≤ U.ι ''ᵁ (U.ι ⁻¹ᵁ V) := fun x hx ↦ ⟨⟨x, hV hx⟩, hx, rfl⟩
  let t : Γ((restrictFunctor U.ι).obj M, U.ι ⁻¹ᵁ V) := M.restr (U.ι.image_preimage_le V) m
  let ev : ((restrictFunctor U.ι).obj M ⟶ (restrictFunctor U.ι).obj M) →+
      Γ(M, U.ι ''ᵁ (U.ι ⁻¹ᵁ V)) :=
    AddMonoidHom.mk' (fun ψ ↦ ψ.app (U.ι ⁻¹ᵁ V) t) fun _ _ ↦ rfl
  have h1 := congrArg ev h
  rw [map_sum] at h1
  have h2 : ∀ l, (φ l).app V (appOn (σ l) hV m) =
      M.restr hle (ev (σ l ≫ (restrictFunctor U.ι).map (φ l))) := fun l ↦ app_restr (φ l) hle _
  rw [Finset.sum_congr rfl fun l _ ↦ h2 l, ← map_sum]
  refine (congrArg (M.restr hle) h1).trans ?_
  exact (restr_restr _ _ _ m).trans (restr_self _ _ _)

/-- Let `M` be, over an open subset `U` of `X`, a retract of a finite power of `P` by morphisms
`P ⟶ M` defined on all of `X`, not only over `U` (`IsRetractOn`). If every Čech 1-cocycle of `P` for
a family `W` of open subsets is a coboundary, and the intersections of two different members of `W`
lie in `U`, then every Čech 1-cocycle of `M` for `W` is a coboundary. -/
theorem CechVanishes.of_isRetractOn (h : IsRetractOn P M U) {ι : Type*} {W : ι → X.Opens}
    (hP : P.CechVanishes W) (hW : ∀ i j, i ≠ j → W i ⊓ W j ≤ U) : M.CechVanishes W := by
  classical
  obtain ⟨n, φ, σ, hσ⟩ := h
  intro m hm
  let m' : Fin n → ∀ i j, Γ(P, W i ⊓ W j) := fun l i j ↦
    if hij : i = j then 0 else appOn (σ l) (hW i j hij) (m i j)
  have hm' : ∀ l i j (V : X.Opens) (hV : V ≤ W i ⊓ W j) (hVU : V ≤ U),
      P.restr hV (m' l i j) = appOn (σ l) hVU (M.restr hV (m i j)) := by
    intro l i j V hV hVU
    by_cases hij : i = j
    · subst hij
      simp only [m', dite_eq_left rfl, hm.self, map_zero]
    · simp only [m', dite_eq_right hij]
      exact (appOn_restr (σ l) (hW i j hij) hV (m i j)).symm
  have hcocycle : ∀ l, P.IsCechCocycle W (m' l) := by
    intro l i j k
    by_cases hVU : W i ⊓ W j ⊓ W k ≤ U
    · rw [hm' l _ _ _ _ hVU, hm' l _ _ _ _ hVU, hm' l _ _ _ _ hVU, ← map_add, hm i j k]
    · have hij : i = j := by_contra fun hij ↦ hVU (inf_le_left.trans (hW i j hij))
      have hjk : j = k := by_contra fun hjk ↦ hVU
        ((inf_le_inf_right (W k) inf_le_right).trans (hW j k hjk))
      subst hij hjk
      simp only [m', dite_eq_left rfl, map_zero, add_zero]
  choose y hy using fun l ↦ hP (m' l) (hcocycle l)
  refine ⟨fun i ↦ ∑ l, (φ l).app (W i) (y l i), fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [hm.self, sub_self]
  · rw [map_sum, map_sum, ← Finset.sum_sub_distrib, ← sum_app_appOn φ σ hσ (hW i j hij) (m i j)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have h1 := hy l i j
    simp only [m', dite_eq_right hij] at h1
    rw [h1, map_sub, app_restr, app_restr]

open MathlibExt.AlgebraicGeometry.SectionExt (Van injSC_shortExact surjective_of_van) in
/-- Let `M ⟶ G ⟶ H` be a short exact sequence of sheaves of modules on `X` such that, over an open
subset `U`, the sheaf `M` is a retract of a finite power of `P` by morphisms `P ⟶ M` defined on `X`
(`IsRetractOn`). If `V` is a quasi-compact open subset of `U` over which the first cohomology of `P`
vanishes, then the sections of `H` over `V` lift to `G`. -/
theorem surjective_app_of_isRetractOn {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h : IsRetractOn P S.X₁ U) {V : X.Opens} (hVU : V ≤ U) (hV : IsCompact (V : Set X))
    (hP : Van 1 V P) : Function.Surjective (S.g.app V) := by
  intro r
  have := hS.epi_g
  choose W hWV hxW t ht using fun x : V ↦
    (Scheme.Modules.Hom.epi_iff_locallySurjective S.g).1 inferInstance V r x x.2
  obtain ⟨I, hI⟩ := hV.elim_finite_subcover (fun x : V ↦ (W x : Set X)) (fun x ↦ (W x).isOpen)
    fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩
  have hW : ⨆ x : I, W x = V := by
    refine le_antisymm (iSup_le fun x ↦ hWV x) fun x hx ↦ ?_
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hI hx)
    exact Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxy⟩
  have h1 : P.CechVanishes fun x : I ↦ W x :=
    cechVanishes_of_surjective_app (injSC_shortExact P) hW
      (MathlibExt.AlgebraicGeometry.FlasqueModules.flq_of_injective _)
      (surjective_of_van (injSC_shortExact P) hP)
  exact exists_app_eq_of_cechVanishes hS hW
    (h1.of_isRetractOn h fun x _ _ ↦ inf_le_left.trans ((hWV x).trans hVU)) r fun x ↦ ⟨t x, ht x⟩

end Sections

end AlgebraicGeometry.Scheme.Modules
