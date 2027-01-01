/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.LineBundlePullback
public import MathlibExt.AlgebraicGeometry.LineSectionScalars
public import MathlibExt.AlgebraicGeometry.Modules.CechOne
public import MathlibExt.AlgebraicGeometry.Modules.IsFrameOn
public import MathlibExt.AlgebraicGeometry.Modules.IsoLocus
public import MathlibExt.AlgebraicGeometry.Modules.SectionPullback
import MathlibExt.AlgebraicGeometry.CoherentEuler.Twist
import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.PullbackSections
import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections
import MathlibExt.AlgebraicGeometry.SchemeModulesEpi

/-!
# Frame loci of global sections

For a global section `s` of a sheaf of modules `M` on a scheme, `Scheme.Modules.frameLocus s` is
the largest open on which `s` is a frame (`Scheme.Modules.IsFrameOn`).
A family of global sections is a frame cover
(`Scheme.Modules.IsFrameCover`) when these loci cover the scheme: near every point one of the
sections is a frame.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.resO`: restriction of functions as a ring homomorphism
* `AlgebraicGeometry.Scheme.Modules.frameLocus`, `AlgebraicGeometry.Scheme.Modules.IsFrameCover`

## Main results

* `AlgebraicGeometry.Scheme.Modules.isFrameCover_of_epi`: the sections given by an epimorphism from
  a finite sum of copies of the structure sheaf to a line bundle form a frame cover
* `AlgebraicGeometry.Scheme.Modules.IsFrameOn.pullbackGlobal`: the pullback of a frame is a frame
* `AlgebraicGeometry.Scheme.Modules.mem_frameLocus_of_pullbackGlobal`: a section of a module with a
  frame cover is a frame near a point as soon as its pullback is one near a point above it
-/

@[expose] public section

open MathlibExt.AlgebraicGeometry.LineSectionScalars (fromTop)
open MathlibExt.AlgebraicGeometry.ModulesCohomology (fromTop_app_apply localPullback_smul
  rs_localPullback rs_self)
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries (structureModule IsLineBundle
  pullbackStructureModuleIso)
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullback)

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {M N : Y.Modules}

section Restriction

/-- An abbreviation for the ring homomorphism restricting functions to a smaller open. -/
noncomputable abbrev resO {U V : Y.Opens} (h : V ≤ U) : Γ(Y, U) →+* Γ(Y, V) :=
  (Y.presheaf.map (homOfLE h).op).hom

/-- Composition of function restrictions, a corollary of `TopCat.Presheaf.restrict_restrict`. -/
theorem resO_resO {U V W : Y.Opens} (h : V ≤ U) (h' : W ≤ V) (x : Γ(Y, U)) :
    resO h' (resO h x) = resO (h'.trans h) x :=
  TopCat.Presheaf.restrict_restrict (F := Y.presheaf) h' h x

/-- Same-open restriction fixes functions (corollary of `TopCat.Presheaf.restrict_self`). -/
theorem resO_self {U : Y.Opens} (h : U ≤ U) (x : Γ(Y, U)) : resO h x = x :=
  TopCat.Presheaf.restrict_self (F := Y.presheaf) (U := U) x

/-- Functions agreeing on an open cover are equal by `TopCat.Sheaf.eq_of_locally_eq'`. -/
theorem eq_of_resO_eq {ι : Type*} (V : ι → Y.Opens) (U : Y.Opens) (hV : ∀ i, V i ≤ U)
    (hcov : U ≤ ⨆ i, V i) {a b : Γ(Y, U)} (h : ∀ i, resO (hV i) a = resO (hV i) b) : a = b :=
  TopCat.Sheaf.eq_of_locally_eq' Y.sheaf V U (fun i => homOfLE (hV i)) hcov a b h

private theorem isUnit_resO_of_le_basicOpen {U W : Y.Opens} (x : Γ(Y, U)) (hW : W ≤ Y.basicOpen x)
    (h : W ≤ U) : IsUnit (resO h x) := by
  have h1 := (RingedSpace.isUnit_res_basicOpen _ x).map (resO hW)
  have h2 : resO hW (resO (Y.basicOpen_le x) x) = resO h x := resO_resO _ _ _
  rw [← h2]
  exact h1

end Restriction

section StructureSheaf

/-- A morphism out of the structure sheaf on the functions over an open, as an additive map. -/
noncomputable def appO (φ : structureModule Y ⟶ M) (O : Y.Opens) : Γ(Y, O) →+ Γ(M, O) :=
  (φ.app O).hom

/-- By `Scheme.Modules.Hom.app_smul`, `appO` sends `a * c` to `a` times the image of `c`. -/
theorem appO_mul (φ : structureModule Y ⟶ M) (O : Y.Opens) (a c : Γ(Y, O)) :
    appO φ O (a * c) = a • appO φ O c := Hom.app_smul φ a c

/-- A map from the structure sheaf commutes with restriction by `app_restr`. -/
theorem appO_resO (φ : structureModule Y ⟶ M) {U O : Y.Opens} (h : O ≤ U) (c : Γ(Y, U)) :
    appO φ O (resO h c) = restr M h (appO φ U c) := app_restr φ h c

/-- A map from the structure sheaf multiplies each function by the restricted image of `1`. -/
theorem appO_eq_smul (φ : structureModule Y ⟶ M) (O : Y.Opens) (a : Γ(Y, O)) :
    appO φ O a = a • restr M (le_top : O ≤ ⊤) (appO φ ⊤ 1) := by
  rw [← appO_resO, map_one, ← appO_mul, mul_one]

end StructureSheaf

section Frame

/-- The specialisation of `IsFrameOn.bijective` to a global section (`U = ⊤`). -/
theorem IsFrameOn.bijective_smul_res {s : Γ(M, ⊤)} {V : Y.Opens} (h : IsFrameOn s V) {W : Y.Opens}
    (hW : W ≤ V) : Function.Bijective fun a : Γ(Y, W) => a • restr M (le_top : W ≤ ⊤) s :=
  h.bijective le_top hW

/-- A section is a frame iff multiplication by it is bijective on every smaller open. -/
theorem isFrameOn_iff {s : Γ(M, ⊤)} {V : Y.Opens} : IsFrameOn s V ↔ ∀ W : Y.Opens, W ≤ V →
    Function.Bijective fun a : Γ(Y, W) => a • restr M (le_top : W ≤ ⊤) s :=
  ⟨fun h _ hW => h le_top hW, fun h _ _ hW => h _ hW⟩

/-- Uniqueness of the coefficient of a frame, by injectivity in `IsFrameOn.bijective_smul_res`. -/
theorem IsFrameOn.eq_of_smul_res_eq {s : Γ(M, ⊤)} {V : Y.Opens} (h : IsFrameOn s V) {W : Y.Opens}
    (hW : W ≤ V) {a b : Γ(Y, W)}
    (hab : a • restr M (le_top : W ≤ ⊤) s = b • restr M (le_top : W ≤ ⊤) s) : a = b :=
  (h.bijective_smul_res hW).1 hab

/-- A frame spans on smaller opens by surjectivity in `IsFrameOn.bijective_smul_res`. -/
theorem IsFrameOn.exists_smul_res_eq {s : Γ(M, ⊤)} {V : Y.Opens} (h : IsFrameOn s V) {W : Y.Opens}
    (hW : W ≤ V) (x : Γ(M, W)) : ∃ a : Γ(Y, W), a • restr M (le_top : W ≤ ⊤) s = x :=
  (h.bijective_smul_res hW).2 x

/-- The unit section is a frame of the structure sheaf. -/
theorem isFrameOn_one (U : Y.Opens) :
    IsFrameOn (M := structureModule Y) (1 : Γ(Y, ⊤)) U := by
  refine isFrameOn_iff.2 fun W _ => ?_
  have h1 : restr (structureModule Y) (le_top : W ≤ ⊤) (1 : Γ(Y, ⊤)) = (1 : Γ(Y, W)) :=
    map_one (resO le_top)
  have h2 : (fun a : Γ(Y, W) => a • restr (structureModule Y) (le_top : W ≤ ⊤) (1 : Γ(Y, ⊤))) =
      id := by
    funext a
    rw [h1]
    exact mul_one a
  rw [h2]
  exact Function.bijective_id

private theorem isFrameOn_basicOpen_of_local {U V : Y.Opens} {s : Γ(M, U)} {s' : Γ(M, ⊤)}
    (hs : IsFrameOn s V) (hVU : V ≤ U) (x : Γ(Y, V))
    (hx : x • restr M hVU s = restr M le_top s') : IsFrameOn s' (Y.basicOpen x) := by
  refine isFrameOn_iff.2 fun W hW => ?_
  have hWV : W ≤ V := hW.trans (Y.basicOpen_le _)
  have h3 : (fun a : Γ(Y, W) => a • restr M (le_top : W ≤ ⊤) s') =
      (fun a : Γ(Y, W) => a • restr M (hWV.trans hVU) s) ∘ fun a => a * resO hWV x := by
    funext a
    have h4 := congrArg (restr M hWV) hx
    rw [restr_smul, restr_restr, restr_restr] at h4
    simp only [Function.comp]
    rw [mul_smul, h4]
  rw [h3]
  obtain ⟨v, hv⟩ := isUnit_resO_of_le_basicOpen x hW hWV
  rw [← hv]
  exact (hs.bijective (hWV.trans hVU) hWV).comp v.mulRight_bijective

/-- A multiple `x • s` of a frame `s` is a frame where the function `x` is invertible. -/
theorem IsFrameOn.basicOpen {s s' : Γ(M, ⊤)} {V : Y.Opens} (hs : IsFrameOn s V) (x : Γ(Y, V))
    (hx : x • restr M (le_top : V ≤ ⊤) s = restr M le_top s') : IsFrameOn s' (Y.basicOpen x) :=
  isFrameOn_basicOpen_of_local hs le_top x hx

/-- **Frame locus.** The largest open on which a global section `s` of a sheaf of modules is a
frame, that is, on which multiplication by `s` identifies the module with the structure sheaf. -/
noncomputable def frameLocus (s : Γ(M, ⊤)) : Y.Opens := isoLocus (fromTop M s)

/-- A section is a frame on its frame locus by `isIsoOn_isoLocus`. -/
theorem isFrameOn_frameLocus (s : Γ(M, ⊤)) : IsFrameOn s (frameLocus s) :=
  isFrameOn_iff.mpr (isIsoOn_isoLocus (fromTop M s))

/-- By `le_isoLocus_iff`, the frame locus contains each open where the section is a frame. -/
theorem IsFrameOn.le_frameLocus {s : Γ(M, ⊤)} {V : Y.Opens} (h : IsFrameOn s V) :
    V ≤ frameLocus s := le_isoLocus_iff.mpr (isFrameOn_iff.mp h)

/-- **Frame cover.** A family of global sections of a sheaf of modules is a frame cover when near
every point one of the sections is a frame. -/
def IsFrameCover {Λ : Type*} (s : Λ → Γ(M, ⊤)) : Prop := ∀ y : Y, ∃ l, y ∈ frameLocus (s l)

/-- The sections given by a finite family of morphisms from the structure sheaf to a line bundle
form a frame cover when these morphisms are jointly epimorphic. -/
theorem isFrameCover_of_epi (hM : IsLineBundle M) {n : ℕ} (σ : Fin n → (structureModule Y ⟶ M))
    (hσ : ∀ {Z : Y.Modules} (g : M ⟶ Z), (∀ i, σ i ≫ g = 0) → g = 0) :
    IsFrameCover (fun i => appO (σ i) ⊤ (1 : Γ(Y, ⊤))) := by
  have : HasFiniteBiproducts Y.Modules := Abelian.hasFiniteBiproducts
  have hepi : Epi (biproduct.desc σ) := by
    refine Preadditive.epi_of_cancel_zero _ fun g hg => hσ g fun i => ?_
    have := congrArg (fun t => biproduct.ι (fun _ : Fin n => structureModule Y) i ≫ t) hg
    simpa using this
  intro y
  obtain ⟨V, hyV, ⟨τ⟩⟩ := hM y
  obtain ⟨e, he⟩ := exists_isFrameOn_of_pullback_iso_unit V τ
  obtain ⟨V', hV', hyV', t, ht⟩ := (Hom.epi_iff_locallySurjective _).1 hepi V e y hyV
  have he' : ∀ (W : Y.Opens) (h : W ≤ V),
      Function.Bijective fun a : Γ(Y, W) => a • restr M h e := fun W h => he h h
  -- the coordinates of the lift
  let a : Fin n → Γ(Y, V') := fun i =>
    (biproduct.π (fun _ : Fin n => structureModule Y) i).app V' t
  have hsum : restr M hV' e =
      ∑ i, a i • restr M (le_top : V' ≤ ⊤) (appO (σ i) ⊤ (1 : Γ(Y, ⊤))) := by
    have h1 : biproduct.desc σ = ∑ i, biproduct.π (fun _ : Fin n => structureModule Y) i ≫ σ i :=
      biproduct.desc_eq
    let ev : ((⨁ fun _ : Fin n => structureModule Y) ⟶ M) →+ Γ(M, V') :=
      AddMonoidHom.mk' (fun φ => φ.app V' t) fun _ _ => rfl
    have h2 : ev (biproduct.desc σ) = restr M hV' e := ht
    rw [← h2, h1, map_sum]
    exact Finset.sum_congr rfl fun i _ => appO_eq_smul (σ i) V' (a i)
  -- the coordinates of the sections in the frame
  choose h hh using fun i : Fin n =>
    (he' V' hV').2 (restr M le_top (appO (σ i) ⊤ (1 : Γ(Y, ⊤))))
  have hh' : ∀ i, h i • restr M hV' e = restr M le_top (appO (σ i) ⊤ (1 : Γ(Y, ⊤))) := hh
  have hone : ∑ i, a i * h i = 1 := by
    apply (he' V' hV').1
    change (∑ i, a i * h i) • restr M hV' e = (1 : Γ(Y, V')) • restr M hV' e
    rw [Finset.sum_smul, one_smul]
    conv_rhs => rw [hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul, hh']
  obtain ⟨i, hi⟩ : ∃ i, y ∈ Y.basicOpen (h i) := by
    by_contra hne
    push Not at hne
    have key : ∀ s : Finset (Fin n), y ∉ Y.basicOpen (∑ i ∈ s, a i * h i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Scheme.basicOpen_zero]; exact fun hy => hy
      | insert i s hi ih =>
        rw [Finset.sum_insert hi]
        intro hy
        rcases Scheme.basicOpen_add_le _ _ _ hy with h1 | h1
        · rw [Scheme.basicOpen_mul] at h1; exact hne i h1.2
        · exact ih h1
    apply key Finset.univ
    rw [hone, Scheme.basicOpen_of_isUnit _ isUnit_one]
    exact hyV'
  exact ⟨i, (isFrameOn_basicOpen_of_local (he.mono hV') hV' (h i) (hh' i)).le_frameLocus hi⟩

/-- A compact open covered by the frame loci of global sections has a finite cover by affine opens
on each of which one of the sections is a frame. -/
theorem exists_finite_affine_cover {Λ : Type*} {S : Λ → Γ(M, ⊤)} {O : Y.Opens}
    (hS : ∀ y ∈ O, ∃ l, y ∈ frameLocus (S l)) (hO : IsCompact (O : Set Y)) :
    ∃ (n : ℕ) (W : Fin n → Y.Opens) (l : Fin n → Λ), (∀ a, IsAffineOpen (W a)) ∧
      (∀ a, W a ≤ O) ∧ (O ≤ ⨆ a, W a) ∧ ∀ a, W a ≤ frameLocus (S (l a)) := by
  have h1 : ∀ p : (O : Set Y), ∃ (V : Y.Opens) (l : Λ), IsAffineOpen V ∧ p.1 ∈ V ∧ V ≤ O ∧
      V ≤ frameLocus (S l) := by
    intro p
    obtain ⟨l, hl⟩ := hS p.1 p.2
    obtain ⟨V', hV', hpV', hV'D⟩ := exists_isAffineOpen_mem_and_subset
      (U := frameLocus (S l) ⊓ O) (x := p.1) ⟨hl, p.2⟩
    exact ⟨V', l, hV', hpV', fun x hx => (hV'D hx).2, fun x hx => (hV'D hx).1⟩
  choose V l hV hpV hVD hVl using h1
  obtain ⟨t, ht⟩ := hO.elim_finite_subcover (fun p : (O : Set Y) => (V p : Set Y))
    (fun p => (V p).2) (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hpV ⟨x, hx⟩⟩)
  refine ⟨t.card, fun a => V (t.equivFin.symm a).1, fun a => l (t.equivFin.symm a).1,
    fun a => hV _, fun a => hVD _, fun x hx => ?_, fun a => hVl _⟩
  obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 (ht hx)
  refine Opens.mem_iSup.2 ⟨t.equivFin ⟨p, hp⟩, ?_⟩
  change x ∈ V (t.equivFin.symm (t.equivFin ⟨p, hp⟩)).1
  rw [Equiv.symm_apply_apply]
  exact hxp

end Frame

section Pullback

variable {X Z : Scheme.{u}} (ψ : Z ⟶ X)

/-- The inverse structure sheaf comparison sends `1` to the pullback of `1`. -/
theorem pullbackStructureModuleIso_inv_app_one :
    (pullbackStructureModuleIso ψ).inv.app ⊤ (1 : Γ(Z, ⊤)) =
      localPullback ψ (structureModule X) ⊤ (1 : Γ(X, ⊤)) := by
  have : (SheafOfModules.pushforward.{u} ψ.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (pushforward ψ).IsRightAdjoint
  let u : structureModule X ⟶ (pushforward ψ).obj (structureModule Z) :=
    SheafOfModules.unitToPushforwardObjUnit ψ.toRingCatSheafHom
  have key0 := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    ψ.toRingCatSheafHom
  rw [Adjunction.homEquiv_unit] at key0
  have key : (pullbackPushforwardAdjunction ψ).unit.app (structureModule X) ≫
      (pushforward ψ).map (pullbackStructureModuleIso ψ).hom = u := key0
  have h := congrArg (fun k : structureModule X ⟶ (pushforward ψ).obj (structureModule Z) =>
    appO k ⊤ (1 : Γ(X, ⊤))) key
  have h2 : appO u ⊤ (1 : Γ(X, ⊤)) = (1 : Γ(Z, ⊤)) := map_one (ψ.app ⊤).hom
  have h3 : (pullbackStructureModuleIso ψ).hom.app ⊤
    (localPullback ψ (structureModule X) ⊤ (1 : Γ(X, ⊤))) = (1 : Γ(Z, ⊤)) := h.trans h2
  rw [← h3]
  exact congrArg (fun k => Hom.app k ⊤ (localPullback ψ (structureModule X) ⊤ (1 : Γ(X, ⊤))))
    (pullbackStructureModuleIso ψ).hom_inv_id

/-- Pullback preserves a scalar multiple relation between restrictions of global sections. -/
theorem smul_res_pullbackGlobal (M : X.Modules) {O : X.Opens} (p : Γ(X, O)) (m m' : Γ(M, ⊤))
    (h : p • restr M (le_top : O ≤ ⊤) m = restr M le_top m') :
    (ψ.app O).hom p • restr ((pullback ψ).obj M) (le_top : ψ ⁻¹ᵁ O ≤ ⊤) (localPullback ψ M ⊤ m) =
      restr ((pullback ψ).obj M) le_top (localPullback ψ M ⊤ m') := by
  have h1 := rs_localPullback ψ M (le_top : O ≤ ⊤) m
  have h2 := rs_localPullback ψ M (le_top : O ≤ ⊤) m'
  have h3 := localPullback_smul ψ M p (restr M le_top m)
  rw [h] at h3
  exact ((congrArg ((ψ.app O).hom p • ·) h1).trans h3.symm).trans h2.symm

private theorem frameLocus_pullbackGlobal {M : X.Modules} (s : Γ(M, ⊤)) :
    frameLocus (localPullback ψ M ⊤ s) = isoLocus ((pullback ψ).map (fromTop M s)) := by
  let θ : structureModule Z ⟶ (pullback ψ).obj M :=
    (pullbackStructureModuleIso ψ).inv ≫ (pullback ψ).map (fromTop M s)
  have h1 : appO θ ⊤ (1 : Γ(Z, ⊤)) = localPullback ψ M ⊤ s := by
    have h3 : appO θ ⊤ (1 : Γ(Z, ⊤)) = ((pullback ψ).map (fromTop M s)).app ⊤
        ((pullbackStructureModuleIso ψ).inv.app ⊤ (1 : Γ(Z, ⊤))) := rfl
    rw [h3, pullbackStructureModuleIso_inv_app_one]
    refine (FractionDescent.pull_map ψ (fromTop M s) (U := ⊤) (1 : Γ(X, ⊤))).trans ?_
    refine congrArg (localPullback ψ M ⊤) ?_
    exact (fromTop_app_apply M s ⊤ 1).trans (by rw [one_smul, rs_self])
  have hθ : fromTop _ (localPullback ψ M ⊤ s) = θ := by
    refine Scheme.Modules.hom_ext _ _ fun W => ?_
    ext a
    exact (fromTop_app_apply _ _ W a).trans (by rw [← h1]; exact (appO_eq_smul θ W a).symm)
  unfold frameLocus
  rw [hθ]
  exact isoLocus_comp_of_isIso_left _ _

/-- **Pullback of a frame.** If a global section `s` of a sheaf of modules is a frame on `V`, then
its pullback along `ψ` is a frame on `ψ⁻¹V`. -/
theorem IsFrameOn.pullbackGlobal {M : X.Modules} {s : Γ(M, ⊤)} {V : X.Opens}
    (hs : IsFrameOn s V) : IsFrameOn (localPullback ψ M ⊤ s) (ψ ⁻¹ᵁ V) := by
  apply (isFrameOn_frameLocus _).mono
  rw [frameLocus_pullbackGlobal]
  have h : IsIsoOn (fromTop M s) V := isFrameOn_iff.mp hs
  exact le_isoLocus_iff.mpr (h.pullback ψ)

/-- Let `S` be a frame cover of `M` and `s` a global section of `M`. If the pullback of `s` along
`ψ` is a frame near a point `z`, then `s` is a frame near `ψ z`. -/
theorem mem_frameLocus_of_pullbackGlobal {M : X.Modules} {Λ : Type*} {S : Λ → Γ(M, ⊤)}
    (hS : IsFrameCover S) (s : Γ(M, ⊤)) {z : Z} (hz : z ∈ frameLocus (localPullback ψ M ⊤ s)) :
    ψ z ∈ frameLocus s := by
  have hM : IsLineBundle M := by
    intro x
    obtain ⟨l, hl⟩ := hS x
    let V := frameLocus (S l)
    have hi : IsIso ((pullback V.ι).map (fromTop M (S l))) :=
      isIsoOn_iff_isIso_pullback.mp (isIsoOn_isoLocus _)
    exact ⟨V, hl, ⟨(asIso ((pullback V.ι).map (fromTop M (S l)))).symm ≪≫
      pullbackStructureModuleIso V.ι⟩⟩
  rw [frameLocus_pullbackGlobal] at hz
  exact isoLocus_pullback_map_le ψ hM (fromTop M s) hz

/-- Sections whose frame loci cover the image of `ψ` pull back to a frame cover. -/
theorem isFrameCover_pullbackGlobal {M : X.Modules} {Λ : Type*} {S : Λ → Γ(M, ⊤)}
    (h : ∀ z : Z, ∃ l, ψ z ∈ frameLocus (S l)) :
    IsFrameCover (fun l => localPullback ψ M ⊤ (S l)) := by
  intro z
  obtain ⟨l, hl⟩ := h z
  exact ⟨l, ((isFrameOn_frameLocus (S l)).pullbackGlobal ψ).le_frameLocus hl⟩

end Pullback

end AlgebraicGeometry.Scheme.Modules
