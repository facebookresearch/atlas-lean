/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ShortExactSequences
public import MathlibExt.AlgebraicGeometry.CoherentEuler.EulerCharacteristic
public import MathlibExt.AlgebraicGeometry.Modules.FlasqueAcyclic
public import MathlibExt.AlgebraicGeometry.SphericalTwists.CoherentClosure
public import MathlibExt.CategoryTheory.Abelian.KernelImage
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Quasi-coherent and coherent sheaves through their sections over affine open subsets

`IsCoh F` is the condition `IsQC F` together with finite generation of `Γ(F, U)` over `Γ(X, U)` for
every affine open subset `U`; it is meant for locally Noetherian schemes.

* `IsQC.isQuasicoherent`: a sheaf of modules with `IsQC` is quasi-coherent.
* `IsQC.of_local`: `IsQC` can be checked on small affine open subsets.
* `IsCoh.kernel`, `IsCoh.image`, `IsCoh.cokernel`, `IsCoh.of_X₁_X₃`: on a locally Noetherian scheme,
  coherent sheaves are stable under kernels, images, cokernels and extensions.
* `isCoh_structureModule`: the structure sheaf is coherent in this sense.
* `IsCoh.pushforward`: direct images along closed immersions keep `IsCoh`.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.Abelian

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

open CoherentCurveLinearSeries SectionExt AffineVanishing
open CoherentClosure (appLin)

universe u

variable {X : Scheme.{u}}

/-! ### Restriction of sections to basic open subsets -/

-- Restriction of sections of `F` along an inclusion of opens.
abbrev rs (F : X.Modules) {V U : X.Opens} (h : V ≤ U) (s : Γ(F, U)) : Γ(F, V) :=
  F.presheaf.map (homOfLE h).op s

-- Restriction of functions along an inclusion of opens.
abbrev ro {V U : X.Opens} (h : V ≤ U) (a : Γ(X, U)) : Γ(X, V) :=
  X.presheaf.map (homOfLE h).op a

theorem rs_rs (F : X.Modules) {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (s : Γ(F, U)) :
    rs F h' (rs F h s) = rs F (h'.trans h) s := res_res F _ _ _ s

theorem ro_ro {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (s : Γ(X, U)) :
    ro h' (ro h s) = ro (h'.trans h) s := res_res' _ _ _ s

/-- Restriction of sections is semilinear over the restriction of functions: this is
`AlgebraicGeometry.Scheme.Modules.map_smul`. -/
theorem rs_smul (F : X.Modules) {V U : X.Opens} (h : V ≤ U) (a : Γ(X, U)) (s : Γ(F, U)) :
    rs F h (a • s) = ro h a • rs F h s := Scheme.Modules.map_smul _ _ _ _

theorem rs_self (F : X.Modules) {U : X.Opens} (h : U ≤ U) (s : Γ(F, U)) : rs F h s = s := by
  have : (homOfLE h).op = 𝟙 (op U) := rfl
  rw [rs, this, CategoryTheory.Functor.map_id]
  rfl

theorem app_rs {F G : X.Modules} (φ : F ⟶ G) {V U : X.Opens} (h : V ≤ U) (s : Γ(F, U)) :
    φ.app V (rs F h s) = rs G h (φ.app U s) :=
  ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE h).op) s

theorem ro_pow {V U : X.Opens} (h : V ≤ U) (a : Γ(X, U)) (n : ℕ) :
    ro h (a ^ n) = ro h a ^ n := map_pow _ _ _

theorem rs_zero (F : X.Modules) {V U : X.Opens} (h : V ≤ U) : rs F h (0 : Γ(F, U)) = 0 :=
  map_zero _

theorem rs_sub (F : X.Modules) {V U : X.Opens} (h : V ≤ U) (s t : Γ(F, U)) :
    rs F h (s - t) = rs F h s - rs F h t := map_sub _ _ _

theorem rs_add (F : X.Modules) {V U : X.Opens} (h : V ≤ U) (s t : Γ(F, U)) :
    rs F h (s + t) = rs F h s + rs F h t := map_add _ _ _

theorem IsQC.tors' {F : X.Modules} (hF : IsQC F) {U : X.Opens} (hU : IsAffineOpen U)
    (f : Γ(X, U)) (s : Γ(F, U)) (h : rs F (X.basicOpen_le f) s = 0) : ∃ n : ℕ, f ^ n • s = 0 :=
  hF.tors hU f s h

theorem IsQC.ext' {F : X.Modules} (hF : IsQC F) {U : X.Opens} (hU : IsAffineOpen U)
    (f : Γ(X, U)) (t : Γ(F, X.basicOpen f)) :
    ∃ (n : ℕ) (s : Γ(F, U)), rs F (X.basicOpen_le f) s = ro (X.basicOpen_le f) f ^ n • t :=
  hF.ext hU f t

theorem IsQC.mk' {F : X.Modules}
    (tors : ∀ ⦃U : X.Opens⦄, IsAffineOpen U → ∀ (f : Γ(X, U)) (s : Γ(F, U)),
      rs F (X.basicOpen_le f) s = 0 → ∃ n : ℕ, f ^ n • s = 0)
    (ext : ∀ ⦃U : X.Opens⦄, IsAffineOpen U → ∀ (f : Γ(X, U)) (t : Γ(F, X.basicOpen f)),
      ∃ (n : ℕ) (s : Γ(F, U)), rs F (X.basicOpen_le f) s = ro (X.basicOpen_le f) f ^ n • t) :
    IsQC F := ⟨tors, ext⟩

/-! ### Comparison with quasi-coherence -/

-- The action of functions on the sections of a sheaf restricted along an open immersion.
private theorem restrict_smul {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] {F : X.Modules}
    (U : Y.Opens) (a : Γ(Y, U)) (s : Γ(F.restrict j, U)) :
    (show Γ(F, j ''ᵁ U) from a • s) = (j.appIso U).inv a • (show Γ(F, j ''ᵁ U) from s) := rfl

theorem rs_eq_zero_of_eq (F : X.Modules) {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ U)
    (e : W = V) (s : Γ(F, U)) (hs : rs F h s = 0) : rs F h' s = 0 := by
  subst e; exact hs

-- Restriction along an open immersion keeps `IsQC`.
private theorem IsQC.restrict {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] {F : X.Modules}
    (hF : IsQC F) : IsQC (F.restrict j) := by
  refine .mk' (fun U hU f s hs ↦ ?_) (fun U hU f t ↦ ?_)
  all_goals
    have hU' : IsAffineOpen (j ''ᵁ U) := hU.image_of_isOpenImmersion j
    let f' : Γ(X, j ''ᵁ U) := (j.appIso U).inv f
    have e : j ''ᵁ Y.basicOpen f = X.basicOpen f' := Scheme.image_basicOpen j f
  · obtain ⟨n, hn⟩ := hF.tors' hU' f' s
      (rs_eq_zero_of_eq F (j.image_mono (Y.basicOpen_le f)) _ e.symm s hs)
    refine ⟨n, ?_⟩
    refine (restrict_smul j U (f ^ n) s).trans ?_
    rw [map_pow]
    exact hn
  · obtain ⟨n, s, hs⟩ := hF.ext' hU' f' (rs F e.ge (show Γ(F, j ''ᵁ Y.basicOpen f) from t))
    refine ⟨n, s, ?_⟩
    have h := congrArg (rs F e.le) hs
    rw [rs_rs, rs_smul, rs_rs, rs_self, ro_pow, ro_ro] at h
    refine h.trans ?_
    refine Eq.trans ?_ (restrict_smul j _ _ t).symm
    rw [map_pow]
    congr 2
    exact (ConcreteCategory.congr_hom
      (j.appIso_inv_naturality (homOfLE (Y.basicOpen_le f)).op) f).symm

-- On the spectrum of a ring, a sheaf of modules with `IsQC` is associated to its global sections.
private theorem IsQC.isIso_fromTildeΓ {R : CommRingCat.{u}} {M : (Spec R).Modules} (hM : IsQC M) :
    IsIso M.fromTildeΓ := by
  refine (isIso_fromTildeΓ_iff_isLocalizing _).2 fun f ↦ ?_
  let a : Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).inv f
  let D : (Spec R).Opens := PrimeSpectrum.basicOpen f
  have e : (Spec R).basicOpen a = D := basicOpen_eq_of_affine f
  have hsmul (n : ℕ) {U : (Spec R).Opens} (x : Γ(M, U)) :
      f ^ n • x = ro (le_top : U ≤ ⊤) a ^ n • x := by
    rw [← ro_pow, ← map_pow]
    rfl
  have h₁ (x : Γ(M, D)) : ∃ (n : ℕ) (s : Γ(M, ⊤)), f ^ n • x = rs M le_top s := by
    obtain ⟨n, s, hs⟩ := hM.ext' (isAffineOpen_top _) a (rs M e.le x)
    refine ⟨n, s, ?_⟩
    have h := congrArg (rs M e.ge) hs
    rw [rs_rs, rs_smul, rs_rs, rs_self, ro_pow, ro_ro] at h
    exact (hsmul n x).trans h.symm
  have h₂ (s : Γ(M, ⊤)) (hs : rs M (le_top : D ≤ ⊤) s = 0) : ∃ n : ℕ, f ^ n • s = 0 := by
    obtain ⟨n, hn⟩ := hM.tors' (isAffineOpen_top _) a s (rs_eq_zero_of_eq M _ _ e s hs)
    refine ⟨n, (hsmul n s).trans ?_⟩
    rw [← hn, ← rs_self M le_top (a ^ n • s), rs_smul, rs_self, ro_pow]
  exact IsLocalizedModule.Away.mk_of_addCommGroup
    (Scheme.Modules.isUnit_algebraMap_end_of_le_basicOpen f le_rfl) h₁ h₂

/-- **Quasi-coherence from the sections over affine open subsets.** Let `F` be a sheaf of modules on
a scheme `X`. Suppose that, for every affine open subset `U` of `X` and every function `a` on `U`,
each section of `F` over `U` that is zero on the locus `D(a)` where `a` is invertible is killed by a
power of `a`, and each section of `F` over `D(a)` has a multiple by a power of `a` that is the
restriction of a section over `U` (`IsQC`). Then `F` is quasi-coherent. -/
theorem IsQC.isQuasicoherent {F : X.Modules} (hF : IsQC F) :
    SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) F :=
  CoherentClosure.QC.isQuasicoherent fun _ hU ↦
    isIso_fromTildeΓ_iff.1 (hF.restrict hU.fromSpec).isIso_fromTildeΓ

/-! ### Two out of three -/

section TwoOfThree

variable {S : ShortComplex X.Modules} (hS : S.ShortExact)
include hS

theorem IsQC.app_surjective (h₁ : IsQC S.X₁) {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Surjective (S.g.app U) := by
  exact surjective_of_van hS (acy_of_isAffineOpen S.X₁ h₁.isQuasicoherent hU 1 le_rfl)

private theorem app_f_injective (U : X.Opens) : Function.Injective (S.f.app U) := by
  have := hS.mono_f
  exact injective_app_of_mono S.f U

private theorem IsQC.of_X₁_X₂ (h₁ : IsQC S.X₁) (h₂ : IsQC S.X₂) : IsQC S.X₃ := by
  refine .mk' (fun U hU f s hs ↦ ?_) (fun U hU f t ↦ ?_)
  · obtain ⟨r, rfl⟩ := IsQC.app_surjective hS h₁ hU s
    rw [← app_rs] at hs
    obtain ⟨t, ht⟩ := Scheme.Modules.exists_app_eq_of_shortExact hS _ _ hs
    obtain ⟨n, q, hq⟩ := h₁.ext' hU f t
    obtain ⟨m, hm⟩ := h₂.tors' hU f (f ^ n • r - S.f.app U q) (by
      rw [rs_sub, sub_eq_zero, rs_smul, ← app_rs, hq, Scheme.Modules.Hom.app_smul, ht, ro_pow])
    refine ⟨m + n, ?_⟩
    have := congrArg (S.g.app U) hm
    rw [Scheme.Modules.Hom.app_smul, map_sub, app_comp_eq_zero, sub_zero,
      Scheme.Modules.Hom.app_smul, map_zero, smul_smul, ← pow_add] at this
    exact this
  · obtain ⟨r, rfl⟩ := IsQC.app_surjective hS h₁ (hU.basicOpen f) t
    obtain ⟨n, s, hs⟩ := h₂.ext' hU f r
    refine ⟨n, S.g.app U s, ?_⟩
    rw [← app_rs, hs, Scheme.Modules.Hom.app_smul]

private theorem IsQC.of_X₁_X₃ (h₁ : IsQC S.X₁) (h₃ : IsQC S.X₃) : IsQC S.X₂ := by
  refine .mk' (fun U hU f s hs ↦ ?_) (fun U hU f t ↦ ?_)
  · obtain ⟨n, hn⟩ := h₃.tors' hU f (S.g.app U s) (by rw [← app_rs, hs, map_zero])
    rw [← Scheme.Modules.Hom.app_smul] at hn
    obtain ⟨r, hr⟩ := Scheme.Modules.exists_app_eq_of_shortExact hS U _ hn
    obtain ⟨m, hm⟩ := h₁.tors' hU f r (app_f_injective hS _ (by
      rw [app_rs, hr, rs_smul, hs, smul_zero, map_zero]))
    refine ⟨m + n, ?_⟩
    rw [pow_add, mul_smul, ← hr, ← Scheme.Modules.Hom.app_smul, hm, map_zero]
  · obtain ⟨n, s, hs⟩ := h₃.ext' hU f (S.g.app _ t)
    obtain ⟨r, rfl⟩ := IsQC.app_surjective hS h₁ hU s
    rw [← app_rs, ← Scheme.Modules.Hom.app_smul, ← sub_eq_zero, ← map_sub] at hs
    obtain ⟨q, hq⟩ := Scheme.Modules.exists_app_eq_of_shortExact hS _ _ hs
    obtain ⟨m, p, hp⟩ := h₁.ext' hU f q
    refine ⟨m + n, f ^ m • r - S.f.app U p, ?_⟩
    rw [rs_sub, rs_smul, ← app_rs, hp, Scheme.Modules.Hom.app_smul, hq, ro_pow, smul_sub,
      sub_sub_cancel, smul_smul, pow_add]

end TwoOfThree

private theorem IsQC.of_iso {F G : X.Modules} (e : F ≅ G) (hF : IsQC F) : IsQC G := by
  refine .mk' (fun U hU f s hs ↦ ?_) (fun U hU f t ↦ ?_)
  · obtain ⟨n, hn⟩ := hF.tors' hU f (e.inv.app U s) (by rw [← app_rs, hs, map_zero])
    refine ⟨n, injective_app_of_mono e.inv U ?_⟩
    rw [Scheme.Modules.Hom.app_smul, hn, map_zero]
  · obtain ⟨n, s, hs⟩ := hF.ext' hU f (e.inv.app _ t)
    refine ⟨n, e.hom.app U s, injective_app_of_mono e.inv _ ?_⟩
    rw [app_rs, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.hom_inv_id,
      Scheme.Modules.Hom.app_smul]
    exact hs

/-! ### Locality -/

-- The quasi-coherence condition over one open subset.
def QCAt (F : X.Modules) (U : X.Opens) : Prop :=
  (∀ (f : Γ(X, U)) (s : Γ(F, U)), rs F (X.basicOpen_le f) s = 0 → ∃ n : ℕ, f ^ n • s = 0) ∧
  ∀ (f : Γ(X, U)) (t : Γ(F, X.basicOpen f)),
    ∃ (n : ℕ) (s : Γ(F, U)), rs F (X.basicOpen_le f) s = ro (X.basicOpen_le f) f ^ n • t

private theorem isQC_iff {F : X.Modules} : IsQC F ↔ ∀ U : X.Opens, IsAffineOpen U → QCAt F U :=
  ⟨fun h _ hU ↦ ⟨h.tors' hU, h.ext' hU⟩, fun h ↦ .mk' (fun _ hU ↦ (h _ hU).1) fun _ hU ↦ (h _ hU).2⟩

/-- Two sections of a sheaf of modules that agree on the members of an open cover are equal: this is
a case of `TopCat.Sheaf.eq_of_locally_eq'`. -/
theorem eq_of_cover (F : X.Modules) {ι : Type u} {U : X.Opens} (W : ι → X.Opens)
    (hW : ∀ i, W i ≤ U) (hU : U ≤ ⨆ i, W i) {s t : Γ(F, U)}
    (h : ∀ i, rs F (hW i) s = rs F (hW i) t) : s = t :=
  TopCat.Sheaf.eq_of_locally_eq' ⟨F.presheaf, F.isSheaf⟩ W U (fun i ↦ homOfLE (hW i)) hU s t h

/-- Sections of a sheaf of modules on the members of an open cover that agree on the pairwise
intersections come from a section: this is the existence part of
`TopCat.Sheaf.existsUnique_gluing'`. -/
theorem exists_glue_cover (F : X.Modules) {ι : Type u} {U : X.Opens} (W : ι → X.Opens)
    (hW : ∀ i, W i ≤ U) (hU : U ≤ ⨆ i, W i) (s : ∀ i, Γ(F, W i))
    (h : ∀ i j, rs F (inf_le_left : W i ⊓ W j ≤ W i) (s i) =
      rs F (inf_le_right : W i ⊓ W j ≤ W j) (s j)) :
    ∃ t : Γ(F, U), ∀ i, rs F (hW i) t = s i :=
  (TopCat.Sheaf.existsUnique_gluing' ⟨F.presheaf, F.isSheaf⟩ W U (fun i ↦ homOfLE (hW i)) hU s
    h).exists

private theorem exists_bound {ι : Type*} [Finite ι] (n : ι → ℕ) : ∃ N, ∀ i, n i ≤ N := by
  obtain ⟨N, hN⟩ := Set.finite_range n |>.bddAbove
  exact ⟨N, fun i ↦ hN ⟨i, rfl⟩⟩

-- The quasi-coherence condition over an affine open subset can be checked on a finite cover by
-- basic open subsets.
private theorem QCAt.of_cover (F : X.Modules) {U : X.Opens} (hU : IsAffineOpen U) {ι : Type u}
    [Finite ι] (g : ι → Γ(X, U)) (hg : U ≤ ⨆ i, X.basicOpen (g i))
    (h : ∀ i, ∀ W : X.Opens, IsAffineOpen W → W ≤ X.basicOpen (g i) → QCAt F W) : QCAt F U := by
  have hW (i : ι) : IsAffineOpen (X.basicOpen (g i)) := hU.basicOpen _
  have hle (i : ι) : X.basicOpen (g i) ≤ U := X.basicOpen_le _
  have hb {V : X.Opens} (hV : V ≤ U) (f : Γ(X, U)) :
      X.basicOpen (ro hV f) = V ⊓ X.basicOpen f := X.basicOpen_res _ _
  constructor
  · intro f s hs
    have key (i : ι) : ∃ n : ℕ, ro (hle i) f ^ n • rs F (hle i) s = 0 := by
      refine (h i _ (hW i) le_rfl).1 _ _ ?_
      rw [rs_rs, ← rs_rs F (X.basicOpen_le f) ((hb (hle i) f).le.trans inf_le_right), hs, rs_zero]
    choose n hn using key
    obtain ⟨N, hN⟩ := exists_bound n
    refine ⟨N, eq_of_cover F _ hle hg fun i ↦ ?_⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (hN i)
    rw [rs_smul, ro_pow, hk, pow_add, mul_smul, hn, smul_zero, rs_zero]
  · intro f t
    have hbf (i : ι) : X.basicOpen (ro (hle i) f) ≤ X.basicOpen f :=
      (hb (hle i) f).le.trans inf_le_right
    have key (i : ι) := (h i _ (hW i) le_rfl).2 (ro (hle i) f) (rs F (hbf i) t)
    choose n s hs using key
    obtain ⟨N, hN⟩ := exists_bound n
    choose k hk using fun i ↦ Nat.exists_eq_add_of_le' (hN i)
    have key₂ (i : ι) : ∃ r : Γ(F, X.basicOpen (g i)), rs F (X.basicOpen_le (ro (hle i) f)) r =
        ro (X.basicOpen_le (ro (hle i) f)) (ro (hle i) f) ^ N • rs F (hbf i) t :=
      ⟨ro (hle i) f ^ k i • s i, by rw [rs_smul, hs, smul_smul, ro_pow, ← pow_add, ← hk]⟩
    choose s' hs' using key₂
    have key' (p : ι × ι) : ∃ m : ℕ,
        ro (inf_le_left.trans (hle p.1) : X.basicOpen (g p.1) ⊓ X.basicOpen (g p.2) ≤ U) f ^ m •
          (rs F (inf_le_left : X.basicOpen (g p.1) ⊓ X.basicOpen (g p.2) ≤ _) (s' p.1) -
            rs F (inf_le_right : X.basicOpen (g p.1) ⊓ X.basicOpen (g p.2) ≤ _) (s' p.2)) = 0 := by
      have hij : IsAffineOpen (X.basicOpen (g p.1) ⊓ X.basicOpen (g p.2)) := by
        rw [← X.basicOpen_mul]; exact hU.basicOpen _
      refine (h p.1 _ hij inf_le_left).1 _ _ ?_
      have e := hb (inf_le_left.trans (hle p.1) : X.basicOpen (g p.1) ⊓ X.basicOpen (g p.2) ≤ U) f
      have h₁ : X.basicOpen (ro (inf_le_left.trans (hle p.1) :
          X.basicOpen (g p.1) ⊓ X.basicOpen (g p.2) ≤ U) f) ≤
            X.basicOpen (ro (hle p.1) f) := by
        rw [e, hb]; exact inf_le_inf_right _ inf_le_left
      have h₂ : X.basicOpen (ro (inf_le_left.trans (hle p.1) :
          X.basicOpen (g p.1) ⊓ X.basicOpen (g p.2) ≤ U) f) ≤
            X.basicOpen (ro (hle p.2) f) := by
        rw [e, hb]; exact inf_le_inf_right _ inf_le_right
      rw [rs_sub, rs_rs, rs_rs, sub_eq_zero, ← rs_rs F (X.basicOpen_le _) h₁, hs',
        ← rs_rs F (X.basicOpen_le _) h₂, hs', rs_smul, rs_smul, rs_rs, rs_rs, ro_pow, ro_pow,
        ro_ro, ro_ro, ro_ro, ro_ro]
    choose m hm using key'
    obtain ⟨M, hM⟩ := exists_bound m
    obtain ⟨r, hr⟩ := exists_glue_cover F _ hle hg (fun i ↦ ro (hle i) f ^ M • s' i) (by
      intro i j
      obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le' (hM (i, j))
      rw [rs_smul, rs_smul, ro_pow, ro_pow, ro_ro, ro_ro, ← sub_eq_zero, ← smul_sub, hl, pow_add,
        mul_smul]
      exact (congrArg _ (hm (i, j))).trans (smul_zero _))
    refine ⟨M + N, r, ?_⟩
    refine eq_of_cover F (fun i ↦ X.basicOpen (ro (hle i) f)) hbf ?_ fun i ↦ ?_
    · intro x hx
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hg (X.basicOpen_le f hx))
      exact Opens.mem_iSup.2 ⟨i, by rw [hb]; exact ⟨hi, hx⟩⟩
    · rw [rs_rs, ← rs_rs F (hle i) (X.basicOpen_le _), hr, rs_smul, hs', smul_smul, rs_smul,
        ro_pow, ro_pow, ro_ro, ro_ro, ← pow_add]

-- Every open cover of an affine open subset is refined by a finite cover by basic open
-- subsets.
theorem exists_basicOpen_cover {U : X.Opens} (hU : IsAffineOpen U) (P : X.Opens → Prop)
    (hP : ∀ V W : X.Opens, W ≤ V → P V → P W) (h : ∀ x ∈ U, ∃ V : X.Opens, x ∈ V ∧ P V) :
    ∃ t : Finset Γ(X, U), Ideal.span (t : Set Γ(X, U)) = ⊤ ∧ ∀ g ∈ t, P (X.basicOpen g) := by
  let S : Set Γ(X, U) := {g | P (X.basicOpen g)}
  have hS : Ideal.span S = ⊤ := by
    refine hU.self_le_iSup_basicOpen_iff.1 fun x hx ↦ ?_
    obtain ⟨V, hxV, hV⟩ := h x hx
    obtain ⟨g, hgV, hxg⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hx
    exact Opens.mem_iSup.2 ⟨⟨g, hP _ _ hgV hV⟩, hxg⟩
  obtain ⟨t, htS, ht⟩ := (Ideal.span_eq_top_iff_finite S).1 hS
  exact ⟨t, ht, fun g hg ↦ htS hg⟩

-- Quasi-coherence is local.
theorem IsQC.of_local {F : X.Modules}
    (h : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ ∀ W : X.Opens, IsAffineOpen W → W ≤ V → QCAt F W) :
    IsQC F := by
  refine isQC_iff.2 fun U hU ↦ ?_
  obtain ⟨t, ht, htP⟩ := exists_basicOpen_cover hU
    (fun V ↦ ∀ W : X.Opens, IsAffineOpen W → W ≤ V → QCAt F W)
    (fun V W hWV hV W' hW' hle ↦ hV W' hW' (hle.trans hWV)) fun x _ ↦ h x
  exact QCAt.of_cover F hU (ι := t) (fun g ↦ (g : Γ(X, U)))
    ((hU.self_le_iSup_basicOpen_iff (s := (t : Set Γ(X, U)))).2 ht)
    fun i ↦ htP i.1 i.2

/-! ### Kernels, images and cokernels -/

theorem IsQC.of_zero {F : X.Modules} (hF : IsZero F) : IsQC F := by
  have (U : X.Opens) : Subsingleton Γ(F, U) := by
    refine subsingleton_of_forall_eq 0 fun s ↦ ?_
    obtain ⟨φ, rfl⟩ := (secEquiv U F).surjective s
    rw [hF.eq_of_tgt φ 0, secEquiv_eq]
    rfl
  exact .mk' (fun U _ f s _ ↦ ⟨0, Subsingleton.elim _ _⟩)
    fun U _ f t ↦ ⟨0, 0, Subsingleton.elim _ _⟩

-- The kernel of a morphism of quasi-coherent sheaves is quasi-coherent.
private theorem IsQC.of_exact {S : ShortComplex X.Modules} (hS : S.Exact) [Mono S.f]
    (h₂ : IsQC S.X₂) (h₃ : IsQC S.X₃) : IsQC S.X₁ := by
  refine .mk' (fun U hU f s hs ↦ ?_) (fun U hU f t ↦ ?_)
  · obtain ⟨n, hn⟩ := h₂.tors' hU f (S.f.app U s) (by rw [← app_rs, hs, map_zero])
    refine ⟨n, injective_app_of_mono S.f U ?_⟩
    rw [Scheme.Modules.Hom.app_smul, hn, map_zero]
  · obtain ⟨n, s, hs⟩ := h₂.ext' hU f (S.f.app _ t)
    obtain ⟨m, hm⟩ := h₃.tors' hU f (S.g.app U s) (by
      rw [← app_rs, hs, Scheme.Modules.Hom.app_smul, app_comp_eq_zero, smul_zero])
    rw [← Scheme.Modules.Hom.app_smul] at hm
    obtain ⟨r, hr⟩ := exists_app_eq_of_exact hS U _ hm
    refine ⟨m + n, r, injective_app_of_mono S.f _ ?_⟩
    rw [app_rs, hr, rs_smul, hs, Scheme.Modules.Hom.app_smul, smul_smul, ro_pow, pow_add]

section Coherent

variable {F G : X.Modules} (φ : F ⟶ G)

theorem IsQC.kernel (hF : IsQC F) (hG : IsQC G) : IsQC (kernel φ) :=
  IsQC.of_exact (S := ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ))
    (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel φ)) hF hG

private theorem IsQC.image (hF : IsQC F) (hG : IsQC G) : IsQC (Abelian.image φ) :=
  IsQC.of_X₁_X₂ (Abelian.kernelImageSES_shortExact φ) (hF.kernel φ hG) hF

theorem IsQC.cokernel (hF : IsQC F) (hG : IsQC G) : IsQC (cokernel φ) :=
  IsQC.of_X₁_X₂ (ShortComplex.kernelSequence_shortExact (cokernel.π φ)) (hF.image φ hG) hG

-- Coherent sheaves of modules: quasi-coherent, with finitely generated modules of sections over
-- affine open subsets. (On a locally noetherian scheme.)
structure IsCoh (F : X.Modules) : Prop where
  isQC : IsQC F
  finite : ∀ U : X.Opens, IsAffineOpen U → Module.Finite Γ(X, U) Γ(F, U)

theorem IsCoh.of_iso (e : F ≅ G) (hF : IsCoh F) : IsCoh G where
  isQC := hF.isQC.of_iso e
  finite U hU := by
    have := hF.finite U hU
    refine Module.Finite.of_surjective (appLin e.hom U) fun s ↦ ⟨e.inv.app U s, ?_⟩
    change (e.inv ≫ e.hom).app U s = s
    rw [e.inv_hom_id]
    rfl

variable [IsLocallyNoetherian X]

theorem isNoetherianRing_of_isAffineOpen {U : X.Opens} (hU : IsAffineOpen U) :
    IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩

private theorem IsCoh.of_mono [Mono φ] (hF : IsQC F) (hG : IsCoh G) : IsCoh F where
  isQC := hF
  finite U hU := by
    have := hG.finite U hU
    have := isNoetherianRing_of_isAffineOpen hU
    exact Module.Finite.of_injective (appLin φ U) (injective_app_of_mono φ U)

omit [IsLocallyNoetherian X] in
theorem IsCoh.of_X₁_X₂ {S : ShortComplex X.Modules} (hS : S.ShortExact) (h₁ : IsQC S.X₁)
    (h₂ : IsCoh S.X₂) : IsCoh S.X₃ where
  isQC := .of_X₁_X₂ hS h₁ h₂.isQC
  finite U hU := by
    have := h₂.finite U hU
    exact Module.Finite.of_surjective (appLin S.g U) (h₁.app_surjective hS hU)

omit [IsLocallyNoetherian X] in
theorem IsCoh.of_X₁_X₃ {S : ShortComplex X.Modules} (hS : S.ShortExact) (h₁ : IsCoh S.X₁)
    (h₃ : IsCoh S.X₃) : IsCoh S.X₂ where
  isQC := .of_X₁_X₃ hS h₁.isQC h₃.isQC
  finite U hU := by
    have := h₁.finite U hU
    have := h₃.finite U hU
    have hk : LinearMap.ker (appLin S.g U) = LinearMap.range (appLin S.f U) := by
      ext s
      constructor
      · exact Scheme.Modules.exists_app_eq_of_shortExact hS U s
      · rintro ⟨t, rfl⟩
        exact app_comp_eq_zero S U t
    have : Module.Finite Γ(X, U) (LinearMap.ker (appLin S.g U)) := by
      rw [hk]; infer_instance
    have : Module.Finite Γ(X, U) (Γ(S.X₂, U) ⧸ LinearMap.ker (appLin S.g U)) :=
      Module.Finite.equiv ((appLin S.g U).quotKerEquivOfSurjective
        (h₁.isQC.app_surjective hS hU)).symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker (appLin S.g U))

theorem IsCoh.kernel (hF : IsCoh F) (hG : IsQC G) : IsCoh (kernel φ) :=
  .of_mono (kernel.ι φ) (hF.isQC.kernel φ hG) hF

omit [IsLocallyNoetherian X] in
theorem IsCoh.image (hF : IsCoh F) (hG : IsQC G) : IsCoh (Abelian.image φ) :=
  .of_X₁_X₂ (Abelian.kernelImageSES_shortExact φ) (hF.isQC.kernel φ hG) hF

omit [IsLocallyNoetherian X] in
theorem IsCoh.cokernel (hF : IsQC F) (hG : IsCoh G) : IsCoh (cokernel φ) :=
  .of_X₁_X₂ (ShortComplex.kernelSequence_shortExact (cokernel.π φ)) (hF.image φ hG.isQC) hG

end Coherent

/-! ### The structure sheaf -/

theorem isQC_structureModule : IsQC (structureModule X) := by
  refine .mk' (fun U hU f s hs ↦ ?_) (fun U hU f t ↦ ?_)
  · have := hU.isLocalization_basicOpen f
    obtain ⟨⟨_, n, rfl⟩, h⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f)
      Γ(X, X.basicOpen f) (show Γ(X, U) from s)).1 hs
    exact ⟨n, h⟩
  · have := hU.isLocalization_basicOpen f
    obtain ⟨⟨s, _, n, rfl⟩, h⟩ := IsLocalization.surj (Submonoid.powers f)
      (show Γ(X, X.basicOpen f) from t)
    refine ⟨n, s, ?_⟩
    rw [← ro_pow]
    exact h.symm.trans (mul_comm _ _)

theorem isCoh_structureModule : IsCoh (structureModule X) where
  isQC := isQC_structureModule
  finite U _ := inferInstanceAs (Module.Finite Γ(X, U) Γ(X, U))

/-! ### Direct images -/

section DirectImage

variable {X' : Scheme.{u}} (π : X' ⟶ X)

-- The direct image of a quasi-coherent sheaf along a morphism for which the preimages of affine
-- open subsets are affine is quasi-coherent.
private theorem IsQC.pushforward {F : X'.Modules} (hF : IsQC F) [IsAffineHom π] :
    IsQC ((Scheme.Modules.pushforward π).obj F) := by
  refine .mk' (fun U hU f s hs ↦ ?_) (fun U hU f t ↦ ?_)
  · have hU' : IsAffineOpen (π ⁻¹ᵁ U) := hU.preimage π
    obtain ⟨n, hn⟩ := hF.tors' hU' (π.app U f) s
      (rs_eq_zero_of_eq F (V := π ⁻¹ᵁ X.basicOpen f) (π.preimage_mono (X.basicOpen_le f)) _
        (π.preimage_basicOpen f).symm s hs)
    refine ⟨n, ?_⟩
    change π.app U (f ^ n) • (show Γ(F, π ⁻¹ᵁ U) from s) = 0
    rw [map_pow]
    exact hn
  · have hU' : IsAffineOpen (π ⁻¹ᵁ U) := hU.preimage π
    have e : π ⁻¹ᵁ X.basicOpen f = X'.basicOpen (π.app U f) := π.preimage_basicOpen f
    obtain ⟨n, s, hs⟩ := hF.ext' hU' (π.app U f) (rs F e.ge (show Γ(F, π ⁻¹ᵁ X.basicOpen f) from t))
    refine ⟨n, s, ?_⟩
    have h := congrArg (rs F e.le) hs
    rw [rs_rs, rs_smul, rs_rs, rs_self, ro_pow, ro_ro] at h
    refine h.trans ?_
    change _ = π.app _ (ro (X.basicOpen_le f) f ^ n) • (show Γ(F, π ⁻¹ᵁ X.basicOpen f) from t)
    rw [map_pow]
    congr 2
    exact (ConcreteCategory.congr_hom (π.naturality (homOfLE (X.basicOpen_le f)).op) f).symm

theorem IsCoh.pushforward {F : X'.Modules} (hF : IsCoh F) [IsClosedImmersion π] :
    IsCoh ((Scheme.Modules.pushforward π).obj F) where
  isQC := hF.isQC.pushforward π
  finite U hU := by
    obtain ⟨t, ht⟩ := (hF.finite _ (hU.preimage π)).fg_top
    let T : Finset Γ((Scheme.Modules.pushforward π).obj F, U) := t
    have key (x : Γ(F, π ⁻¹ᵁ U)) (hx : x ∈ Submodule.span Γ(X', π ⁻¹ᵁ U)
        (t : Set Γ(F, π ⁻¹ᵁ U))) :
        (show Γ((Scheme.Modules.pushforward π).obj F, U) from x) ∈
          Submodule.span Γ(X, U) (T : Set Γ((Scheme.Modules.pushforward π).obj F, U)) := by
      induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul a x _ hx =>
        obtain ⟨r, rfl⟩ := π.app_surjective U hU a
        exact Submodule.smul_mem _ r hx
    exact ⟨⟨T, top_le_iff.1 fun x _ ↦ key x (ht ▸ Submodule.mem_top)⟩⟩

end DirectImage

end MathlibExt.AlgebraicGeometry.ModulesCohomology
