/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ShortExactSequences
public import MathlibExt.AlgebraicGeometry.CoherentEuler.Extension
public import MathlibExt.AlgebraicGeometry.SphericalTwists.ProductBaseChange
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic

/-!
# Dévissage of coherent sheaves

* `coherent_devissage`: let `X` be a Noetherian scheme on which intersections of affine open subsets
  are affine, and let `P` be a property of coherent sheaves on `X`. Suppose that `P` is invariant
  under isomorphisms, that it holds for the zero sheaf, that in a short exact sequence it passes
  from the outer terms to the middle one and from the last two terms to the first, and that it holds
  for the structure sheaf of an integral closed subscheme as soon as it holds for all coherent
  sheaves supported in a smaller closed subset. Then `P` holds for all coherent sheaves. The
  statement is relative to a closed subset which contains all the supports.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.Abelian

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

open CoherentCurveLinearSeries SectionExt
open CoherentClosure (appLin)
open LineSectionScalars (fromTop)

universe u

variable {X : Scheme.{u}}

-- A nonzero sheaf of modules on a locally Noetherian scheme has a section over an affine open
-- subset whose annihilator is the prime ideal of a point.
private theorem exists_section_of_point [IsLocallyNoetherian X] {Q : X.Modules}
    (hne : ¬ IsZero Q) : ∃ (V : X.Opens) (_ : IsAffineOpen V) (x : X) (_ : x ∈ V) (e : Γ(Q, V)),
      ∀ b : Γ(X, V), b • e = 0 ↔ x ∉ X.basicOpen b := by
  have h : ∃ V : X.Opens, IsAffineOpen V ∧ ¬ Subsingleton Γ(Q, V) := by
    by_contra! h
    exact hne (isZero_of_affine h)
  obtain ⟨V, hV, hV'⟩ := h
  have := not_subsingleton_iff_nontrivial.1 hV'
  have := isNoetherianRing_of_isAffineOpen hV
  obtain ⟨p, hp⟩ := associatedPrimes.nonempty Γ(X, V) Γ(Q, V)
  obtain ⟨hp', e, he⟩ := Submodule.isAssociatedPrime_iff.1 hp
  let y : PrimeSpectrum Γ(X, V) := ⟨p, hp'⟩
  have hx : hV.fromSpec y ∈ V := by
    have : hV.fromSpec y ∈ Set.range hV.fromSpec := ⟨y, rfl⟩
    rwa [hV.range_fromSpec] at this
  refine ⟨V, hV, hV.fromSpec y, hx, e, fun b ↦ ?_⟩
  have h₁ := hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨_, hx⟩ b
  have h₂ : hV.primeIdealOf ⟨_, hx⟩ = y :=
    hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf ⟨_, hx⟩)
  rw [h₁, h₂, not_not]
  change _ ↔ b ∈ p
  rw [he, Submodule.mem_colon_singleton, Submodule.mem_bot]

private theorem factorThruImage_app_eq_zero_iff {F G : X.Modules} (φ : F ⟶ G) (U : X.Opens)
    (s : Γ(F, U)) : (Abelian.factorThruImage φ).app U s = 0 ↔ φ.app U s = 0 := by
  have h := app_image_fac φ U s
  constructor
  · intro h'
    rw [← h, h', map_zero]
  · intro h'
    exact injective_app_of_mono (Abelian.image.ι φ) U ((h.trans h').trans (map_zero _).symm)

section Step

variable {V : X.Opens} {Q : X.Modules} (e : Γ(Q, V))

-- The map from the structure sheaf to the extension of `Q` given by a section over `V`.
def secMap : structureModule X ⟶ loc V Q :=
  fromTop _ (locMk V Q ⊤ (rs Q inf_le_left e))

theorem locSec_secMap (U : X.Opens) (a : Γ(X, U)) :
    locSec V Q U ((secMap e).app U a) =
      ro (inf_le_right : V ⊓ U ≤ U) a • rs Q (inf_le_left : V ⊓ U ≤ V) e := by
  rw [secMap, fromTop_app_apply, locSec_smul, locSec_rs, locSec_locMk, rs_rs]

variable {e} {x : X} (hV : IsAffineOpen V) (hxV : x ∈ V) (hQ : IsQC Q)
  (he : ∀ b : Γ(X, V), b • e = 0 ↔ x ∉ X.basicOpen b)
include hV hxV hQ he

private theorem secMap_app_eq_zero_iff (U : X.Opens) (a : Γ(X, U)) :
    (secMap e).app U a = 0 ↔ x ∉ X.basicOpen a := by
  have h₀ : (secMap e).app U a = 0 ↔
      ro (inf_le_right : V ⊓ U ≤ U) a • rs Q (inf_le_left : V ⊓ U ≤ V) e = 0 := by
    rw [← locSec_secMap]
    exact ⟨fun h ↦ by rw [h, locSec_zero], fun h ↦ locSec_injective V Q U (h.trans
      (locSec_zero V Q U).symm)⟩
  -- On a basic open subset `D(g)` of `V` inside `U`, a multiple of `a` extends to `V`.
  have key (g : Γ(X, V)) (hg : X.basicOpen g ≤ U) : ∃ (n : ℕ) (b : Γ(X, V)),
      ro (X.basicOpen_le g) b = ro (X.basicOpen_le g) g ^ n * ro hg a :=
    isQC_structureModule.ext' hV g (ro hg a)
  have hD (g b : Γ(X, V)) (hg : X.basicOpen g ≤ U) (n : ℕ)
      (h : ro (X.basicOpen_le g) b = ro (X.basicOpen_le g) g ^ n * ro hg a)
      (hx : x ∈ X.basicOpen g) : x ∈ X.basicOpen b ↔ x ∈ X.basicOpen a := by
    have h₁ : X.basicOpen (ro (X.basicOpen_le g) b) = X.basicOpen g ⊓ X.basicOpen b :=
      X.basicOpen_res _ _
    have h₂ : X.basicOpen (ro hg a) = X.basicOpen g ⊓ X.basicOpen a := X.basicOpen_res _ _
    have hu : IsUnit (ro (X.basicOpen_le g) g ^ n) :=
      (X.toRingedSpace.isUnit_res_basicOpen g).pow n
    have h₃ : X.basicOpen (ro (X.basicOpen_le g) b) = X.basicOpen (ro hg a) := by
      rw [h, X.basicOpen_mul, X.basicOpen_of_isUnit hu, inf_eq_right.2 (X.basicOpen_le _)]
    rw [h₁, h₂] at h₃
    exact ⟨fun hb ↦ (h₃.le ⟨hx, hb⟩).2, fun ha ↦ (h₃.ge ⟨hx, ha⟩).2⟩
  rw [h₀]
  constructor
  · intro h hx
    obtain ⟨g, hgU, hxg⟩ := hV.exists_basicOpen_le ⟨x, X.basicOpen_le a hx⟩ hxV
    obtain ⟨n, b, hb⟩ := key g hgU
    have h₁ : rs Q (X.basicOpen_le g) (b • e) = 0 := by
      have h₂ := congrArg (rs Q (le_inf (X.basicOpen_le g) hgU)) h
      rw [rs_smul, ro_ro, rs_rs, rs_zero] at h₂
      rw [rs_smul, hb, mul_smul, h₂, smul_zero]
    obtain ⟨m, hm⟩ := hQ.tors' hV g _ h₁
    rw [smul_smul, he] at hm
    refine hm ?_
    rw [X.basicOpen_mul]
    refine ⟨?_, (hD g b hgU n hb hxg).2 hx⟩
    rcases m with _ | m
    · rw [pow_zero, X.basicOpen_of_isUnit isUnit_one]
      exact hxV
    · rw [X.basicOpen_pow g m.succ_pos]
      exact hxg
  · intro hx
    refine eq_of_local fun y hy ↦ ?_
    obtain ⟨g, hgU, hyg⟩ := hV.exists_basicOpen_le ⟨y, hy.2⟩ hy.1
    refine ⟨X.basicOpen g, le_inf (X.basicOpen_le g) hgU, hyg, ?_⟩
    rw [rs_smul, ro_ro, rs_rs, rs_zero]
    have hu : IsUnit (ro (X.basicOpen_le g) g) := X.toRingedSpace.isUnit_res_basicOpen g
    by_cases hxg : x ∈ X.basicOpen g
    · obtain ⟨n, b, hb⟩ := key g hgU
      have hbx : b • e = 0 := (he b).2 fun h ↦ hx ((hD g b hgU n hb hxg).1 h)
      have h₂ := congrArg (rs Q (X.basicOpen_le g)) hbx
      rw [rs_smul, hb, mul_smul, rs_zero] at h₂
      exact (hu.pow n).smul_left_cancel.1 (h₂.trans (smul_zero _).symm)
    · have hge : g • e = 0 := (he g).2 hxg
      have h₂ := congrArg (rs Q (X.basicOpen_le g)) hge
      rw [rs_smul, rs_zero] at h₂
      have h₃ : rs Q (X.basicOpen_le g) e = 0 :=
        hu.smul_left_cancel.1 (h₂.trans (smul_zero _).symm)
      rw [h₃, smul_zero]

private theorem secMap_app_eq_zero_iff_toPush [QuasiCompact (X.fromSpecResidueField x)]
    (U : X.Opens) (hU : IsAffineOpen U) (a : Γ(X, U)) :
    (Abelian.factorThruImage (secMap e)).app U a = 0 ↔ (toPush (ptClosureι x)).app U a = 0 := by
  refine (factorThruImage_app_eq_zero_iff (secMap e) U a).trans
    ((secMap_app_eq_zero_iff hV hxV hQ he U a).trans ?_)
  rw [toPush_app]
  exact (ptClosureι_app_eq_zero_iff x hU a).symm

-- The image of the structure sheaf is the structure sheaf of the closure of the point.
private def imageIso [QuasiCompact (X.fromSpecResidueField x)] : Abelian.image (secMap e) ≅
    (Scheme.Modules.pushforward (ptClosureι x)).obj (structureModule (ptClosure x)) :=
  isoOfKer (Abelian.factorThruImage (secMap e)) (toPush (ptClosureι x))
    (secMap_app_eq_zero_iff_toPush hV hxV hQ he)

end Step

/-! ### Dévissage -/

section Devissage

variable [IsLocallyNoetherian X] (hX : AffInf X) (T₀ : Set X) (P : X.Modules → Prop)
  (iso : ∀ {F G : X.Modules}, (F ≅ G) → P F → P G)
  (ext₂ : ∀ S : ShortComplex X.Modules, S.ShortExact → IsCoh S.X₁ → IsCoh S.X₂ → IsCoh S.X₃ →
    SuppIn S.X₂ T₀ → P S.X₁ → P S.X₃ → P S.X₂)
  (ext₁ : ∀ S : ShortComplex X.Modules, S.ShortExact → IsCoh S.X₁ → IsCoh S.X₂ → IsCoh S.X₃ →
    SuppIn S.X₂ T₀ → P S.X₂ → P S.X₃ → P S.X₁)
  (integral : ∀ (Z : Scheme.{u}) (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z],
    Set.range i ⊆ T₀ → (∀ T' : Set X, IsClosed T' → T' ⊂ Set.range i → ∀ F : X.Modules,
      IsCoh F → SuppIn F T' → P F) → P ((Scheme.Modules.pushforward i).obj (structureModule Z)))

omit [IsLocallyNoetherian X] in
-- The pullback of a subsheaf of the extension of `Q` along `Q ⟶ loc V Q`, as a short exact
-- sequence.
private theorem exists_pullback_seq {Q N G₂ : X.Modules} (η : Q ⟶ N) (m : G₂ ⟶ N) [Mono m]
    (h : m ≫ cokernel.π η = 0) :
    ∃ (a : kernel η ⟶ kernel (η ≫ cokernel.π m)) (b : kernel (η ≫ cokernel.π m) ⟶ G₂)
      (w : a ≫ b = 0), (ShortComplex.mk a b w).ShortExact := by
  let g := kernel.ι (η ≫ cokernel.π m)
  have hg : (g ≫ η) ≫ cokernel.π m = 0 := by rw [Category.assoc, kernel.condition]
  let b : kernel (η ≫ cokernel.π m) ⟶ G₂ := Abelian.monoLift m (g ≫ η) hg
  have hb : b ≫ m = g ≫ η := Abelian.monoLift_comp m (g ≫ η) hg
  let a : kernel η ⟶ kernel (η ≫ cokernel.π m) :=
    kernel.lift _ (kernel.ι η) (by rw [← Category.assoc, kernel.condition, zero_comp])
  have ha : a ≫ g = kernel.ι η := kernel.lift_ι _ _ _
  have w : a ≫ b = 0 := by
    rw [← cancel_mono m, Category.assoc, hb, ← Category.assoc, ha, kernel.condition, zero_comp]
  have hma : Mono a := by
    have : Mono (a ≫ g) := ha ▸ inferInstance
    exact mono_of_mono a g
  have heb : Epi b := by
    refine (Scheme.Modules.Hom.epi_iff_locallySurjective b).2 fun U s x hx ↦ ?_
    have ht : (cokernel.π η).app U (m.app U s) = 0 :=
      congrArg (fun ψ ↦ Scheme.Modules.Hom.app ψ U s) h
    obtain ⟨W, i, hxW, q, hq⟩ := exists_local_preimage η (m.app U s) ht x hx
    have hq' : η.app W q = m.app W (rs G₂ i s) := hq.trans (app_rs m i s).symm
    obtain ⟨t, ht'⟩ := exists_kernel_ι_eq (η ≫ cokernel.π m) W q (by
      have := app_cokernel_π m W (rs G₂ i s)
      rw [← hq'] at this
      exact this)
    refine ⟨W, i, hxW, t, injective_app_of_mono m W ?_⟩
    have h₁ : m.app W (b.app W t) = η.app W (g.app W t) :=
      congrArg (fun ψ ↦ Scheme.Modules.Hom.app ψ W t) hb
    rw [h₁, ht', hq']
  refine ⟨a, b, w, ?_⟩
  exact
    { exact := ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
        (fun k hk ↦ kernel.lift η (k ≫ g) (by
          rw [Category.assoc, ← hb, ← Category.assoc, hk, zero_comp]))
        (fun k hk ↦ by
          rw [← cancel_mono g, Category.assoc, ha, kernel.lift_ι])
        fun k hk l hl ↦ by
          rw [← cancel_mono (kernel.ι η), kernel.lift_ι, ← hl, Category.assoc, ha]) }

include hX iso ext₂ ext₁ integral in
-- A nonzero coherent sheaf supported in `T` has a nonzero coherent subsheaf satisfying `P`, when
-- all coherent sheaves with smaller support satisfy `P`.
private theorem exists_good_sub {Q : X.Modules} (hQ : IsCoh Q) {T : Set X} (hT : IsClosed T)
    (hT₀ : T ⊆ T₀) (hQT : SuppIn Q T)
    (IH : ∀ T' : Set X, IsClosed T' → T' ⊂ T → ∀ F : X.Modules, IsCoh F → SuppIn F T' → P F)
    (hne : ¬ IsZero Q) :
    ∃ (G : X.Modules) (g : G ⟶ Q), Mono g ∧ IsCoh G ∧ ¬ IsZero G ∧ P G := by
  obtain ⟨V, hV, x, hxV, e, he⟩ := exists_section_of_point hne
  let N := loc V Q
  let η : Q ⟶ N := locUnit V Q
  have hN : IsQC N := hQ.isQC.loc hX hV
  have hT' : IsClosed (T \ V) := hT.sdiff V.isOpen
  have hssub : T \ V ⊂ T := by
    refine ⟨Set.sdiff_subset, fun h ↦ ?_⟩
    have hd : Disjoint (V : Set X) T := Set.disjoint_left.2 fun y hy hyT ↦ (h hyT).2 hy
    have := hQT V hd
    exact ((he 1).1 (Subsingleton.elim _ _)) (by
      rw [X.basicOpen_of_isUnit isUnit_one]; exact hxV)
  let u := secMap e
  have hE : IsCoh (Abelian.image u) := isCoh_structureModule.image u hN
  have hxT : x ∈ T := by
    by_contra hxT
    obtain ⟨b, hb, hxb⟩ := hV.exists_basicOpen_le
      (⟨x, hxV, hxT⟩ : (V ⊓ ⟨Tᶜ, hT.isOpen_compl⟩ : X.Opens)) hxV
    have := hQT (X.basicOpen b) (Set.disjoint_left.2 fun y hy ↦ (hb hy).2)
    obtain ⟨n, hn⟩ := hQ.isQC.tors' hV b e (Subsingleton.elim _ _)
    refine (he _).1 hn ?_
    rcases n with _ | n
    · rw [pow_zero, X.basicOpen_of_isUnit isUnit_one]
      exact hxV
    · rw [X.basicOpen_pow b n.succ_pos]
      exact hxb
  have hrT : Set.range (ptClosureι x) ⊆ T := by
    rw [range_ptClosureι]
    exact closure_minimal (Set.singleton_subset_iff.2 hxT) hT
  have hPE : P (Abelian.image u) := iso (imageIso hV hxV hQ.isQC he).symm
    (integral _ _ (hrT.trans hT₀) fun T' hT' hlt ↦ IH T' hT' (hlt.trans_subset hrT))
  have hNT : SuppIn N T := fun W hW ↦ by
    have := hQT (V ⊓ W) (hW.mono_left fun y hy ↦ hy.2)
    exact (locSec_injective V Q W).subsingleton
  let θ := Abelian.image.ι u ≫ cokernel.π η
  have hcok : IsQC (cokernel η) := hQ.isQC.cokernel η hN
  have hG₂ : IsCoh (kernel θ) := hE.kernel θ hcok
  have hPG₂ : P (kernel θ) := by
    refine ext₁ _ (Abelian.kernelImageSES_shortExact θ) hG₂ hE (hE.image θ hcok)
      ((hNT.mono hT₀).of_mono (Abelian.image.ι u)) hPE ?_
    exact IH _ hT' hssub _ (hE.image θ hcok)
      ((suppIn_cokernel_locUnit hT hQT).of_mono (Abelian.image.ι θ))
  let m := kernel.ι θ ≫ Abelian.image.ι u
  have hm : m ≫ cokernel.π η = 0 := by rw [Category.assoc, kernel.condition]
  obtain ⟨a, b, w, hS⟩ := exists_pullback_seq η m hm
  have hG : IsCoh (kernel (η ≫ cokernel.π m)) := hQ.kernel _ (hG₂.isQC.cokernel m hN)
  refine ⟨kernel (η ≫ cokernel.π m), kernel.ι _, inferInstance, hG, fun hz ↦ ?_, ?_⟩
  · -- the section `e` lies in the subsheaf
    have := hS.epi_g
    have h₂ : IsZero (kernel θ) := IsZero.of_epi b hz
    have hθ : θ.app V ((Abelian.factorThruImage u).app V (show Γ(X, V) from 1)) = 0 := by
      have h₁ : u.app V (show Γ(X, V) from 1) = η.app V e := by
        refine locSec_injective V Q V ?_
        refine (locSec_secMap e V 1).trans ?_
        rw [locSec_unit]
        have : ro (inf_le_right : V ⊓ V ≤ V) (1 : Γ(X, V)) = 1 := map_one _
        rw [this, one_smul]
      exact (congrArg ((cokernel.π η).app V) ((app_image_fac u V _).trans h₁)).trans
        (app_cokernel_π η V e)
    obtain ⟨t, ht⟩ := exists_kernel_ι_eq θ V _ hθ
    have := subsingleton_of_isZero h₂ V
    rw [Subsingleton.elim t 0, map_zero] at ht
    have h₄ := (secMap_app_eq_zero_iff hV hxV hQ.isQC he V 1).1
      ((factorThruImage_app_eq_zero_iff u V _).1 ht.symm)
    exact h₄ (by rw [X.basicOpen_of_isUnit isUnit_one]; exact hxV)
  · have hK : IsCoh (kernel η) := hQ.kernel η hN
    exact ext₂ _ hS hK hG hG₂ ((hQT.mono hT₀).of_mono (kernel.ι _))
      (IH _ hT' hssub _ hK (suppIn_kernel_locUnit hT hQT)) hPG₂

omit [IsLocallyNoetherian X] in
private theorem isZero_of_cover {G : X.Modules} (hG : IsQC G) {ι : Type*} (U : ι → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcov : ∀ x : X, ∃ i, x ∈ U i)
    (h : ∀ i, Subsingleton Γ(G, U i)) : IsZero G := by
  refine isZero_of_affine fun W _ ↦ subsingleton_of_basis fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := hcov x
  obtain ⟨f, hfW, hxf⟩ := (hU i).exists_basicOpen_le ⟨x, hx⟩ hi
  refine ⟨X.basicOpen f, hxf, hfW, subsingleton_of_forall_eq 0 fun t ↦ ?_⟩
  obtain ⟨n, s, hs⟩ := hG.ext' (hU i) f t
  have := h i
  rw [Subsingleton.elim s 0, rs_zero] at hs
  have hu : IsUnit (ro (X.basicOpen_le f) f) := X.toRingedSpace.isUnit_res_basicOpen f
  exact (hu.pow n).smul_left_cancel.1 (hs.symm.trans (smul_zero _).symm)

include hX iso ext₂ ext₁ integral in
/-- **Dévissage of coherent sheaves.** Let `X` be a Noetherian scheme on which the intersection of
any two affine open subsets is affine, `T₀` a closed subset of `X` and `P` a property of sheaves of
modules on `X`. A sheaf of modules is here coherent if its sections over affine open subsets
localize as those of a quasi-coherent sheaf and are finitely generated (`IsCoh`), and supported in a
subset `T` if its sections over the open subsets disjoint from `T` are zero. Suppose that:

* `P` is invariant under isomorphisms and holds for the zero sheaves;
* in a short exact sequence of coherent sheaves whose middle term is supported in `T₀`, `P` holds
  for the middle term if it holds for the outer terms, and for the first term if it holds for the
  others;
* `P` holds for the direct image of the structure sheaf of an integral closed subscheme `Z` of `X`
  contained in `T₀` as soon as it holds for all coherent sheaves supported in a closed subset of `X`
  strictly contained in `Z`.

Then `P` holds for every coherent sheaf supported in `T₀`. -/
theorem coherent_devissage [CompactSpace X] (zero : ∀ F : X.Modules, IsZero F → P F)
    (hT₀ : IsClosed T₀) {F : X.Modules} (hF : IsCoh F) (hFT₀ : SuppIn F T₀) : P F := by
  have : AlgebraicGeometry.IsNoetherian X := {}
  have : NoetherianSpace X := inferInstance
  obtain ⟨n, U, hU, hU'⟩ := ProductBaseChange.exists_affine_cover X
  have hcov (x : X) : ∃ i, x ∈ U i := Opens.mem_iSup.1 (hU'.ge (Opens.mem_top x))
  suffices h : ∀ T : Closeds X, (T : Set X) ⊆ T₀ → ∀ F : X.Modules, IsCoh F →
      SuppIn F (T : Set X) → P F from h ⟨T₀, hT₀⟩ subset_rfl F hF hFT₀
  clear hF hFT₀ F
  intro T
  induction T using WellFoundedLT.induction with
  | _ T IH =>
  intro hTT₀ F hF hFT
  have hwf (i : Fin n) : WellFoundedLT (Submodule Γ(X, U i) Γ(F, U i))ᵒᵈ := by
    have := hF.finite _ (hU i)
    have := isNoetherianRing_of_isAffineOpen (hU i)
    have : IsNoetherian Γ(X, U i) Γ(F, U i) := inferInstance
    infer_instance
  have key : ∀ (a : ∀ i, (Submodule Γ(X, U i) Γ(F, U i))ᵒᵈ) (Q : X.Modules) (φ : F ⟶ Q),
      Epi φ → IsCoh Q → SuppIn Q (T : Set X) →
      (∀ i, OrderDual.toDual (LinearMap.ker (appLin φ (U i))) = a i) → P Q := by
    intro a
    induction a using WellFoundedLT.induction with
    | _ a IHa =>
    intro Q φ hφ hQ hQT ha
    by_cases hz : IsZero Q
    · exact zero Q hz
    obtain ⟨G, g, hg, hG, hGz, hPG⟩ := exists_good_sub hX T₀ P iso ext₂ ext₁ integral hQ
      T.isClosed hTT₀ hQT (fun T' hT' hlt F' hF' hF'T ↦
        IH ⟨T', hT'⟩ hlt (hlt.subset.trans hTT₀) F' hF' hF'T) hz
    have hS : (ShortComplex.mk g (cokernel.π g) (cokernel.condition g)).ShortExact :=
      ShortComplex.shortExact_cokernelSequence g
    have hQ' : IsCoh (cokernel g) := IsCoh.of_X₁_X₂ hS hG.isQC hQ
    refine ext₂ _ hS hG hQ hQ' (hQT.mono hTT₀) hPG ?_
    refine IHa (fun i ↦ OrderDual.toDual (LinearMap.ker (appLin (φ ≫ cokernel.π g) (U i)))) ?_
      _ (φ ≫ cokernel.π g) inferInstance hQ' (SuppIn.of_epi (cokernel.π g) hQT) fun i ↦ rfl
    have hle (i : Fin n) : LinearMap.ker (appLin φ (U i)) ≤
        LinearMap.ker (appLin (φ ≫ cokernel.π g) (U i)) := fun s hs ↦ by
      have hs' : φ.app (U i) s = 0 := hs
      change (cokernel.π g).app (U i) (φ.app (U i) s) = 0
      rw [hs', map_zero]
    refine lt_of_le_of_ne (fun i ↦ (ha i).symm ▸ hle i) fun heq ↦ hGz ?_
    refine isZero_of_cover hG.isQC U hU hcov fun i ↦ subsingleton_of_forall_eq 0 fun s ↦ ?_
    obtain ⟨r, (hr : φ.app (U i) r = _)⟩ := (hF.isQC.kernel φ hQ.isQC).app_surjective
      (ShortComplex.kernelSequence_shortExact φ) (hU i) (g.app (U i) s)
    have h₁ : r ∈ LinearMap.ker (appLin (φ ≫ cokernel.π g) (U i)) := by
      change (cokernel.π g).app (U i) (φ.app (U i) r) = 0
      rw [hr]
      exact app_cokernel_π g (U i) s
    have h₂ : LinearMap.ker (appLin (φ ≫ cokernel.π g) (U i)) = LinearMap.ker (appLin φ (U i)) :=
      OrderDual.toDual.injective ((congrFun heq i).trans (ha i).symm)
    rw [h₂] at h₁
    have h₃ : φ.app (U i) r = 0 := h₁
    exact injective_app_of_mono g (U i) ((hr.symm.trans h₃).trans (map_zero _).symm)
  exact key _ F (𝟙 F) inferInstance hF hFT fun i ↦ rfl

end Devissage

end MathlibExt.AlgebraicGeometry.ModulesCohomology
