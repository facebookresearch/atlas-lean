/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.Twist
public import MathlibExt.AlgebraicGeometry.CoherentEuler.MayerVietoris
public import MathlibExt.AlgebraicGeometry.Modules.IsoLocus
public import MathlibExt.AlgebraicGeometry.SchemeModulesIsFrameOn
import MathlibExt.AlgebraicGeometry.LineBundleTensor
public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Twists by a line bundle and multiplication by a section

* `twists L F t`: the sheaf `F` tensored `t` times with `L`, an exact functor of `F`
  (`Internal.shortExact_twists`) if `L` is a line bundle.
* `mulSec s E`: multiplication by a global section `s` of `N`, a morphism `E ⟶ N ⊗ E`.
* `IsNonvanishingLocus s V`: the open subset `V` is the locus where `s` does not vanish, the largest
  open subset on which `s` is a frame (`isNonvanishingLocus_iff`).

Let `X` be a quasi-compact scheme on which the intersection of two affine open subsets is affine,
`s` a global section of a line bundle `N` on `X` whose nonvanishing locus `V` is affine, and `E` a
quasi-coherent sheaf on `X`. Multiplication by `s` gives a sequence
`E ⟶ N ⊗ E ⟶ N ⊗ (N ⊗ E) ⟶ ⋯`.

* `exists_power_eq_zero`: a cohomology class of `E` is killed by a power of `s`, in a degree in
  which the direct images of the restrictions to `V` of quasi-coherent sheaves have no cohomology.
* `exists_power_extends`: a section of `E` over `V` extends to a global section after multiplication
  by a power of `s`.

Both follow from the comparison of this sequence with the direct images of its restrictions to `V`:
on cohomology it becomes an isomorphism in the limit, by the Mayer-Vietoris sequence.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CategoryTheory.Abelian Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ModulesCohomology MathlibExt.AlgebraicGeometry.SectionExt
open MathlibExt.AlgebraicGeometry.AffineVanishing
open MathlibExt.AlgebraicGeometry.LineSectionScalars (fromTop)
open _root_.AlgebraicGeometry.Scheme.Modules (IsFrameOn tensorSections)

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

universe u

variable {X : Scheme.{u}}

/-! ### Direct limits of cohomology groups -/

section Systems

variable {F G : ℕ ⥤ X.Modules} {φ : F ⟶ G} {U V : X.Opens} {k n m r : ℕ}

-- The transition maps of a sequence of sheaves on cohomology.
private noncomputable abbrev tr (F : ℕ ⥤ X.Modules) (h : n ≤ m) (U : X.Opens) (k : ℕ) :
    HOn U (F.obj n) k →+ HOn U (F.obj m) k :=
  post (F.map (homOfLE h)) U k

private theorem tr_tr (h : n ≤ m) (h' : m ≤ r) (x : HOn U (F.obj n) k) :
    tr F h' U k (tr F h U k x) = tr F (h.trans h') U k x := by
  rw [← post_comp, ← F.map_comp, homOfLE_comp]

private theorem post_tr (φ : F ⟶ G) (h : n ≤ m) (x : HOn U (F.obj n) k) :
    post (φ.app m) U k (tr F h U k x) = tr G h U k (post (φ.app n) U k x) := by
  rw [← post_comp, ← post_comp, φ.naturality]

-- `φ` induces an isomorphism on the direct limit of the cohomology groups over `U`.
private def LocOn (φ : F ⟶ G) (U : X.Opens) (k : ℕ) : Prop := ∀ n,
  (∀ x : HOn U (F.obj n) k, post (φ.app n) U k x = 0 → ∃ (m : ℕ) (h : n ≤ m), tr F h U k x = 0) ∧
  ∀ x : HOn U (G.obj n) k, ∃ (m : ℕ) (h : n ≤ m) (y : HOn U (F.obj m) k),
    post (φ.app m) U k y = tr G h U k x

private theorem LocOn.union (hU : ∀ k, LocOn φ U k) (hV : ∀ k, LocOn φ V k)
    (hUV : ∀ k, LocOn φ (U ⊓ V) k) (k : ℕ) : LocOn φ (U ⊔ V) k := by
  -- classes over `U` and `V` lift simultaneously
  have lift₂ (k n : ℕ) (a : HOn U (G.obj n) k) (b : HOn V (G.obj n) k) :
      ∃ (m : ℕ) (h : n ≤ m) (a' : HOn U (F.obj m) k) (b' : HOn V (F.obj m) k),
        post (φ.app m) U k a' = tr G h U k a ∧ post (φ.app m) V k b' = tr G h V k b := by
    obtain ⟨m₁, h₁, a', ha⟩ := (hU k n).2 a
    obtain ⟨m₂, h₂, b', hb⟩ := (hV k n).2 b
    exact ⟨max m₁ m₂, h₁.trans (le_max_left _ _), tr F (le_max_left _ _) U k a',
      tr F (le_max_right _ _) V k b', by rw [post_tr, ha, tr_tr], by rw [post_tr, hb, tr_tr]⟩
  intro n
  constructor
  · intro x hx
    obtain ⟨m₁, h₁, e₁⟩ := (hU k n).1 (resL U V x) (by rw [← resOn_post, hx, resOn_zero])
    obtain ⟨m₂, h₂, e₂⟩ := (hV k n).1 (resR U V x) (by rw [← resOn_post, hx, resOn_zero])
    obtain ⟨m, h, e₁, e₂⟩ : ∃ (m : ℕ) (h : n ≤ m), resL U V (tr F h _ k x) = 0 ∧
        resR U V (tr F h _ k x) = 0 := by
      refine ⟨max m₁ m₂, h₁.trans (le_max_left _ _), ?_, ?_⟩
      · rw [resL, resOn_post, ← tr_tr h₁ (le_max_left _ _), e₁, map_zero]
      · rw [resR, resOn_post, ← tr_tr h₂ (le_max_right _ _), e₂, map_zero]
    obtain _ | k := k
    · exact ⟨m, h, eq_zero_of_resOn_zero _ e₁ e₂⟩
    · obtain ⟨y, hy⟩ := exists_mvδ_eq _ e₁ e₂
      have h₃ : mvδ U V (post (φ.app m) _ k y) = 0 := by
        rw [mvδ_post, hy, post_tr, hx, map_zero]
      obtain ⟨a, b, hab⟩ := (mvδ_eq_zero_iff _).1 h₃
      obtain ⟨r, hr, a', b', ha', hb'⟩ := lift₂ k m a b
      obtain ⟨p, hp, e⟩ := (hUV k r).1 (tr F hr _ k y - mvDiff a' b') (by
        rw [map_sub, post_tr, ← hab, ← mvDiff_post, ← mvDiff_post, ha', hb', sub_self])
      refine ⟨p, h.trans (hr.trans hp), ?_⟩
      rw [← tr_tr h (hr.trans hp), ← hy, ← mvδ_post, ← tr_tr hr hp]
      rw [map_sub, sub_eq_zero] at e
      rw [e, ← mvDiff_post]
      exact (mvδ_eq_zero_iff _).2 ⟨_, _, rfl⟩
  · intro x
    obtain ⟨m, h, a, b, ha, hb⟩ := lift₂ k n (resL U V x) (resR U V x)
    obtain ⟨r, hr, e⟩ := (hUV k m).1 (mvDiff a b) (by
      rw [← mvDiff_post, ha, hb, mvDiff_post, mvDiff, resL, resR, resOn_resOn, resOn_resOn,
        sub_self, map_zero])
    rw [← mvDiff_post] at e
    obtain ⟨y, hy₁, hy₂⟩ := exists_resOn_eq _ _ e
    have e₁ : resL U V (post (φ.app r) _ k y - tr G (h.trans hr) _ k x) = 0 := by
      rw [resL, resOn_sub, resOn_post, resOn_post, sub_eq_zero]
      refine (congrArg (post (φ.app r) U k) hy₁).trans ?_
      rw [post_tr, ha, tr_tr]
    have e₂ : resR U V (post (φ.app r) _ k y - tr G (h.trans hr) _ k x) = 0 := by
      rw [resR, resOn_sub, resOn_post, resOn_post, sub_eq_zero]
      refine (congrArg (post (φ.app r) V k) hy₂).trans ?_
      rw [post_tr, hb, tr_tr]
    obtain _ | k := k
    · exact ⟨r, h.trans hr, y, sub_eq_zero.1 (eq_zero_of_resOn_zero _ e₁ e₂)⟩
    · obtain ⟨z, hz⟩ := exists_mvδ_eq _ e₁ e₂
      obtain ⟨p, hp, w, hw⟩ := (hUV k r).2 z
      refine ⟨p, (h.trans hr).trans hp, tr F hp _ _ y - mvδ U V w, ?_⟩
      rw [map_sub, post_tr, ← mvδ_post, hw, mvδ_post, hz, ← map_sub, sub_sub_cancel, tr_tr]

-- Over an affine open subset it is enough to consider sections.
private theorem locOn_affine (hU : IsAffineOpen U) (hF : ∀ n, IsQC (F.obj n))
    (hG : ∀ n, IsQC (G.obj n))
    (h₁ : ∀ n (a : Γ(F.obj n, U)), (φ.app n).app U a = 0 →
      ∃ (m : ℕ) (h : n ≤ m), (F.map (homOfLE h)).app U a = 0)
    (h₂ : ∀ n (a : Γ(G.obj n, U)), ∃ (m : ℕ) (h : n ≤ m) (b : Γ(F.obj m, U)),
      (φ.app m).app U b = (G.map (homOfLE h)).app U a) (k : ℕ) : LocOn φ U k := by
  intro n
  obtain _ | k := k
  · have key {A B : X.Modules} (ψ : A ⟶ B) (α : Zf U ⟶ A) :
        post ψ U 0 (Ext.addEquiv₀.symm α) = Ext.addEquiv₀.symm (α ≫ ψ) := Ext.mk₀_comp_mk₀ _ _
    constructor
    · intro x hx
      obtain ⟨α, rfl⟩ := Ext.addEquiv₀.symm.surjective x
      rw [key, map_eq_zero_iff _ (AddEquiv.injective _)] at hx
      obtain ⟨m, h, hm⟩ := h₁ n (secEquiv U _ α) (by rw [← secEquiv_comp, hx, secEquiv_zero])
      refine ⟨m, h, ?_⟩
      rw [key, map_eq_zero_iff _ (AddEquiv.injective _)]
      refine (secEquiv U _).injective ?_
      rw [secEquiv_comp, hm, secEquiv_zero]
    · intro x
      obtain ⟨α, rfl⟩ := Ext.addEquiv₀.symm.surjective x
      obtain ⟨m, h, b, hb⟩ := h₂ n (secEquiv U _ α)
      refine ⟨m, h, Ext.addEquiv₀.symm ((secEquiv U _).symm b), ?_⟩
      rw [key, key]
      congr 1
      refine (secEquiv U _).injective ?_
      rw [secEquiv_comp, Equiv.apply_symm_apply, hb, secEquiv_comp]
  · have hF' := acy_of_isAffineOpen _ (hF n).isQuasicoherent hU (k + 1) (by omega)
    have hG' := acy_of_isAffineOpen _ (hG n).isQuasicoherent hU (k + 1) (by omega)
    exact ⟨fun x _ ↦ ⟨n, le_rfl, by rw [hF' x, map_zero]⟩, fun x ↦ ⟨n, le_rfl, 0, by
      rw [hG' x, map_zero, map_zero]⟩⟩

private theorem locOn_top [CompactSpace X] (B : X.Opens → Prop)
    (hinf : ∀ U V, B U → B V → B (U ⊓ V)) (hcov : ∀ x : X, ∃ U, B U ∧ x ∈ U)
    (h : ∀ U, B U → ∀ k, LocOn φ U k) (h₀ : ∀ k, LocOn φ ⊥ k) (k : ℕ) : LocOn φ ⊤ k := by
  have key (r : ℕ) : ∀ V : Fin r → X.Opens, (∀ i, B (V i)) → ∀ k, LocOn φ (⨆ i, V i) k := by
    induction r with
    | zero => exact fun V _ ↦ iSup_of_empty V ▸ h₀
    | succ r ih =>
      intro V hV
      have e : ⨆ i, V i = V 0 ⊔ ⨆ i : Fin r, V i.succ := le_antisymm
        (iSup_le (Fin.cases le_sup_left fun i ↦ le_sup_of_le_right (le_iSup (V ·.succ) i)))
        (sup_le (le_iSup V 0) (iSup_le fun i ↦ le_iSup V i.succ))
      rw [e]
      refine LocOn.union (h _ (hV 0)) (ih _ fun i ↦ hV i.succ) ?_
      rw [inf_iSup_eq]
      exact ih _ fun i ↦ hinf _ _ (hV 0) (hV i.succ)
  choose U hU hxU using hcov
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (U x : Set X))
    (fun x ↦ (U x).isOpen) fun x _ ↦ Set.mem_iUnion.2 ⟨x, hxU x⟩
  have e : ⨆ i : Fin t.card, U (t.equivFin.symm i) = ⊤ := by
    refine top_le_iff.1 fun x _ ↦ ?_
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact Opens.mem_iSup.2 ⟨t.equivFin ⟨y, hy⟩, by simpa using hxy⟩
  exact e ▸ key _ _ (fun i ↦ hU _) k

end Systems

/-! ### Twists and multiplication by a section -/

/-- The functor which tensors a sheaf of modules `t` times with `L`, on the left. -/
noncomputable def twistsFunctor (L : X.Modules) : ℕ → (X.Modules ⥤ X.Modules)
  | 0 => 𝟭 _
  | t + 1 => twistsFunctor L t ⋙ tensorLeft L

/-- The sheaf `F` tensored `t` times with `L`: `L ⊗ (L ⊗ ⋯ (L ⊗ F))`. -/
noncomputable abbrev twists (L F : X.Modules) (t : ℕ) : X.Modules := (twistsFunctor L t).obj F

-- A global section as a morphism from the unit.
private noncomputable abbrev secHom {N : X.Modules} (s : Γ(N, ⊤)) : 𝟙_ X.Modules ⟶ N := fromTop N s

/-- Multiplication by a global section `s` of `N`. -/
noncomputable def mulSec {N : X.Modules} (s : Γ(N, ⊤)) (E : X.Modules) : E ⟶ N ⊗ E :=
  (λ_ E).inv ≫ (show 𝟙_ X.Modules ⟶ N from fromTop N s) ▷ E

theorem Internal.mulSec_app {N : X.Modules} (s : Γ(N, ⊤)) (E : X.Modules) {U : X.Opens}
    (b : Γ(E, U)) :
    (mulSec s E).app U b = tensorSections (rs N (le_top : U ≤ ⊤) s) b := by
  let e : Γ(structureModule X, U) := (1 : Γ(X, U))
  have h₁ : (λ_ E).hom.app U (tensorSections e b) = b :=
    (Scheme.Modules.leftUnitor_hom_app_tensorSections _ b).trans (one_smul _ b)
  have h₂ : (λ_ E).inv.app U b = tensorSections e b :=
    (congrArg _ h₁).symm.trans
      (congrArg (fun θ ↦ Scheme.Modules.Hom.app θ _ (tensorSections e b)) (λ_ E).hom_inv_id)
  have h₃ := Scheme.Modules.tensorHom_app_tensorSections (fromTop N s) (𝟙 E) e b
  rw [MonoidalCategory.tensorHom_id] at h₃
  have h₄ : (fromTop N s).app U e = rs N le_top s :=
    (fromTop_app_apply _ _ _ _).trans (one_smul _ _)
  exact (congrArg _ h₂).trans (h₃.trans (congrArg (tensorSections · b) h₄))

@[reassoc]
theorem Internal.mulSec_naturality {N : X.Modules} (s : Γ(N, ⊤)) {E E' : X.Modules} (φ : E ⟶ E') :
    φ ≫ mulSec s E' = mulSec s E ≫ N ◁ φ := by
  change φ ≫ (λ_ E').inv ≫ secHom s ▷ E' = ((λ_ E).inv ≫ secHom s ▷ E) ≫ N ◁ φ
  rw [Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]

section Powers

variable {N : X.Modules} (s : Γ(N, ⊤)) (E : X.Modules)

/- The sequence `E ⟶ N ⊗ E ⟶ N ⊗ (N ⊗ E) ⟶ ⋯` given by multiplication by `s`. -/
noncomputable def Internal.powers : ℕ ⥤ X.Modules :=
  Functor.ofSequence (X := twists N E) fun n ↦ mulSec s (twists N E n)

/-- Multiplication by the power `s ^ (m - n)`, from the `n`-th to the `m`-th twist by `N`. -/
noncomputable def powerMap {n m : ℕ} (h : n ≤ m) : twists N E n ⟶ twists N E m :=
  (Internal.powers s E).map (homOfLE h)

theorem Internal.powerMap_self (n : ℕ) : powerMap s E (le_refl n) = 𝟙 _ :=
  (Internal.powers s E).map_id n

theorem Internal.powerMap_trans {n m r : ℕ} (h : n ≤ m) (h' : m ≤ r) :
    powerMap s E h ≫ powerMap s E h' = powerMap s E (h.trans h') :=
  ((Internal.powers s E).map_comp (homOfLE h) (homOfLE h')).symm

theorem Internal.powerMap_le_succ (n : ℕ) :
    powerMap s E (Nat.le_succ n) = mulSec s (twists N E n) :=
  Functor.ofSequence_map_homOfLE_succ (X := twists N E) (fun n ↦ mulSec s (twists N E n)) n

end Powers

open Internal

/-- `V` is the locus where the section `s` of the line bundle `N` does not vanish: `s` is a frame
on `V`, and where a multiple `a e` of a frame `e` equals `s`, the function `a` is invertible only on
`V`. -/
structure IsNonvanishingLocus {N : X.Modules} (s : Γ(N, ⊤)) (V : X.Opens) : Prop where
  frame : IsFrameOn s V
  le : ∀ ⦃U : X.Opens⦄ (e : Γ(N, U)), IsFrameOn e U → ∀ a : Γ(X, U),
    rs N (le_top : U ≤ ⊤) s = a • e → X.basicOpen a ≤ V

section Locus

variable {N : X.Modules} {s : Γ(N, ⊤)} {U V : X.Opens}

private theorem isFrameOn_iff_isIsoOn :
    IsFrameOn s V ↔ Scheme.Modules.IsIsoOn (fromTop N s) V := by
  have h (W : X.Opens) : (fun g : Γ(X, W) ↦ g • rs N (le_top : W ≤ ⊤) s) = (fromTop N s).app W :=
    funext fun g ↦ (fromTop_app_apply N s W g).symm
  exact ⟨fun H W hW ↦ (congrArg Function.Bijective (h W)).mp (H le_top hW),
    fun H W _ hW ↦ (congrArg Function.Bijective (h W)).mpr (H W hW)⟩

-- A section which is a multiple `a e` of a frame `e` is a frame where `a` is invertible.
private theorem isFrameOn_basicOpen {e : Γ(N, U)} (he : IsFrameOn e U) {a : Γ(X, U)}
    (ha : rs N (le_top : U ≤ ⊤) s = a • e) : IsFrameOn s (X.basicOpen a) := by
  intro W hW hWa
  have hWU : W ≤ U := hWa.trans (X.basicOpen_le a)
  have hu : IsUnit (ro hWU a) := by
    have h := (X.toRingedSpace.isUnit_res_basicOpen a).map (X.presheaf.map (homOfLE hWa).op).hom
    have e : ro hWa (ro (X.basicOpen_le a) a) = ro hWU a := ro_ro _ _ a
    exact e ▸ h
  refine (congrArg Function.Bijective (funext fun g ↦ ?_)).mpr
    ((frame_bijective he hWU).comp (Units.mulRight_bijective hu.unit))
  change g • rs N hW s = (g * ro hWU a) • rs N hWU e
  rw [mul_smul, ← rs_smul, ← ha, rs_rs]

/-- The nonvanishing locus of a global section `s` of `N` is the largest open subset on which the
morphism `𝒪_X ⟶ N` given by `s` is an isomorphism, that is, `Scheme.Modules.frameLocus s`. -/
theorem isNonvanishingLocus_iff :
    IsNonvanishingLocus s V ↔ V = Scheme.Modules.isoLocus (fromTop N s) := by
  constructor
  · intro h
    refine le_antisymm (Scheme.Modules.le_isoLocus_iff.2 (isFrameOn_iff_isIsoOn.1 h.frame)) ?_
    have hW : IsFrameOn s (Scheme.Modules.isoLocus (fromTop N s)) :=
      isFrameOn_iff_isIsoOn.2 (Scheme.Modules.isIsoOn_isoLocus _)
    have h₁ := h.le _ (hW.map (homOfLE le_top)) 1 (one_smul _ _).symm
    rwa [X.basicOpen_of_isUnit isUnit_one] at h₁
  · rintro rfl
    exact ⟨isFrameOn_iff_isIsoOn.2 (Scheme.Modules.isIsoOn_isoLocus _), fun U e he a ha ↦
      Scheme.Modules.le_isoLocus_iff.2 (isFrameOn_iff_isIsoOn.1 (isFrameOn_basicOpen he ha))⟩

end Locus

/-! ### Twists as exact functors -/

section Twists

variable {L M N : X.Modules}

instance Internal.preservesZeroMorphisms_twistsFunctor (L : X.Modules) (t : ℕ) :
    (twistsFunctor L t).PreservesZeroMorphisms := by
  induction t with
  | zero => exact inferInstanceAs (𝟭 X.Modules).PreservesZeroMorphisms
  | succ t ih => exact inferInstanceAs (twistsFunctor L t ⋙ tensorLeft L).PreservesZeroMorphisms

theorem Internal.shortExact_twists (hL : IsLineBundle L) {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (t : ℕ) : (S.map (twistsFunctor L t)).ShortExact := by
  induction t with
  | zero => exact hS
  | succ t ih => exact shortExact_twist hL ih

theorem Internal.isCoh_twists (hL : IsLineBundle L) {F : X.Modules} (hF : IsCoh F) (t : ℕ) :
    IsCoh (twists L F t) := by
  induction t with
  | zero => exact hF
  | succ t ih => exact ih.twist hL

/- A sheaf of modules isomorphic to a line bundle is a line bundle. -/
theorem Internal.isLineBundle_of_iso (e : L ≅ M) (hL : IsLineBundle L) :
    IsLineBundle M := fun x ↦ by
  obtain ⟨U, hx, ⟨f⟩⟩ := hL x
  exact ⟨U, hx, ⟨(Scheme.Modules.pullback U.ι).mapIso e.symm ≪≫ f⟩⟩

/- The tensor product of two line bundles is a line bundle. This is `IsLineBundle.moduleTensor`,
along the comparison `Scheme.Modules.moduleTensorIso` of the two tensor products. -/
theorem Internal.isLineBundle_tensor (hL : IsLineBundle L) (hM : IsLineBundle M) :
    IsLineBundle (L ⊗ M) :=
  isLineBundle_of_iso (Scheme.Modules.moduleTensorIso L M) (hL.moduleTensor hM)

theorem Internal.isLineBundle_twists (hL : IsLineBundle L) (hM : IsLineBundle M) (t : ℕ) :
    IsLineBundle (twists L M t) := by
  induction t with
  | zero => exact hM
  | succ t ih => exact isLineBundle_tensor hL ih

/- A line bundle on a locally Noetherian scheme is coherent. -/
theorem Internal.isCoh_of_isLineBundle [IsLocallyNoetherian X] (hL : IsLineBundle L) : IsCoh L :=
  (isCoh_structureModule.twist hL).of_iso (ρ_ L)

theorem Internal.nonempty_twists_tensor (M E : X.Modules) (m : ℕ) :
    Nonempty (twists M (structureModule X) m ⊗ E ≅ twists M E m) := by
  induction m with
  | zero => exact ⟨λ_ E⟩
  | succ m ih => exact ih.map fun e ↦ α_ _ _ _ ≪≫ whiskerLeftIso M e

theorem Internal.twists_twists (M E : X.Modules) (t m : ℕ) :
    twists M (twists M E t) m = twists M E (t + m) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (M ⊗ ·) ih

/- Multiplication by a morphism from the unit commutes with tensoring on the left, through the
braiding. -/
theorem Internal.braided_aux {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {N : C} (σ : 𝟙_ C ⟶ N) (M E : C) :
    M ◁ ((λ_ E).inv ≫ σ ▷ E) ≫ (α_ M N E).inv ≫ (β_ M N).hom ▷ E ≫ (α_ N M E).hom =
      (λ_ (M ⊗ E)).inv ≫ σ ▷ (M ⊗ E) := by
  have h₁ : (M ◁ σ) ▷ E ≫ (β_ M N).hom ▷ E = (β_ M (𝟙_ C)).hom ▷ E ≫ (σ ▷ M) ▷ E := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, BraidedCategory.braiding_naturality_right]
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
    reassoc_of% h₁, associator_naturality_left, braiding_tensorUnit_right]
  monoidal

-- Multiplication by `s` commutes with tensor products.
private theorem exists_mulSec_tensor (M : X.Modules) (s : Γ(N, ⊤)) (E : X.Modules) :
    ∃ e : M ⊗ (N ⊗ E) ≅ N ⊗ (M ⊗ E), M ◁ mulSec s E ≫ e.hom = mulSec s (M ⊗ E) :=
  ⟨(α_ M N E).symm ≪≫ whiskerRightIso (β_ M N) E ≪≫ α_ N M E, braided_aux (secHom s) M E⟩

/- Multiplication by `s` commutes with twists. -/
theorem Internal.exists_mulSec_twists (M : X.Modules) (s : Γ(N, ⊤)) (E : X.Modules) (t : ℕ) :
    ∃ e : twists M (N ⊗ E) t ≅ N ⊗ twists M E t,
      (twistsFunctor M t).map (mulSec s E) ≫ e.hom = mulSec s (twists M E t) := by
  induction t with
  | zero => exact ⟨Iso.refl _, Category.comp_id _⟩
  | succ t ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨e', he'⟩ := exists_mulSec_tensor M s (twists M E t)
    refine ⟨whiskerLeftIso M e ≪≫ e', ?_⟩
    change M ◁ (twistsFunctor M t).map (mulSec s E) ≫ M ◁ e.hom ≫ e'.hom = _
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, he, he']
    rfl

end Twists

/-! ### Comparison with the restriction to the nonvanishing locus -/

section Local

variable {N : X.Modules} {s : Γ(N, ⊤)} {E : X.Modules} {U V : X.Opens}

/-- Let `V` be the nonvanishing locus of a global section `s` of `N`, and let `s = a e` on an open
subset `U`, where `e` is a frame of `N` on `U`. Then `V ∩ U` is the open subset of `U` on which `a`
is invertible. -/
theorem IsNonvanishingLocus.basicOpen_eq (hs : IsNonvanishingLocus s V) {e : Γ(N, U)}
    (he : IsFrameOn e U) {a : Γ(X, U)} (ha : rs N (le_top : U ≤ ⊤) s = a • e) :
    X.basicOpen a = V ⊓ U := by
  refine le_antisymm (le_inf (hs.le e he a ha) (X.basicOpen_le _)) ?_
  obtain ⟨c, hc⟩ := (hs.frame (le_top : V ⊓ U ≤ ⊤) inf_le_left).2 (rs N inf_le_right e)
  have h₁ : c * ro (inf_le_right : V ⊓ U ≤ U) a = 1 := by
    refine (frame_bijective he (inf_le_right : V ⊓ U ≤ U)).1 ?_
    dsimp only
    rw [mul_smul, one_smul, ← rs_smul, ← ha, rs_rs]
    exact hc
  have h₂ : X.basicOpen (ro (inf_le_right : V ⊓ U ≤ U) a) = (V ⊓ U) ⊓ X.basicOpen a :=
    X.basicOpen_res _ _
  rw [X.basicOpen_of_isUnit (IsUnit.of_mul_eq_one_right c h₁)] at h₂
  exact h₂.le.trans inf_le_right

private theorem mulSec_frame {e : Γ(N, U)} {a : Γ(X, U)}
    (ha : rs N (le_top : U ≤ ⊤) s = a • e) (E : X.Modules) (b : Γ(E, U)) :
    (mulSec s E).app U b = tensorSections e (a • b) := by
  rw [mulSec_app, ha, Scheme.Modules.tensorSections_smul_left,
    Scheme.Modules.tensorSections_smul_right]

private theorem exists_powerMap_eq_zero {e : Γ(N, U)} {a : Γ(X, U)}
    (ha : rs N (le_top : U ≤ ⊤) s = a • e) (j : ℕ) : ∀ (n : ℕ) (b : Γ(twists N E n, U)),
      a ^ j • b = 0 → ∃ (m : ℕ) (h : n ≤ m), (powerMap s E h).app U b = 0 := by
  induction j with
  | zero =>
    intro n b hb
    rw [pow_zero, one_smul] at hb
    exact ⟨n, le_rfl, by rw [hb, map_zero]⟩
  | succ j ih =>
    intro n b hb
    obtain ⟨m, h, hm⟩ := ih (n + 1) ((mulSec s (twists N E n)).app U b) (by
      rw [mulSec_frame ha]
      refine (Scheme.Modules.tensorSections_smul_right _ _ _).symm.trans ?_
      rw [smul_smul, ← pow_succ, hb]
      exact map_zero (Scheme.Modules.tensorSectionsBilin N _ _ _))
    refine ⟨m, (Nat.le_succ n).trans h, ?_⟩
    rw [← powerMap_trans s E (Nat.le_succ n) h, powerMap_le_succ]
    exact hm

private theorem locSec_cut_map {A B : X.Modules} (ψ : A ⟶ B) (c : Γ(loc V A, U)) :
    locSec V B U (((cut V.ι).map ψ).app U c) = ψ.app (V ⊓ U) (locSec V A U c) :=
  (app_rs ψ _ _).symm

private theorem cut_map_comp_app {A B C : X.Modules} (ψ : A ⟶ B) (θ : B ⟶ C)
    (c : Γ(loc V A, U)) : ((cut V.ι).map θ).app U (((cut V.ι).map ψ).app U c) =
      ((cut V.ι).map (ψ ≫ θ)).app U c := by
  rw [Functor.map_comp]
  rfl

-- A section over `V` as a class of the extension, and the global sections which map to it.
private theorem exists_class {A : X.Modules} (a : Γ(A, V)) : ∃ x : HOn ⊤ (loc V A) 0,
    ∀ (B : X.Modules) (ψ : A ⟶ B) (y : HOn ⊤ B 0),
      post (locUnit V B) ⊤ 0 y = post ((cut V.ι).map ψ) ⊤ 0 x →
        ∃ b : Γ(B, ⊤), rs B (le_top : V ≤ ⊤) b = ψ.app V a := by
  have key {A B : X.Modules} (ψ : A ⟶ B) (α : Zf (⊤ : X.Opens) ⟶ A) :
      post ψ ⊤ 0 (Ext.addEquiv₀.symm α) = Ext.addEquiv₀.symm (α ≫ ψ) := Ext.mk₀_comp_mk₀ _ _
  refine ⟨Ext.addEquiv₀.symm ((secEquiv ⊤ _).symm (locMk V A ⊤ (rs A inf_le_left a))),
    fun B ψ y hy ↦ ?_⟩
  obtain ⟨β, rfl⟩ := Ext.addEquiv₀.symm.surjective y
  refine ⟨secEquiv ⊤ _ β, ?_⟩
  rw [key, key] at hy
  have h₁ := congrArg (secEquiv ⊤ _) (Ext.addEquiv₀.symm.injective hy)
  rw [secEquiv_comp, secEquiv_comp, Equiv.apply_symm_apply] at h₁
  have h₂ := congrArg (locSec V _ ⊤) h₁
  rw [locSec_unit, locSec_cut_map, locSec_locMk] at h₂
  have h₃ := congrArg (rs _ (le_inf le_rfl le_top : V ≤ V ⊓ ⊤)) h₂
  rwa [rs_rs, ← app_rs, rs_rs, rs_self] at h₃

private theorem locUnit_tensorSections {e : Γ(N, U)} {a : Γ(X, U)}
    (ha : rs N (le_top : U ≤ ⊤) s = a • e) {A : X.Modules} {j : ℕ} {c : Γ(loc V A, U)}
    {c₀ : Γ(A, U)} (h : (locUnit V A).app U c₀ = a ^ (j + 1) • c) :
    (locUnit V (N ⊗ A)).app U (tensorSections e c₀) =
      a ^ j • ((cut V.ι).map (mulSec s A)).app U c := by
  have h₁ := congrArg (locSec V _ U) h
  rw [locSec_unit, locSec_smul] at h₁
  refine locSec_injective V _ U ?_
  rw [locSec_unit, locSec_smul, locSec_cut_map, mulSec_app, rs_tensorSections, h₁,
    ← rs_rs N (le_top : U ≤ ⊤) inf_le_right, ha, rs_smul,
    Scheme.Modules.tensorSections_smul_left, ← Scheme.Modules.tensorSections_smul_right,
    ← Scheme.Modules.tensorSections_smul_right, smul_smul, ro_pow, ro_pow, ← pow_succ]

private theorem exists_locUnit_eq {e : Γ(N, U)} {a : Γ(X, U)}
    (ha : rs N (le_top : U ≤ ⊤) s = a • e) (j : ℕ) :
    ∀ (n : ℕ) (c : Γ(loc V (twists N E n), U)) (c₀ : Γ(twists N E n, U)),
      (locUnit V _).app U c₀ = a ^ j • c → ∃ (m : ℕ) (h : n ≤ m) (b : Γ(twists N E m, U)),
        (locUnit V _).app U b = ((cut V.ι).map (powerMap s E h)).app U c := by
  induction j with
  | zero =>
    intro n c c₀ h
    refine ⟨n, le_rfl, c₀, ?_⟩
    rw [h, pow_zero, one_smul, powerMap_self, CategoryTheory.Functor.map_id]
    rfl
  | succ j ih =>
    intro n c c₀ h
    obtain ⟨m, hm, b, hb⟩ := ih (n + 1) _ _ (locUnit_tensorSections ha h)
    refine ⟨m, (Nat.le_succ n).trans hm, b, hb.trans ?_⟩
    rw [← powerMap_trans s E (Nat.le_succ n) hm, powerMap_le_succ]
    exact cut_map_comp_app (mulSec s (twists N E n)) (powerMap s E hm) c

-- The restriction of a quasi-coherent sheaf to `V ⊓ U` is a localization, for `U` affine.
private theorem exists_pow_smul_eq {a : Γ(X, U)} (hD : X.basicOpen a = V ⊓ U)
    (hU : IsAffineOpen U) {A : X.Modules} (hA : IsQC A) :
    (∀ b : Γ(A, U), (locUnit V A).app U b = 0 → ∃ j : ℕ, a ^ j • b = 0) ∧
      ∀ c : Γ(loc V A, U), ∃ (j : ℕ) (b : Γ(A, U)), (locUnit V A).app U b = a ^ j • c := by
  constructor
  · intro b hb
    have h₁ := congrArg (locSec V _ U) hb
    rw [locSec_zero, locSec_unit] at h₁
    exact hA.tors' hU a b (rs_eq_zero_of_eq _ inf_le_right _ hD _ h₁)
  · intro c
    obtain ⟨j, b, hb⟩ := hA.ext' hU a (rs _ hD.le (locSec V _ U c))
    refine ⟨j, b, locSec_injective V _ U ?_⟩
    have h₁ := congrArg (rs _ hD.ge) hb
    rw [rs_rs, rs_smul, rs_rs, rs_self, ro_pow, ro_ro] at h₁
    rw [locSec_unit, locSec_smul, ro_pow]
    exact h₁

end Local

section Global

variable {N : X.Modules} {s : Γ(N, ⊤)} {V : X.Opens}

-- The comparison of a sequence of sheaves with the direct images of its restrictions.
private noncomputable def toLoc (V : X.Opens) (F : ℕ ⥤ X.Modules) : F ⟶ F ⋙ cut V.ι where
  app n := locUnit V (F.obj n)
  naturality _ _ f := (cutUnit V.ι).naturality (F.map f)

theorem Internal.isQC_twists {L : X.Modules} (hL : IsLineBundle L) {E : X.Modules} (hE : IsQC E)
    (t : ℕ) :
    IsQC (twists L E t) := by
  induction t with
  | zero => exact hE
  | succ t ih => exact ih.twist hL

private theorem locOn_powers (hX : AffInf X) [CompactSpace X] (hN : IsLineBundle N)
    (hs : IsNonvanishingLocus s V) (hV : IsAffineOpen V) {E : X.Modules} (hE : IsQC E) (k : ℕ) :
    LocOn (toLoc V (powers s E)) ⊤ k := by
  have hF (n : ℕ) : IsQC ((powers s E).obj n) := isQC_twists hN hE n
  have hG (n : ℕ) : IsQC ((powers s E ⋙ cut V.ι).obj n) := (hF n).loc hX hV
  refine locOn_top (fun U ↦ IsAffineOpen U ∧ ∃ e : Γ(N, U), IsFrameOn e U) ?_ ?_ ?_ ?_ k
  · rintro U U' ⟨hU, e, he⟩ ⟨hU', -⟩
    exact ⟨hX _ _ hU hU', rs N inf_le_left e, (he.map (homOfLE inf_le_left)).mono inf_le_left⟩
  · intro x
    obtain ⟨U, e, hx, he⟩ := exists_frame hN x
    obtain ⟨_, ⟨U', hU', rfl⟩, hx', hle⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
    have hle' : U' ≤ U := hle
    exact ⟨U', ⟨hU', rs N hle' e, (he.map (homOfLE hle')).mono hle'⟩, hx'⟩
  · rintro U ⟨hU, e, he⟩
    obtain ⟨a, ha⟩ := (frame_bijective he le_rfl).2 (rs N (le_top : U ≤ ⊤) s)
    dsimp only at ha
    rw [rs_self] at ha
    have hD := hs.basicOpen_eq he ha.symm
    refine locOn_affine hU hF hG (fun n b hb ↦ ?_) fun n c ↦ ?_
    · obtain ⟨j, hj⟩ := (exists_pow_smul_eq hD hU (hF n)).1 b hb
      exact exists_powerMap_eq_zero ha.symm j n b hj
    · obtain ⟨j, c₀, hc⟩ := (exists_pow_smul_eq hD hU (hF n)).2 c
      exact exists_locUnit_eq ha.symm j n c c₀ hc
  · have h (A : X.Modules) : Subsingleton Γ(A, ⊥) := subsingleton_sections_bot A
    exact fun k ↦ locOn_affine (isAffineOpen_bot X) hF hG
      (fun n a _ ↦ ⟨n, le_rfl, Subsingleton.elim _ _⟩)
      (fun n a ↦ ⟨n, le_rfl, 0, Subsingleton.elim _ _⟩) k

/-- Let `X` be a quasi-compact scheme on which the intersection of two affine open subsets is
affine, and `s` a section of a line bundle on `X` whose nonvanishing locus `V` is affine. In a
degree in which the direct images of the restrictions to `V` of quasi-coherent sheaves have no
cohomology, a cohomology class of a quasi-coherent sheaf is killed by a power of `s`. -/
theorem exists_power_eq_zero (hX : AffInf X) [CompactSpace X] (hN : IsLineBundle N)
    (hs : IsNonvanishingLocus s V) (hV : IsAffineOpen V) {E : X.Modules} (hE : IsQC E) {k : ℕ}
    (h₀ : ∀ E : X.Modules, IsQC E → ∀ x : HOn ⊤ (loc V E) k, x = 0) (x : HOn ⊤ E k) :
    ∃ m : ℕ, post (powerMap s E (Nat.zero_le m)) ⊤ k x = 0 := by
  obtain ⟨m, _, hm⟩ := (locOn_powers hX hN hs hV hE k 0).1 x (h₀ E hE _)
  exact ⟨m, hm⟩

/-- Let `X` be a quasi-compact scheme on which the intersection of two affine open subsets is
affine, and `s` a section of a line bundle on `X` whose nonvanishing locus `V` is affine. A section
over `V` of a quasi-coherent sheaf extends to a global section after multiplication by a power of
`s`. -/
theorem exists_power_extends (hX : AffInf X) [CompactSpace X] (hN : IsLineBundle N)
    (hs : IsNonvanishingLocus s V) (hV : IsAffineOpen V) {E : X.Modules} (hE : IsQC E)
    (a : Γ(E, V)) : ∃ (m : ℕ) (b : Γ(twists N E m, ⊤)),
      rs _ (le_top : V ≤ ⊤) b = (powerMap s E (Nat.zero_le m)).app V a := by
  obtain ⟨x, hx⟩ := exists_class a
  obtain ⟨m, _, y, hy⟩ := (locOn_powers hX hN hs hV hE 0 0).2 x
  obtain ⟨b, hb⟩ := hx _ (powerMap s E (Nat.zero_le m)) y hy
  exact ⟨m, b, hb⟩

end Global

end MathlibExt.AlgebraicGeometry.ModulesCohomology
