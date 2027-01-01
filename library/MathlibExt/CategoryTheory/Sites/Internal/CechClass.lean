/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.EpiMono
public import MathlibExt.CategoryTheory.Abelian.Ext.ShortExactClassification

/-!
# First cohomology classes and Čech cocycles

Let `J` be a Grothendieck topology on a category `C` with a terminal object `T`, `R` a commutative
ring and `F` a sheaf of `R`-modules. The first cohomology of `F` is `Ext¹(R, F)`, for the constant
sheaf `R`. For an object `Y` covering `T`, a class dying on `Y` is given by a Čech cocycle on `Y`: a
family of sections `c a b ∈ F(Z)`, for `a b : Z ⟶ Y`, natural in `Z` and additive.
-/

@[expose] public section

universe t w v u

namespace CategoryTheory.Sheaf

open Opposite Limits Abelian
open ShortExactSequence.WithEndpoints (injectiveSequence injectiveSequence_shortExact)

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type} [CommRing R]

section Sections

variable [HasSheafify J (ModuleCat.{w} R)] {T : C} (hT : IsTerminal T)

-- The restriction map of a sheaf of modules over a commutative ring `R` along a morphism
-- `a : Z ⟶ Y`, from the sections over `Y` to the sections over `Z`.
abbrev res (F : Sheaf J (ModuleCat.{w} R)) {Z Y : C} (a : Z ⟶ Y) :
    F.obj.obj (op Y) →ₗ[R] F.obj.obj (op Z) := (F.obj.map a.op).hom

-- The linear map on the sections over an object `Y` given by a morphism of sheaves of modules over
-- a commutative ring `R`.
abbrev onSections {F G : Sheaf J (ModuleCat.{w} R)} (φ : F ⟶ G) (Y : C) :
    F.obj.obj (op Y) →ₗ[R] G.obj.obj (op Y) := (φ.hom.app (op Y)).hom

omit [HasSheafify J (ModuleCat.{w} R)] in
-- `NatTrans.naturality_apply` for the restriction maps.
private lemma onSections_res {F G : Sheaf J (ModuleCat.{w} R)} (φ : F ⟶ G) {Z Y : C} (a : Z ⟶ Y)
    (s : F.obj.obj (op Y)) : onSections φ Z (res F a s) = res G a (onSections φ Y s) :=
  NatTrans.naturality_apply φ.hom a.op s

omit [HasSheafify J (ModuleCat.{w} R)] in
-- `Functor.map_comp` for the restriction maps, on an element.
private lemma res_comp (F : Sheaf J (ModuleCat.{w} R)) {Z' Z Y : C} (b : Z' ⟶ Z) (a : Z ⟶ Y)
    (s : F.obj.obj (op Y)) : res F (b ≫ a) s = res F b (res F a s) :=
  congrArg (fun ψ ↦ ModuleCat.Hom.hom ψ s) (F.obj.map_comp a.op b.op)

omit [HasSheafify J (ModuleCat.{w} R)] in
private lemma onSections_comp {F G H : Sheaf J (ModuleCat.{w} R)} (φ : F ⟶ G) (ψ : G ⟶ H) (Y : C)
    (s : F.obj.obj (op Y)) : onSections (φ ≫ ψ) Y s = onSections ψ Y (onSections φ Y s) := rfl

variable (J R) in
-- The constant sheaf of `R`-modules with value `R`, for a commutative ring `R`.
noncomputable abbrev unitSheaf : Sheaf J (ModuleCat.{w} R) :=
  (constantSheaf J (ModuleCat.{w} R)).obj (ModuleCat.of R (ULift.{w} R))

-- The global section given by a morphism from the constant sheaf `R`.
private noncomputable def toSection {Q : Sheaf J (ModuleCat.{w} R)} (φ : unitSheaf J R ⟶ Q) :
    Q.obj.obj (op T) :=
  (((constantSheafAdj J (ModuleCat.{w} R) hT).homEquiv _ _) φ).hom ⟨1⟩

-- On a site with a terminal object `T`, the morphism from the constant sheaf `R` to a sheaf `Q` of
-- modules over a commutative ring `R` given by a section of `Q` over `T`.
noncomputable def ofSection {Q : Sheaf J (ModuleCat.{w} R)} (q : Q.obj.obj (op T)) :
    unitSheaf J R ⟶ Q :=
  ((constantSheafAdj J (ModuleCat.{w} R) hT).homEquiv _ _).symm
    (ModuleCat.ofHom ((LinearMap.toSpanSingleton R _ q).comp
      ULift.moduleEquiv.toLinearMap))

private lemma toSection_ofSection {Q : Sheaf J (ModuleCat.{w} R)} (q : Q.obj.obj (op T)) :
    toSection hT (ofSection hT q) = q := by
  rw [toSection, ofSection, Equiv.apply_symm_apply]
  exact one_smul R q

private lemma ofSection_toSection {Q : Sheaf J (ModuleCat.{w} R)} (φ : unitSheaf J R ⟶ Q) :
    ofSection hT (toSection hT φ) = φ := by
  rw [ofSection, Equiv.symm_apply_eq]
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun r ↦ ?_
  obtain ⟨r⟩ := r
  change r • toSection hT φ = _
  rw [toSection, ← map_smul]
  congr 1
  exact ULift.ext (mul_one r)

private lemma toSection_comp {Q Q' : Sheaf J (ModuleCat.{w} R)} (φ : unitSheaf J R ⟶ Q)
    (ψ : Q ⟶ Q') : toSection hT (φ ≫ ψ) = onSections ψ T (toSection hT φ) := by
  rw [toSection, Adjunction.homEquiv_naturality_right]
  rfl

private lemma ofSection_comp {Q Q' : Sheaf J (ModuleCat.{w} R)} (q : Q.obj.obj (op T))
    (ψ : Q ⟶ Q') : ofSection hT q ≫ ψ = ofSection hT (onSections ψ T q) := by
  rw [← ofSection_toSection hT (ofSection hT q ≫ ψ), toSection_comp, toSection_ofSection]

private lemma toSection_injective {Q : Sheaf J (ModuleCat.{w} R)} :
    Function.Injective (toSection hT (Q := Q)) :=
  Function.LeftInverse.injective (ofSection_toSection hT)

variable {T₂ : C} (hT₂ : IsTerminal T₂)

private lemma toSection_id : toSection hT (𝟙 (unitSheaf J R)) =
    ((toSheafify J ((Functor.const Cᵒᵖ).obj (ModuleCat.of R (ULift.{w} R)))).app (op T)).hom
      (ULift.up (1 : R)) := by
  rw [toSection, Adjunction.homEquiv_id, constantSheafAdj, Adjunction.comp_unit_app,
    sheafificationAdjunction_unit_app]
  rfl

private lemma toSection_eq_res {Q : Sheaf J (ModuleCat.{w} R)} (φ : unitSheaf J R ⟶ Q) :
    toSection hT₂ φ = res Q (hT.from T₂) (toSection hT φ) := by
  have h := congrArg (fun ψ ↦ ModuleCat.Hom.hom ψ (ULift.up (1 : R)))
    ((toSheafify J ((Functor.const Cᵒᵖ).obj (ModuleCat.of R (ULift.{w} R)))).naturality
      (hT.from T₂).op)
  have h' : toSection hT₂ (𝟙 (unitSheaf J R)) =
      res (unitSheaf J R) (hT.from T₂) (toSection hT (𝟙 _)) := by
    rw [toSection_id, toSection_id]
    exact h
  rw [← Category.id_comp φ, toSection_comp, toSection_comp, h', onSections_res]

private lemma ofSection_res {Q : Sheaf J (ModuleCat.{w} R)} (q : Q.obj.obj (op T)) :
    ofSection hT₂ (res Q (hT.from T₂) q) = ofSection hT q := by
  apply toSection_injective hT₂
  rw [toSection_ofSection, toSection_eq_res hT hT₂, toSection_ofSection]

private lemma toSection_add {Q : Sheaf J (ModuleCat.{w} R)} (φ ψ : unitSheaf J R ⟶ Q) :
    toSection hT (φ + ψ) = toSection hT φ + toSection hT ψ := by
  have h : ((constantSheafAdj J (ModuleCat.{w} R) hT).homEquiv _ _) (φ + ψ) =
      ((constantSheafAdj J (ModuleCat.{w} R) hT).homEquiv _ _) φ +
        ((constantSheafAdj J (ModuleCat.{w} R) hT).homEquiv _ _) ψ := by
    simp only [Adjunction.homEquiv_unit]
    exact Preadditive.comp_add _ _ _ _ _ _
  rw [toSection, h]
  rfl

private lemma ofSection_add {Q : Sheaf J (ModuleCat.{w} R)} (q q' : Q.obj.obj (op T)) :
    ofSection hT (q + q') = ofSection hT q + ofSection hT q' :=
  toSection_injective hT (by simp only [toSection_add, toSection_ofSection])

private lemma ofSection_smul {Q : Sheaf J (ModuleCat.{w} R)} (r : R) (q : Q.obj.obj (op T)) :
    ofSection hT (r • q) = r • ofSection hT q := by
  have h : r • ofSection hT q = ofSection hT q ≫ (r • 𝟙 Q) := by
    rw [Linear.comp_smul, Category.comp_id]
  rw [h, ofSection_comp]
  rfl

end Sections

section Exact

variable [HasSheafify J (ModuleCat.{w} R)]
  {S : ShortComplex (Sheaf J (ModuleCat.{w} R))} (hS : S.ShortExact)

include hS

private lemma onSections_f_injective (Y : C) : Function.Injective (onSections S.f Y) := by
  have := hS.mono_f
  exact (ModuleCat.mono_iff_injective _).1
    (inferInstanceAs (Mono ((sheafToPresheaf J _ ⋙ (evaluation Cᵒᵖ _).obj (op Y)).map S.f)))

omit hS [HasSheafify J (ModuleCat.{w} R)] in
private lemma onSections_g_f (Y : C) (s : S.X₁.obj.obj (op Y)) :
    onSections S.g Y (onSections S.f Y s) = 0 :=
  ShortComplex.moduleCat_zero_apply
    (S.map (sheafToPresheaf J _ ⋙ (evaluation Cᵒᵖ (ModuleCat.{w} R)).obj (op Y))) s

private lemma exists_onSections_f_eq (Y : C) (s : S.X₂.obj.obj (op Y))
    (hs : onSections S.g Y s = 0) : ∃ m, onSections S.f Y m = s :=
  (ShortComplex.moduleCat_exact_iff _).1
    (hS.exact.map_of_mono_of_preservesKernel
      (sheafToPresheaf J _ ⋙ (evaluation Cᵒᵖ (ModuleCat.{w} R)).obj (op Y)) hS.mono_f
      inferInstance) s hs

end Exact

section Descent

variable [J.HasSheafCompose (forget (ModuleCat.{w} R))]

-- Sections of a sheaf descend along a covering morphism.
private lemma existsUnique_res_eq (F : Sheaf J (ModuleCat.{w} R)) {Y T : C} (p : Y ⟶ T)
    (hp : Sieve.generate (Presieve.singleton p) ∈ J T) (s : F.obj.obj (op Y))
    (h : ∀ ⦃Z : C⦄ (a b : Z ⟶ Y), a ≫ p = b ≫ p → res F a s = res F b s) :
    ∃! m, res F p m = s := by
  have h₁ := (isSheaf_iff_isSheaf_of_type J _).1 ((sheafCompose J (forget _)).obj F).property _ hp
  rw [← Presieve.isSheafFor_iff_generate] at h₁
  exact (Presieve.isSheafFor_singleton.1 h₁) s fun {Z} a b hab ↦ h a b hab

private lemma res_injective_of_mem (F : Sheaf J (ModuleCat.{w} R)) {Y T : C} (p : Y ⟶ T)
    (hp : Sieve.generate (Presieve.singleton p) ∈ J T) : Function.Injective (res F p) := by
  intro s s' hs
  obtain ⟨m, -, hm⟩ := existsUnique_res_eq F p hp (res F p s) fun Z a b hab ↦ by
    rw [← res_comp, ← res_comp, hab]
  rw [hm s rfl, hm s' hs.symm]

end Descent

section Rep

variable [HasSheafify J (ModuleCat.{w} R)] [HasExt.{t} (Sheaf J (ModuleCat.{w} R))]
  [EnoughInjectives (Sheaf J (ModuleCat.{w} R))] {T : C} (hT : IsTerminal T)

-- The families of sections of a sheaf `F` of modules over a commutative ring indexed by the pairs
-- of morphisms `Z ⟶ Y`, for all objects `Z`, the section of such an index being a section over `Z`.
abbrev Cochain (F : Sheaf J (ModuleCat.{w} R)) (Y : C) :=
  ∀ ⦃Z : C⦄, (Z ⟶ Y) → (Z ⟶ Y) → F.obj.obj (op Z)

-- Let `F` be a sheaf of modules over a commutative ring `R` on a site with a terminal object `T`
-- and with enough injective sheaves of `R`-modules, and `0 → F → I → I/F → 0` the exact sequence of
-- an embedding of `F` in an injective sheaf. The class `x` of the first cohomology `Ext¹(R, F)` is
-- given on an object `Y` by the cochain `c`: `x` is the image of a section `q` of `I/F` over `T`
-- whose restriction to `Y` lifts to a section `i` of `I` over `Y` with `b^* i - a^* i = c a b` for
-- all `a b : Z ⟶ Y`.
def Rep {F : Sheaf J (ModuleCat.{w} R)} (x : Ext.{t} (unitSheaf J R) F 1) (Y : C)
    (c : Cochain F Y) : Prop :=
  ∃ (q : (injectiveSequence F).X₃.obj.obj (op T)) (i : (injectiveSequence F).X₂.obj.obj (op Y)),
    x = (Ext.mk₀ (ofSection hT q)).comp (injectiveSequence_shortExact F).extClass (zero_add 1) ∧
    onSections (injectiveSequence F).g Y i = res _ (hT.from Y) q ∧
    ∀ ⦃Z : C⦄ (a b : Z ⟶ Y), res _ b i - res _ a i = onSections (injectiveSequence F).f Z (c a b)

variable {hT} {F : Sheaf J (ModuleCat.{w} R)}

-- A class obtained from any short exact sequence and a map of coefficients.
private lemma Rep.of_shortExact {S : ShortComplex (Sheaf J (ModuleCat.{w} R))} (hS : S.ShortExact)
    (q : S.X₃.obj.obj (op T)) (κ : S.X₁ ⟶ F) {Y : C} (i : S.X₂.obj.obj (op Y))
    (hi : onSections S.g Y i = res _ (hT.from Y) q) {c : Cochain F Y}
    (hc : ∀ ⦃Z : C⦄ (a b : Z ⟶ Y), ∃ d, onSections S.f Z d = res _ b i - res _ a i ∧
      onSections κ Z d = c a b) :
    Rep hT ((Ext.mk₀ (ofSection hT q)).comp
      (hS.extClass.comp (Ext.mk₀ κ) (add_zero 1)) (zero_add 1)) Y c := by
  have := hS.mono_f
  let l : S.X₂ ⟶ Injective.under F := Injective.factorThru (κ ≫ Injective.ι F) S.f
  have hl : S.f ≫ l = κ ≫ Injective.ι F := Injective.comp_factorThru _ _
  obtain ⟨m, hm⟩ := CokernelCofork.IsColimit.desc' hS.gIsCokernel
    (l ≫ cokernel.π (Injective.ι F)) (by rw [reassoc_of% hl, cokernel.condition, comp_zero])
  have hm' : S.g ≫ m = l ≫ cokernel.π (Injective.ι F) := hm
  let φ : S ⟶ injectiveSequence F := ShortComplex.homMk κ l m hl.symm hm'.symm
  have hn := ShortComplex.ShortExact.extClass_naturality hS (injectiveSequence_shortExact F) φ
  change hS.extClass.comp (Ext.mk₀ κ) (add_zero 1) =
    (Ext.mk₀ m).comp (injectiveSequence_shortExact F).extClass (zero_add 1) at hn
  refine ⟨onSections m T q, onSections l Y i, ?_, ?_, ?_⟩
  · rw [hn, Ext.mk₀_comp_mk₀_assoc, ofSection_comp]
  · change onSections (cokernel.π (Injective.ι F)) Y (onSections l Y i) = _
    rw [← onSections_comp, ← hm', onSections_comp, hi, onSections_res]
  · intro Z a b
    obtain ⟨d, hd, hd'⟩ := hc a b
    rw [← onSections_res, ← onSections_res, ← map_sub, ← hd, ← onSections_comp, hl, onSections_comp,
      hd']

lemma Rep.natural {x : Ext.{t} (unitSheaf J R) F 1} {Y : C} {c : Cochain F Y} (h : Rep hT x Y c)
    {Z' Z : C} (t : Z' ⟶ Z) (a b : Z ⟶ Y) : c (t ≫ a) (t ≫ b) = Sheaf.res F t (c a b) := by
  obtain ⟨q, i, -, -, hc⟩ := h
  apply onSections_f_injective (injectiveSequence_shortExact F)
  rw [← hc, onSections_res, ← hc, map_sub, res_comp, res_comp]

lemma Rep.additive {x : Ext.{t} (unitSheaf J R) F 1} {Y : C} {c : Cochain F Y} (h : Rep hT x Y c)
    {Z : C} (a b d : Z ⟶ Y) : c a b + c b d = c a d := by
  obtain ⟨q, i, -, -, hc⟩ := h
  apply onSections_f_injective (injectiveSequence_shortExact F)
  rw [map_add, ← hc, ← hc, ← hc]
  abel

-- A class comes from a global section of `I/F`; it is given by a cochain on every object over which
-- this section lifts to `I`.
lemma exists_section_forall_exists_rep (x : Ext.{t} (unitSheaf J R) F 1) :
    ∃ q : (injectiveSequence F).X₃.obj.obj (op T), ∀ ⦃Y : C⦄
      (i : (injectiveSequence F).X₂.obj.obj (op Y)),
      onSections (injectiveSequence F).g Y i = Sheaf.res _ (hT.from Y) q →
        ∃ c : Cochain F Y, Rep hT x Y c := by
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ (unitSheaf J R) (injectiveSequence_shortExact F) x
    (Ext.eq_zero_of_injective _) (zero_add 1)
  obtain ⟨φ, rfl⟩ : ∃ φ, y = Ext.mk₀ φ := ⟨Ext.homEquiv₀ y, (Ext.mk₀_homEquiv₀_apply y).symm⟩
  refine ⟨toSection hT φ, fun Y i hi ↦ ?_⟩
  have key : ∀ ⦃Z : C⦄ (a b : Z ⟶ Y), ∃ d, onSections (injectiveSequence F).f Z d =
      Sheaf.res _ b i - Sheaf.res _ a i := by
    intro Z a b
    apply exists_onSections_f_eq (injectiveSequence_shortExact F)
    rw [map_sub, onSections_res, onSections_res, hi, ← res_comp, ← res_comp,
      hT.hom_ext (b ≫ _) (a ≫ _), sub_self]
  choose c hc using key
  exact ⟨c, toSection hT φ, i, by rw [ofSection_toSection, hy], hi, fun Z a b ↦ (hc a b).symm⟩

omit [HasExt.{t} (Sheaf J (ModuleCat.{w} R))] in
-- A global section of `I/F` lifts to `I` over the arrows of a covering sieve.
lemma exists_sieve_forall_exists_lift [J.HasSheafCompose (forget (ModuleCat.{w} R))]
    [J.WEqualsLocallyBijective (ModuleCat.{w} R)] (F : Sheaf J (ModuleCat.{w} R))
    (q : (injectiveSequence F).X₃.obj.obj (op T)) :
    ∃ S ∈ J T, ∀ ⦃Y : C⦄ (f : Y ⟶ T), S f → ∃ i : (injectiveSequence F).X₂.obj.obj (op Y),
      onSections (injectiveSequence F).g Y i = Sheaf.res _ f q := by
  have hs : Sheaf.IsLocallySurjective (injectiveSequence F).g :=
    (Sheaf.isLocallySurjective_iff_epi' _ _).2 (injectiveSequence_shortExact F).epi_g
  exact ⟨_, Presheaf.imageSieve_mem J (injectiveSequence F).g.hom q, fun Y f hf ↦ hf⟩

-- Let `F` be a sheaf of modules over a commutative ring `R` on a site with a terminal object `T`
-- and with enough injective sheaves of `R`-modules, and `Y` an object whose morphism to `T` is a
-- covering. A class of `Ext¹(R, F)` that is given on `Y` by a cochain of the form
-- `c a b = b^* f - a^* f`, for a section `f` of `F` over `Y`, is zero.
lemma Rep.eq_zero [J.HasSheafCompose (forget (ModuleCat.{w} R))]
    {x : Ext.{t} (unitSheaf J R) F 1} {Y : C} {c : Cochain F Y} (h : Rep hT x Y c)
    (hY : Sieve.generate (Presieve.singleton (hT.from Y)) ∈ J T) (f : F.obj.obj (op Y))
    (hf : ∀ ⦃Z : C⦄ (a b : Z ⟶ Y), c a b = res F b f - res F a f) : x = 0 := by
  obtain ⟨q, i, rfl, hi, hc⟩ := h
  obtain ⟨j, hj, -⟩ := existsUnique_res_eq (injectiveSequence F).X₂ (hT.from Y) hY
    (i - onSections (injectiveSequence F).f Y f) (by
      intro Z a b _
      have h1 := hc a b
      rw [hf, map_sub, onSections_res, onSections_res] at h1
      rw [map_sub, map_sub, ← sub_eq_zero]
      rw [← sub_eq_zero] at h1
      rw [← neg_eq_zero, ← h1]
      abel)
  have hq : onSections (injectiveSequence F).g T j = q := by
    apply res_injective_of_mem _ (hT.from Y) hY
    rw [← onSections_res, hj, map_sub, hi, onSections_g_f, sub_zero]
  rw [← hq, ← ofSection_comp, ← Ext.mk₀_comp_mk₀_assoc,
    ShortComplex.ShortExact.comp_extClass, Ext.comp_zero]

lemma Rep.exists_of_eq_zero {Y : C} {c : Cochain F Y}
    (h : Rep hT (0 : Ext.{t} (unitSheaf J R) F 1) Y c) :
    ∃ f : F.obj.obj (op Y), ∀ ⦃Z : C⦄ (a b : Z ⟶ Y), c a b = res F b f - res F a f := by
  obtain ⟨q, i, h0, hi, hc⟩ := h
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ (unitSheaf J R) (injectiveSequence_shortExact F)
    (Ext.mk₀ (ofSection hT q)) (zero_add 1) h0.symm
  obtain ⟨φ, rfl⟩ : ∃ φ, y = Ext.mk₀ φ := ⟨Ext.homEquiv₀ y, (Ext.mk₀_homEquiv₀_apply y).symm⟩
  have hφ : φ ≫ (injectiveSequence F).g = ofSection hT q := by
    rw [Ext.mk₀_comp_mk₀] at hy
    exact Ext.homEquiv₀.symm.injective hy
  have hq : onSections (injectiveSequence F).g T (toSection hT φ) = q := by
    rw [← toSection_comp, hφ, toSection_ofSection]
  obtain ⟨f, hf⟩ := exists_onSections_f_eq (injectiveSequence_shortExact F) Y
    (i - res _ (hT.from Y) (toSection hT φ)) (by rw [map_sub, hi, onSections_res, hq, sub_self])
  refine ⟨f, fun Z a b ↦ onSections_f_injective (injectiveSequence_shortExact F) Z ?_⟩
  rw [← hc, map_sub, onSections_res, onSections_res, hf, map_sub, map_sub, ← res_comp, ← res_comp,
    hT.hom_ext (b ≫ _) (a ≫ _)]
  abel

lemma Rep.res {x : Ext.{t} (unitSheaf J R) F 1} {Y Y' : C} {c : Cochain F Y} (h : Rep hT x Y c)
    (g : Y' ⟶ Y) : Rep hT x Y' (fun _ a b ↦ c (a ≫ g) (b ≫ g)) := by
  obtain ⟨q, i, hx, hi, hc⟩ := h
  refine ⟨q, Sheaf.res _ g i, hx, ?_, fun Z a b ↦ ?_⟩
  · rw [onSections_res, hi, ← res_comp, hT.hom_ext (g ≫ _) (hT.from Y')]
  · rw [← hc, res_comp, res_comp]

lemma Rep.congr {x : Ext.{t} (unitSheaf J R) F 1} {Y : C} {c c' : Cochain F Y} (h : Rep hT x Y c)
    (hcc : ∀ ⦃Z : C⦄ (a b : Z ⟶ Y), c a b = c' a b) : Rep hT x Y c' := by
  obtain ⟨q, i, hx, hi, hc⟩ := h
  exact ⟨q, i, hx, hi, fun Z a b ↦ by rw [hc, hcc]⟩

lemma Rep.add {x x' : Ext.{t} (unitSheaf J R) F 1} {Y : C} {c c' : Cochain F Y}
    (h : Rep hT x Y c) (h' : Rep hT x' Y c') : Rep hT (x + x') Y (fun _ a b ↦ c a b + c' a b) := by
  obtain ⟨q, i, rfl, hi, hc⟩ := h
  obtain ⟨q', i', rfl, hi', hc'⟩ := h'
  refine ⟨q + q', i + i', ?_, ?_, fun Z a b ↦ ?_⟩
  · rw [ofSection_add, Ext.mk₀_add, Ext.add_comp]
  · rw [map_add, map_add, hi, hi']
  · rw [map_add, map_add, map_add, ← hc, ← hc']
    abel

lemma Rep.smul {x : Ext.{t} (unitSheaf J R) F 1} {Y : C} {c : Cochain F Y}
    (h : Rep hT x Y c) (r : R) : Rep hT (r • x) Y (fun _ a b ↦ r • c a b) := by
  obtain ⟨q, i, rfl, hi, hc⟩ := h
  refine ⟨r • q, r • i, ?_, ?_, fun Z a b ↦ ?_⟩
  · rw [ofSection_smul, Ext.mk₀_smul, Ext.smul_comp]
  · rw [map_smul, map_smul, hi]
  · rw [map_smul, map_smul, map_smul, ← hc, smul_sub]

lemma Rep.terminal {T₂ : C} (hT₂ : IsTerminal T₂) {x : Ext.{t} (unitSheaf J R) F 1} {Y : C}
    {c : Cochain F Y} (h : Rep hT x Y c) : Rep hT₂ x Y c := by
  obtain ⟨q, i, rfl, hi, hc⟩ := h
  refine ⟨Sheaf.res _ (hT.from T₂) q, i, by rw [ofSection_res], ?_, hc⟩
  rw [hi, ← res_comp, hT.hom_ext (hT₂.from Y ≫ _) (hT.from Y)]

lemma Rep.unique [J.HasSheafCompose (forget (ModuleCat.{w} R))]
    {x x' : Ext.{t} (unitSheaf J R) F 1} {Y : C} {c : Cochain F Y} (h : Rep hT x Y c)
    (h' : Rep hT x' Y c) (hY : Sieve.generate (Presieve.singleton (hT.from Y)) ∈ J T) : x = x' := by
  have h1 := (h.add (h'.smul (-1))).eq_zero hY 0 (fun Z a b ↦ by simp)
  rwa [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h1

-- Let `F` be a sheaf of modules over a commutative ring `R` on a site with a terminal object `T`
-- and with enough injective sheaves of `R`-modules, `F ⟶ A` a monomorphism of sheaves, and `Y` an
-- object whose morphism to `T` is a covering. A cochain `c` on `Y` with values in `F` such that
-- `c a b = b^* i - a^* i` in `A` for all `a b : Z ⟶ Y`, for a section `i` of `A` over `Y`, gives a
-- class of `Ext¹(R, F)`.
lemma exists_rep_of_mono [J.HasSheafCompose (forget (ModuleCat.{w} R))]
    {A : Sheaf J (ModuleCat.{w} R)} (η : F ⟶ A) [Mono η] {Y : C}
    (hY : Sieve.generate (Presieve.singleton (hT.from Y)) ∈ J T) (i : A.obj.obj (op Y))
    {c : Cochain F Y}
    (h : ∀ ⦃Z : C⦄ (a b : Z ⟶ Y), Sheaf.res A b i - Sheaf.res A a i = onSections η Z (c a b)) :
    ∃ x : Ext.{t} (unitSheaf J R) F 1, Rep hT x Y c := by
  let S : ShortComplex (Sheaf J (ModuleCat.{w} R)) :=
    ShortComplex.mk η (cokernel.π η) (cokernel.condition _)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel η }
  obtain ⟨q, hq, -⟩ := existsUnique_res_eq S.X₃ (hT.from Y) hY (onSections S.g Y i) (by
    intro Z a b _
    rw [← onSections_res, ← onSections_res, ← sub_eq_zero, ← map_sub, ← neg_sub, h, map_neg]
    exact neg_eq_zero.2 (onSections_g_f (S := S) Z (c a b)))
  exact ⟨_, Rep.of_shortExact hS q (𝟙 F) i hq.symm fun Z a b ↦ ⟨c a b, (h a b).symm, rfl⟩⟩

end Rep

section Pullback

variable [HasSheafify J (ModuleCat.{w} R)] [HasExt.{t} (Sheaf J (ModuleCat.{w} R))]
  [EnoughInjectives (Sheaf J (ModuleCat.{w} R))] {T : C} {hT : IsTerminal T}
  {C' : Type u} [Category.{v} C'] {J' : GrothendieckTopology C'}
  [HasSheafify J' (ModuleCat.{w} R)] [HasExt.{t} (Sheaf J' (ModuleCat.{w} R))]
  [EnoughInjectives (Sheaf J' (ModuleCat.{w} R))] {G : C ⥤ C'} [G.IsContinuous J J']
  {hT' : IsTerminal (G.obj T)}
  {L : Sheaf J (ModuleCat.{w} R) ⥤ Sheaf J' (ModuleCat.{w} R)} [L.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  (adj : L ⊣ G.sheafPushforwardContinuous (ModuleCat.{w} R) J J')

variable (hT hT') in
-- The isomorphism between the inverse image of the constant sheaf `R` and the constant sheaf `R`,
-- for a commutative ring `R` and a continuous functor between sites that preserves the terminal
-- object.
noncomputable abbrev unitIso : L.obj (unitSheaf J R) ≅ unitSheaf J' R :=
  (((constantSheafAdj J (ModuleCat.{w} R) hT).comp adj).leftAdjointUniq
    (constantSheafAdj J' (ModuleCat.{w} R) hT')).app (ModuleCat.of R (ULift.{w} R))

-- For a continuous functor `G` between sites, the map from the sections over `Y` of a sheaf of
-- modules over a commutative ring to the sections over `G Y` of its inverse image.
noncomputable def unitSection (Q : Sheaf J (ModuleCat.{w} R)) (Y : C) :
    Q.obj.obj (op Y) →ₗ[R] (L.obj Q).obj.obj (op (G.obj Y)) :=
  onSections (adj.unit.app Q) Y

omit [HasSheafify J (ModuleCat.{w} R)] [HasExt.{t} (Sheaf J (ModuleCat.{w} R))]
  [EnoughInjectives (Sheaf J (ModuleCat.{w} R))] [HasSheafify J' (ModuleCat.{w} R)]
  [HasExt.{t} (Sheaf J' (ModuleCat.{w} R))]
  [EnoughInjectives (Sheaf J' (ModuleCat.{w} R))]
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] in
private lemma unitSection_res (Q : Sheaf J (ModuleCat.{w} R)) {Z Y : C} (a : Z ⟶ Y)
    (s : Q.obj.obj (op Y)) :
    unitSection adj Q Z (res Q a s) = res (L.obj Q) (G.map a) (unitSection adj Q Y s) :=
  onSections_res (adj.unit.app Q) a s

omit [HasSheafify J (ModuleCat.{w} R)] [HasExt.{t} (Sheaf J (ModuleCat.{w} R))]
  [EnoughInjectives (Sheaf J (ModuleCat.{w} R))] [HasSheafify J' (ModuleCat.{w} R)]
  [HasExt.{t} (Sheaf J' (ModuleCat.{w} R))]
  [EnoughInjectives (Sheaf J' (ModuleCat.{w} R))]
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] in
private lemma onSections_map_unitSection {Q Q' : Sheaf J (ModuleCat.{w} R)} (φ : Q ⟶ Q') (Y : C)
    (s : Q.obj.obj (op Y)) :
    onSections (L.map φ) (G.obj Y) (unitSection adj Q Y s) =
      unitSection adj Q' Y (onSections φ Y s) :=
  (congrArg (fun ψ : Q ⟶ (L ⋙ G.sheafPushforwardContinuous (ModuleCat.{w} R) J J').obj Q' ↦
    onSections ψ Y s) (adj.unit.naturality φ)).symm

omit [HasExt.{t} (Sheaf J (ModuleCat.{w} R))] [EnoughInjectives (Sheaf J (ModuleCat.{w} R))]
  [HasExt.{t} (Sheaf J' (ModuleCat.{w} R))] [EnoughInjectives (Sheaf J' (ModuleCat.{w} R))]
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] in
private lemma toSection_unitIso_inv :
    toSection hT' (unitIso hT hT' adj).inv =
      unitSection adj (unitSheaf J R) T (toSection hT (𝟙 _)) := by
  have h1 := Adjunction.unit_leftAdjointUniq_hom_app (constantSheafAdj J' (ModuleCat.{w} R) hT')
    ((constantSheafAdj J (ModuleCat.{w} R) hT).comp adj) (ModuleCat.of R (ULift.{w} R))
  have h2 : (unitIso hT hT' adj).inv = ((constantSheafAdj J' (ModuleCat.{w} R) hT').leftAdjointUniq
    ((constantSheafAdj J (ModuleCat.{w} R) hT).comp adj)).hom.app (ModuleCat.of R (ULift.{w} R)) :=
    Adjunction.leftAdjointUniq_inv_app _ _ _
  rw [Adjunction.comp_unit_app] at h1
  have h3 := ModuleCat.hom_ext_iff.1 h1
  have h4 := LinearMap.congr_fun h3 (ULift.up (1 : R))
  have h5 : toSection hT (𝟙 (unitSheaf J R)) =
      ((constantSheafAdj J (ModuleCat.{w} R) hT).unit.app (ModuleCat.of R (ULift.{w} R))).hom
        (ULift.up (1 : R)) := by
    rw [toSection, Adjunction.homEquiv_id]
  have h6 : toSection hT' (unitIso hT hT' adj).inv =
      ((constantSheafAdj J' (ModuleCat.{w} R) hT').unit.app (ModuleCat.of R (ULift.{w} R)) ≫
        ((sheafSections J' (ModuleCat.{w} R)).obj (op (G.obj T))).map
          (unitIso hT hT' adj).inv).hom (ULift.up (1 : R)) := by
    rw [toSection, Adjunction.homEquiv_unit]
  rw [h6, h5, h2]
  exact h4

omit [HasExt.{t} (Sheaf J (ModuleCat.{w} R))] [EnoughInjectives (Sheaf J (ModuleCat.{w} R))]
  [HasExt.{t} (Sheaf J' (ModuleCat.{w} R))] [EnoughInjectives (Sheaf J' (ModuleCat.{w} R))]
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] in
private lemma unitIso_inv_comp_map {Q : Sheaf J (ModuleCat.{w} R)} (q : Q.obj.obj (op T)) :
    (unitIso hT hT' adj).inv ≫ L.map (ofSection hT q) =
      ofSection hT' (unitSection adj Q T q) := by
  apply toSection_injective hT'
  rw [toSection_ofSection hT' (Q := L.obj Q)]
  refine (toSection_comp hT' _ _).trans ?_
  rw [toSection_unitIso_inv, onSections_map_unitSection, ← toSection_comp, Category.id_comp,
    toSection_ofSection]

-- Inverse image of classes. Let `G` be a continuous functor between sites that preserves the
-- terminal object, with an exact inverse image functor `L` on sheaves of modules over a commutative
-- ring `R`, and assume that there are enough injective sheaves of `R`-modules on both sites. Let
-- `F` and `F'` be sheaves of `R`-modules on the two sites, `κ : L F ⟶ F'` a morphism, and `c` a
-- cochain on `Y` that gives a class `x` of `Ext¹(R, F)`. Let `c'` be a cochain on `G Y` with values
-- in `F'` such that, for all `a' b' : Z' ⟶ G Y`, there are morphisms `a b : Z ⟶ Y` and
-- `g : Z' ⟶ G Z` with `g ≫ G a = a'` and `g ≫ G b = b'` for which `c' a' b'` is the restriction
-- along `g` of the image of `c a b`. Then `c'` gives the image of `x` in `Ext¹(R, F')`.
lemma Rep.map {F : Sheaf J (ModuleCat.{w} R)} {F' : Sheaf J' (ModuleCat.{w} R)} (κ : L.obj F ⟶ F')
    {x : Ext.{t} (unitSheaf J R) F 1} {Y : C} {c : Cochain F Y} (h : Rep hT x Y c)
    {c' : Cochain F' (G.obj Y)}
    (hc : ∀ ⦃Z' : C'⦄ (a' b' : Z' ⟶ G.obj Y), ∃ (Z : C) (a b : Z ⟶ Y) (g : Z' ⟶ G.obj Z),
      g ≫ G.map a = a' ∧ g ≫ G.map b = b' ∧
        c' a' b' = Sheaf.res F' g (onSections κ (G.obj Z) (unitSection adj F Z (c a b)))) :
    Rep hT' ((Ext.mk₀ (unitIso hT hT' adj).inv).comp
      ((Ext.mapExactFunctor L x).comp (Ext.mk₀ κ) (add_zero 1)) (zero_add 1)) (G.obj Y) c' := by
  obtain ⟨q, i, rfl, hi, hi'⟩ := h
  have hS := (injectiveSequence_shortExact F).map_of_exact L
  have h1 := Rep.of_shortExact (hT := hT') (F := F') hS
    (unitSection adj (injectiveSequence F).X₃ T q) κ (Y := G.obj Y)
    (unitSection adj (injectiveSequence F).X₂ Y i) (c := c') ?_ ?_
  · convert h1 using 1
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_extClass,
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc, unitIso_inv_comp_map]
  · refine (onSections_map_unitSection adj (injectiveSequence F).g Y i).trans ?_
    rw [hi, unitSection_res, hT'.hom_ext (hT'.from (G.obj Y)) (G.map (hT.from Y))]
    rfl
  · intro Z' a' b'
    obtain ⟨Z, a, b, g, rfl, rfl, hg⟩ := hc a' b'
    refine ⟨Sheaf.res _ g (unitSection adj F Z (c a b)), ?_, ?_⟩
    · refine (onSections_res (L.map (injectiveSequence F).f) g _).trans ?_
      rw [onSections_map_unitSection, ← hi', map_sub, map_sub, unitSection_res, unitSection_res]
      rw [res_comp, res_comp]
      rfl
    · rw [hg, onSections_res]

end Pullback

end CategoryTheory.Sheaf
