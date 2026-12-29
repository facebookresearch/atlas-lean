/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffineModuleVanishing
public import MathlibExt.AlgebraicGeometry.CoherentAnalyticHypercohomology
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Skyscraper modules at complex points and faithfulness of the analytic pullback

For a complex point `z` of a complex scheme `X`, `skyscraper X d z` is the module over the
holomorphic functions whose sections over an open set are the complex numbers if the set contains
`z`, and zero otherwise; a function acts through its value at `z`. If `X` is quasi-compact and
locally of finite type and the analytic pullback is left exact, a morphism from the structure sheaf
to any module on `X` is zero as soon as its analytic pullback is zero.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.AnalyticSkyscraper

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open scoped Manifold ContDiff

variable (X : ComplexScheme) (d : ℕ) [AnalyticManifold X d]

/-- The value of a holomorphic function at a point of its domain, as a ring homomorphism. -/
def valueAt (z : space X) (U : Opens (space X)) (h : z ∈ U) :
    (holomorphicRingSheaf X d).obj.obj (op U) →+* ℂ where
  toFun f := (show C^∞⟮𝓘(ℂ, CoordinateSpace d), U; 𝓘(ℂ), ℂ⟯ from f) ⟨z, h⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem valueAt_apply (z : space X) (U : Opens (space X)) (h : z ∈ U)
    (f : (holomorphicRingSheaf X d).obj.obj (op U)) :
    valueAt X d z U h f = (show C^∞⟮𝓘(ℂ, CoordinateSpace d), U; 𝓘(ℂ), ℂ⟯ from f) ⟨z, h⟩ := by
  exact rfl

theorem valueAt_map (z : space X) {U V : Opens (space X)} (i : V ⟶ U) (h : z ∈ V)
    (f : (holomorphicRingSheaf X d).obj.obj (op U)) :
    valueAt X d z V h ((holomorphicRingSheaf X d).obj.map i.op f) =
      valueAt X d z U (i.le h) f := by
  exact rfl

/-- A holomorphic function is determined by its values. -/
theorem ext_of_valueAt (U : Opens (space X)) (f g : (holomorphicRingSheaf X d).obj.obj (op U))
    (h : ∀ (z : space X) (hz : z ∈ U), valueAt X d z U hz f = valueAt X d z U hz g) : f = g :=
  ContMDiffMap.ext fun z ↦ h z.1 z.2

variable {X} in
/-- The sections of the skyscraper at `z` over `U`: a complex number if `z` lies in `U`. -/
abbrev Fiber (z : space X) (U : Opens (space X)) : Type := PLift (z ∈ U) → ℂ

variable {X} in
/-- The skyscraper presheaf of abelian groups at a complex point. -/
def skyscraperAb (z : space X) : TopCat.Presheaf Ab.{0} (space X) where
  obj U := AddCommGrpCat.of (Fiber z U.unop)
  map i := AddCommGrpCat.ofHom
    { toFun φ h := φ ⟨i.unop.le h.down⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Holomorphic functions act on the skyscraper at `z` through their value at `z`. -/
@[reducible]
def fiberModule (z : space X) (U : (Opens (space X))ᵒᵖ) :
    Module ((holomorphicRingSheaf X d).obj.obj U) (Fiber z U.unop) where
  smul f φ h := valueAt X d z U.unop h.down f * φ h
  one_smul φ := funext fun h ↦ by
    change valueAt X d z U.unop h.down 1 * φ h = φ h
    rw [map_one, one_mul]
  mul_smul f g φ := funext fun h ↦ by
    change valueAt X d z U.unop h.down (f * g) * φ h =
      valueAt X d z U.unop h.down f * (valueAt X d z U.unop h.down g * φ h)
    rw [map_mul, mul_assoc]
  smul_zero f := funext fun h ↦ mul_zero _
  smul_add f φ ψ := funext fun h ↦ mul_add _ _ _
  add_smul f g φ := funext fun h ↦ by
    change valueAt X d z U.unop h.down (f + g) * φ h =
      valueAt X d z U.unop h.down f * φ h + valueAt X d z U.unop h.down g * φ h
    rw [map_add, add_mul]
  zero_smul φ := funext fun h ↦ by
    change valueAt X d z U.unop h.down 0 * φ h = 0
    rw [map_zero, zero_mul]

/-- The skyscraper presheaf of modules at a complex point. -/
def skyscraperPresheaf (z : space X) :
    PresheafOfModules.{0} (holomorphicRingSheaf X d).obj :=
  @PresheafOfModules.ofPresheaf _ _ (holomorphicRingSheaf X d).obj (skyscraperAb z)
    (fun U ↦ fiberModule X d z U) (fun _ _ _ _ _ ↦ rfl)

variable {X} in
theorem isSheaf_skyscraperAb (z : space X) : TopCat.Presheaf.IsSheaf (skyscraperAb z) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget Ab)]
  refine TopCat.Presheaf.isSheaf_of_isSheafUniqueGluing_types _ fun ι U s hs ↦ ?_
  let s' (i : ι) : Fiber z (U i) := s i
  have hs' (i j : ι) (hi : z ∈ U i) (hj : z ∈ U j) : s' i ⟨hi⟩ = s' j ⟨hj⟩ :=
    congrFun (show (fun h : PLift (z ∈ U i ⊓ U j) ↦ s' i ⟨h.down.1⟩) =
      fun h : PLift (z ∈ U i ⊓ U j) ↦ s' j ⟨h.down.2⟩ from hs i j) ⟨⟨hi, hj⟩⟩
  let t : Fiber z (iSup U) := fun h ↦
    s' (Opens.mem_iSup.1 h.down).choose ⟨(Opens.mem_iSup.1 h.down).choose_spec⟩
  refine ⟨t, fun i ↦ funext fun h ↦ hs' _ _ _ _, fun t' ht ↦ funext fun h ↦ ?_⟩
  exact congrFun (ht (Opens.mem_iSup.1 h.down).choose) ⟨(Opens.mem_iSup.1 h.down).choose_spec⟩

/-- The skyscraper module at a complex point. -/
def skyscraper (z : space X) : AnalyticModules X d where
  val := skyscraperPresheaf X d z
  isSheaf := isSheaf_skyscraperAb z

/-- The complex number attached to a section of the skyscraper at `z` over an open set that
contains `z`. -/
def value (z : space X) (U : Opens (space X)) (h : z ∈ U) :
    (skyscraper X d z).val.obj (op U) →+ ℂ where
  toFun φ := (show Fiber z U from φ) ⟨h⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem value_smul (z : space X) (U : Opens (space X)) (h : z ∈ U)
    (f : (holomorphicRingSheaf X d).obj.obj (op U)) (φ : (skyscraper X d z).val.obj (op U)) :
    value X d z U h (f • φ) = valueAt X d z U h f * value X d z U h φ := by
  exact rfl

theorem value_map (z : space X) {U V : Opens (space X)} (i : V ⟶ U) (h : z ∈ V)
    (φ : (skyscraper X d z).val.obj (op U)) :
    value X d z V h ((skyscraper X d z).val.map i.op φ) = value X d z U (i.le h) φ := by
  exact rfl

/-- A section of the skyscraper is determined by its value. -/
theorem ext_of_value (z : space X) (U : Opens (space X)) (φ ψ : (skyscraper X d z).val.obj (op U))
    (h : ∀ hz : z ∈ U, value X d z U hz φ = value X d z U hz ψ) : φ = ψ :=
  funext fun hz : PLift (z ∈ U) ↦ h hz.down

variable [RegularFunctions X d]

/-- Assume that the analytic pullback is left exact, and let `s` be a morphism of modules with zero
analytic pullback. A morphism from the source of `s` to the pushforward of an analytic module is
zero if it vanishes on the kernel of `s`. -/
theorem eq_zero_of_pullback_map_eq_zero [PreservesFiniteLimits (pullback X d)]
    {A F : X.left.Modules} (s : A ⟶ F) (h : (pullback X d).map s = 0) (G : AnalyticModules X d)
    (t : A ⟶ (pushforward X d).obj G) (ht : kernel.ι s ≫ t = 0) : t = 0 := by
  let c := Abelian.coimage.π s
  let m := Abelian.factorThruCoimage s
  have hcm : c ≫ m = s := Abelian.coimage.fac s
  have h₁ : (pullback X d).map c = 0 := by
    rw [← cancel_mono ((pullback X d).map m), ← Functor.map_comp, hcm, h, zero_comp]
  let t' : Abelian.coimage s ⟶ (pushforward X d).obj G := cokernel.desc _ t ht
  have h₂ : t = c ≫ t' := (cokernel.π_desc _ _ _).symm
  apply ((pullbackPushforwardAdjunction X d).homEquiv A G).symm.injective
  rw [h₂, Adjunction.homEquiv_naturality_left_symm, h₁, zero_comp,
    ← zero_comp (f := (0 : A ⟶ (pushforward X d).obj G)),
    Adjunction.homEquiv_naturality_left_symm, Functor.map_zero, zero_comp]

/-- Evaluation at a complex point, as a morphism from the structure sheaf to the pushforward of the
skyscraper. -/
def evalUnit (z : space X) :
    AffineModuleVanishing.unitModule X.left ⟶ (pushforward X d).obj (skyscraper X d z) :=
  ((pushforward X d).obj (skyscraper X d z)).unitHomEquiv.symm
    ⟨fun V ↦ show Fiber z (analyticOpen X V.unop) from fun _ ↦ 1, fun _ ↦ rfl⟩

/-- Evaluation at a complex point sends a regular function to its value. -/
theorem value_evalUnit_app (z : space X) (V : X.left.Opens) (f : Γ(X.left, V))
    (h : z ∈ analyticOpen X V) :
    value X d z (analyticOpen X V) h ((evalUnit X d z).val.app (op V) f) =
      ComplexPoints.eval f z ((ComplexPoints.schemePoint_mem_iff z V).mp h) := by
  rw [← RegularFunctions.regularMap_eval (d := d) V f ⟨z, h⟩]
  exact mul_one _

/-- A regular function does not vanish at a complex point exactly when the point lies in the open
set where the function is invertible. -/
theorem eval_ne_zero_iff {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)} {U : Y.Opens} (g : Γ(Y, U))
    (p : ComplexPoints y) (hp : p.Mem U) :
    ComplexPoints.eval g p hp ≠ 0 ↔ p.Mem (Y.basicOpen g) := by
  constructor
  · intro h
    have h₁ : IsUnit ((Scheme.ΓSpecIso (.of ℂ)).hom (p.hom.appLE U ⊤ hp.ge g)) :=
      isUnit_iff_ne_zero.2 h
    have h₂ : IsUnit (p.hom.appLE U ⊤ hp.ge g) :=
      (MulEquiv.isUnit_map (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv).1 h₁
    have h₃ := Scheme.basicOpen_appLE p.hom ⊤ U hp.ge g
    rw [Scheme.basicOpen_of_isUnit _ h₂, top_inf_eq] at h₃
    exact h₃.symm
  · intro h
    have h₁ : IsUnit (Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op g) :=
      Y.toRingedSpace.isUnit_res_basicOpen g
    rw [← ComplexPoints.eval_map (Y.basicOpen_le g) g p h]
    exact (h₁.map (ComplexPoints.evalHom p h)).ne_zero

/-- Let `X` be quasi-compact and locally of finite type over the complex numbers, with left exact
analytic pullback. A morphism from the structure sheaf to a module on `X` is zero if its analytic
pullback is zero. -/
theorem eq_zero_of_pullback_map_unit_eq_zero [PreservesFiniteLimits (pullback X d)]
    [CompactSpace X.left] [LocallyOfFiniteType X.hom] {F : X.left.Modules}
    (s : AffineModuleVanishing.unitModule X.left ⟶ F)
    (h : (pullback X d).map s = 0) : s = 0 := by
  -- The points near which `s` vanishes.
  let N : Set X.left :=
    {x | ∃ V : X.left.Opens, x ∈ V ∧ s.val.app (op V) (1 : Γ(X.left, V)) = 0}
  have hN : IsOpen N := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨V, hxV, hV⟩
    exact ⟨V, fun y hy ↦ ⟨V, hy, hV⟩, V.2, hxV⟩
  have hres {V U : X.left.Opens} (hVU : V ≤ U) (f : Γ(X.left, U)) :
      s.val.app (op V) (X.left.presheaf.map (homOfLE hVU).op f) =
        F.val.map (homOfLE hVU).op (s.val.app (op U) f) :=
    PresheafOfModules.naturality_apply s.val (homOfLE hVU).op f
  have hmul {V : X.left.Opens} (f : Γ(X.left, V)) :
      s.val.app (op V) f = (show X.left.ringCatSheaf.obj.obj (op V) from f) •
        s.val.app (op V) (1 : Γ(X.left, V)) := by
    have h₁ : f = f * 1 := (mul_one f).symm
    exact (congrArg _ h₁).trans ((s.val.app (op V)).hom.map_smul f (1 : Γ(X.left, V)))
  by_cases hN' : N = Set.univ
  · -- Then `s` vanishes locally everywhere.
    have hs (V : X.left.Opens) : s.val.app (op V) (1 : Γ(X.left, V)) = 0 := by
      have hx (x : V) : ∃ U : X.left.Opens, (x : X.left) ∈ U ∧
          s.val.app (op U) (1 : Γ(X.left, U)) = 0 := hN'.ge (Set.mem_univ (x : X.left))
      choose U hxU hU using hx
      refine TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf _).obj F)
        (fun x ↦ V ⊓ U x) V (fun x ↦ homOfLE inf_le_left)
        (fun x hx ↦ Opens.mem_iSup.2 ⟨⟨x, hx⟩, hx, hxU ⟨x, hx⟩⟩) _ _ fun x ↦ ?_
      have h₁ := hres (inf_le_left : V ⊓ U x ≤ V) 1
      have h₂ := hres (inf_le_right : V ⊓ U x ≤ U x) 1
      rw [map_one] at h₁ h₂
      rw [hU x, map_zero] at h₂
      exact h₁.symm.trans (h₂.trans (map_zero _).symm)
    apply (SheafOfModules.unitHomEquiv F).injective
    refine Subtype.ext (funext fun V ↦ ?_)
    exact hs V.unop
  · obtain ⟨x, hx, hxc⟩ := IsClosed.exists_closed_singleton hN.isClosed_compl
      (Set.nonempty_compl.2 hN')
    let z : space X := ⟨pointOfClosedPoint X.hom x hxc, pointOfClosedPoint_comp X.hom x hxc⟩
    have hz : ComplexPoints.schemePoint (y := X.hom) z = x := pointOfClosedPoint_apply X.hom x hxc _
    have ht : evalUnit X d z = 0 := by
      refine eq_zero_of_pullback_map_eq_zero X d s h _ _ ?_
      apply SheafOfModules.Hom.ext
      refine PresheafOfModules.hom_ext fun V ↦ ?_
      ext k
      let f : Γ(X.left, V.unop) := (kernel.ι s).val.app V k
      have hf : s.val.app V f = 0 := congr($(kernel.condition s).val.app V k)
      refine ext_of_value X d z _ _ _ fun hzV ↦ ?_
      refine (value_evalUnit_app X d z V.unop f hzV).trans ?_
      by_contra hne
      have h₁ := (eval_ne_zero_iff f z _).1 hne
      refine hx ⟨X.left.basicOpen f, hz ▸ (ComplexPoints.schemePoint_mem_iff z _).2 h₁, ?_⟩
      -- On this open set `f` is invertible and acts as zero on the image of `1`.
      have h₂ := hres (X.left.basicOpen_le f) f
      rw [hmul] at h₂
      have h₃ : IsUnit (X.left.presheaf.map (homOfLE (X.left.basicOpen_le f)).op f) :=
        X.left.toRingedSpace.isUnit_res_basicOpen f
      have h₄ : F.val.map (homOfLE (X.left.basicOpen_le f)).op (s.val.app V f) = 0 := by
        rw [hf]
        exact map_zero (F.val.map (homOfLE (X.left.basicOpen_le f)).op).hom
      have h₅ : IsUnit (show X.left.ringCatSheaf.obj.obj (op (X.left.basicOpen f)) from
        X.left.presheaf.map (homOfLE (X.left.basicOpen_le f)).op f) := h₃
      exact h₅.smul_eq_zero.1 (h₂.trans h₄)
    have h₁ := value_evalUnit_app X d z ⊤ 1 trivial
    have h₂ : ComplexPoints.eval (1 : Γ(X.left, ⊤)) z
        ((ComplexPoints.schemePoint_mem_iff z ⊤).mp trivial) = 1 :=
      map_one (ComplexPoints.evalHom z ((ComplexPoints.schemePoint_mem_iff z ⊤).mp trivial))
    have h₃ : value X d z (analyticOpen X ⊤) trivial
        ((evalUnit X d z).val.app (op ⊤) (1 : Γ(X.left, ⊤))) = 0 := by
      rw [ht]
      exact map_zero _
    exact (zero_ne_one (h₃.symm.trans (h₁.trans h₂))).elim

end MathlibExt.AlgebraicGeometry.AnalyticSkyscraper
