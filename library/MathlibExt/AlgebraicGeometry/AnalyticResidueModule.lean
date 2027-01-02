/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.SectionRestriction
public import MathlibExt.AlgebraicGeometry.AffineResidueModule
public import MathlibExt.AlgebraicGeometry.AnalyticLocalParameters

import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The analytic pullback of the residue module of a closed point

Let `X` be a complex scheme that is smooth of relative dimension `d`, with a complex manifold
structure of dimension `d` on its complex points for which regular functions are holomorphic. The
analytic pullback of the residue module of a closed point is flasque, and its sections over an open
set that contains the point are the constant multiples of the canonical section.
-/

public section

namespace MathlibExt.AlgebraicGeometry.AnalyticResidueModule

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MathlibExt.Algebra.Category.ModuleCat.SectionRestriction
open MathlibExt.AlgebraicGeometry.AnalyticLocalParameters
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.AnalyticSkyscraper
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open scoped Manifold ContDiff

variable (X : ComplexScheme) (d : ℕ) [AnalyticManifold X d]

/-- A constant function, as a holomorphic function on an open set. -/
noncomputable def constant (U : Opens (space X)) (c : ℂ) :
    (holomorphicRingSheaf X d).obj.obj (op U) :=
  (ContMDiffMap.const c : C^∞⟮𝓘(ℂ, CoordinateSpace d), U; 𝓘(ℂ), ℂ⟯)

theorem valueAt_constant (U : Opens (space X)) (c : ℂ) (z : space X) (hz : z ∈ U) :
    valueAt X d z U hz (constant X d U c) = c := by
  rw [valueAt_apply]
  rfl

theorem map_constant {U V : Opens (space X)} (h : V ≤ U) (c : ℂ) :
    (holomorphicRingSheaf X d).obj.map (homOfLE h).op (constant X d U c) = constant X d V c :=
  ext_of_valueAt X d V _ _ fun z hz ↦ by rw [valueAt_map, valueAt_constant, valueAt_constant]

theorem mul_comm_section (U : Opens (space X)) (f g : (holomorphicRingSheaf X d).obj.obj (op U)) :
    f * g = g * f :=
  ext_of_valueAt X d U _ _ fun z hz ↦ by rw [map_mul, map_mul, mul_comm]

variable {X d} (Q : AnalyticModules X d) (q : SheafOfModules.unit (holomorphicRingSheaf X d) ⟶ Q)

/-- The canonical section of a quotient of the structure sheaf. -/
noncomputable def canonicalSection (U : Opens (space X)) : Q.val.obj (op U) :=
  q.val.app (op U) (1 : (holomorphicRingSheaf X d).obj.obj (op U))

theorem app_eq_smul (U : Opens (space X)) (f : (holomorphicRingSheaf X d).obj.obj (op U)) :
    q.val.app (op U) f = f • canonicalSection Q q U := by
  have h₁ : f = f * 1 := (mul_one f).symm
  exact (congrArg _ h₁).trans ((q.val.app (op U)).hom.map_smul f
    (1 : (holomorphicRingSheaf X d).obj.obj (op U)))

theorem res_canonicalSection {U V : Opens (space X)} (h : V ≤ U) :
    res Q h (canonicalSection Q q U) = canonicalSection Q q V := by
  have h₁ := app_res q h (1 : (holomorphicRingSheaf X d).obj.obj (op U))
  refine h₁.symm.trans (congrArg (q.val.app (op V)) ?_)
  exact map_one ((holomorphicRingSheaf X d).obj.map (homOfLE h).op).hom

theorem res_smul {U V : Opens (space X)} (h : V ≤ U)
    (f : (holomorphicRingSheaf X d).obj.obj (op U)) (s : Q.val.obj (op U)) :
    res Q h (f • s) = (holomorphicRingSheaf X d).obj.map (homOfLE h).op f • res Q h s :=
  Q.val.map_smul (homOfLE h).op f s

/-- Locally every section of a quotient of the structure sheaf is a multiple of the canonical
section. -/
theorem exists_local_smul [Epi q] {U : Opens (space X)} (s : Q.val.obj (op U)) (x : space X)
    (hx : x ∈ U) : ∃ (V : Opens (space X)) (_ : x ∈ V) (h : V ≤ U)
      (f : (holomorphicRingSheaf X d).obj.obj (op V)), f • canonicalSection Q q V = res Q h s := by
  obtain ⟨V, hxV, hV, f, hf⟩ := exists_local_lift q s x hx
  exact ⟨V, hxV, hV, f, (app_eq_smul Q q V f).symm.trans hf⟩

/-- If the canonical section of a quotient of the structure sheaf vanishes over an open set, then
all sections over smaller open sets are zero. -/
theorem section_eq_zero [Epi q] {D : Opens (space X)} (hD : canonicalSection Q q D = 0)
    {U : Opens (space X)} (hU : U ≤ D) (s : Q.val.obj (op U)) : s = 0 := by
  have h (x : U) : ∃ (V : Opens (space X)) (_ : (x : space X) ∈ V) (h : V ≤ U),
      res Q h s = 0 := by
    obtain ⟨V, hxV, hV, f, hf⟩ := exists_local_smul Q q s x x.2
    refine ⟨V, hxV, hV, ?_⟩
    rw [← hf, ← res_canonicalSection Q q (hV.trans hU), hD, res_zero, smul_zero]
  choose V hxV hV hs using h
  refine TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf _).obj Q) V U
    (fun x ↦ homOfLE (hV x)) (fun x hx ↦ Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩) s 0 fun x ↦ ?_
  exact (hs x).trans (res_zero Q (hV x)).symm

variable [RegularFunctions X d]

/-- Let `Q` be a quotient of the structure sheaf whose canonical section vanishes away from a
complex point `z` and is killed by all regular functions that vanish at `z`. Then every section of
`Q` is a constant multiple of the canonical section. -/
theorem exists_eq_constant_smul [SmoothOfRelativeDimension d X.hom] [Epi q] (z : space X)
    {D : Opens (space X)} (hD : canonicalSection Q q D = 0) (hzD : ∀ p : space X, p ≠ z → p ∈ D)
    (hz : ∀ (V : X.left.Opens) (hzV : z ∈ analyticOpen X V) (u : Γ(X.left, V)),
      ComplexPoints.eval u z ((ComplexPoints.schemePoint_mem_iff z V).mp hzV) = 0 →
        regular X d u • canonicalSection Q q (analyticOpen X V) = 0)
    (U : Opens (space X)) (s : Q.val.obj (op U)) :
    ∃ c : ℂ, s = constant X d U c • canonicalSection Q q U := by
  by_cases hzU : z ∈ U
  swap
  · refine ⟨0, ?_⟩
    have hU : U ≤ D := fun p hp ↦ hzD p fun h ↦ hzU (h ▸ hp)
    rw [section_eq_zero Q q hD hU s, section_eq_zero Q q hD hU (canonicalSection Q q U), smul_zero]
  obtain ⟨V, hzV, u, hu, hgen⟩ := exists_local_parameters X d z
  obtain ⟨N₁, hzN₁, hN₁, f, hf⟩ := exists_local_smul Q q s z hzU
  let c := valueAt X d z N₁ hzN₁ f
  obtain ⟨N₂, hzN₂, hN₂, hN₂V, k, hk⟩ := hgen N₁ hzN₁ (f - constant X d N₁ c) (by
    rw [map_sub, valueAt_constant, sub_self])
  refine ⟨c, ?_⟩
  -- Near `z` the section is `c` times the canonical section.
  have h₁ : res Q (hN₂.trans hN₁) s =
      res Q (hN₂.trans hN₁) (constant X d U c • canonicalSection Q q U) := by
    have h₂ : (holomorphicRingSheaf X d).obj.map (homOfLE hN₂).op (f - constant X d N₁ c) •
        canonicalSection Q q N₂ = 0 := by
      rw [hk, Finset.sum_smul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [mul_comm_section, mul_smul, ← res_canonicalSection Q q hN₂V, ← res_smul,
        hz V hzV (u i) (hu i), res_zero, smul_zero]
    rw [res_smul, map_constant, res_canonicalSection, ← res_res Q hN₂ hN₁, ← hf, res_smul,
      res_canonicalSection, ← sub_eq_zero, ← sub_smul, ← h₂, map_sub, map_constant]
  -- Away from `z` all sections are zero.
  refine TopCat.Sheaf.eq_of_locally_eq₂ ((SheafOfModules.toSheaf _).obj Q)
    (homOfLE (hN₂.trans hN₁)) (homOfLE (inf_le_left : U ⊓ D ≤ U)) (fun p hp ↦ ?_) _ _ h₁ ?_
  · by_cases h : p = z
    · exact Or.inl (h ▸ hzN₂)
    · exact Or.inr ⟨hp, hzD p h⟩
  · exact (section_eq_zero Q q hD (inf_le_right : U ⊓ D ≤ D) _).trans
      (section_eq_zero Q q hD (inf_le_right : U ⊓ D ≤ D) _).symm

/-- Under the same assumptions `Q` is flasque. -/
theorem isFlasque_of_canonicalSection [SmoothOfRelativeDimension d X.hom] [Epi q] (z : space X)
    {D : Opens (space X)} (hD : canonicalSection Q q D = 0) (hzD : ∀ p : space X, p ≠ z → p ∈ D)
    (hz : ∀ (V : X.left.Opens) (hzV : z ∈ analyticOpen X V) (u : Γ(X.left, V)),
      ComplexPoints.eval u z ((ComplexPoints.schemePoint_mem_iff z V).mp hzV) = 0 →
        regular X d u • canonicalSection Q q (analyticOpen X V) = 0) :
    TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf _).obj Q) where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro s
    obtain ⟨c, hc⟩ := exists_eq_constant_smul Q q z hD hzD hz V.unop s
    refine ⟨constant X d U.unop c • canonicalSection Q q U.unop, ?_⟩
    refine (res_smul Q i.unop.le _ _).trans ?_
    rw [map_constant, res_canonicalSection]
    exact hc.symm

/-! ### The pullback of the residue module -/

/-- The map sending regular functions to holomorphic functions, as a morphism of modules. -/
private noncomputable abbrev regularUnit :
    AffineModuleVanishing.unitModule X.left ⟶
      (pushforward X d).obj (SheafOfModules.unit (holomorphicRingSheaf X d)) :=
  SheafOfModules.unitToPushforwardObjUnit.{0} (F := Opens.map (pointMap X)) (ringMap X d)

/-- The morphism from the holomorphic structure sheaf to the pullback of a module given by a
morphism from the structure sheaf. -/
noncomputable def pullbackUnitMap {F : X.left.Modules}
    (s : AffineModuleVanishing.unitModule X.left ⟶ F) :
    SheafOfModules.unit (holomorphicRingSheaf X d) ⟶ (pullback X d).obj F :=
  (CoherentAnalyticHypercohomology.pullbackUnitIso X d).inv ≫ (pullback X d).map s

private theorem regularUnit_comp {F : X.left.Modules}
    (s : AffineModuleVanishing.unitModule X.left ⟶ F) :
    regularUnit ≫ (pushforward X d).map (pullbackUnitMap (d := d) s) =
      s ≫ (pullbackPushforwardAdjunction X d).unit.app F := by
  have h₁ : (pullbackPushforwardAdjunction X d).homEquiv _ _
      (CoherentAnalyticHypercohomology.pullbackUnitIso X d).hom = regularUnit :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit.{0, 0, 0, 0, 0}
      (F := Opens.map (pointMap X)) (ringMap X d)
  rw [← h₁, ← Adjunction.homEquiv_naturality_right, pullbackUnitMap, Iso.hom_inv_id_assoc,
    Adjunction.homEquiv_unit, Adjunction.unit_naturality]

/-- The value of the pulled back morphism on a regular function that the original morphism sends to
zero is zero. -/
private theorem regular_smul_eq_zero {F : X.left.Modules}
    (s : AffineModuleVanishing.unitModule X.left ⟶ F) {V : X.left.Opens} (r : Γ(X.left, V))
    (hr : s.val.app (op V) r = 0) :
    regular X d r • canonicalSection _ (pullbackUnitMap (d := d) s) (analyticOpen X V) = 0 := by
  rw [← app_eq_smul, regular_def]
  have h₁ := congr($(regularUnit_comp (d := d) s).val.app (op V) r)
  have h₂ : (s ≫ (pullbackPushforwardAdjunction X d).unit.app F).val.app (op V) r = 0 := by
    change ((pullbackPushforwardAdjunction X d).unit.app F).val.app (op V) (s.val.app (op V) r) = 0
    rw [hr]
    exact map_zero (((pullbackPushforwardAdjunction X d).unit.app F).val.app (op V)).hom
  exact h₁.trans h₂

/-- Complex points of a scheme locally of finite type with the same image are equal. -/
private theorem eq_of_schemePoint_eq [LocallyOfFiniteType X.hom] {p z : space X}
    (h : ComplexPoints.schemePoint p = ComplexPoints.schemePoint z) : p = z := by
  apply ComplexPoints.ext
  refine ext_of_apply_closedPoint_eq X.hom p.hom_comp z.hom_comp ?_
  have : Subsingleton (Spec (.of ℂ)) := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  have h₁ (p : space X) : p.hom (IsLocalRing.closedPoint ℂ) = ComplexPoints.schemePoint p :=
    congrArg p.hom (Subsingleton.elim _ _)
  rw [h₁, h₁, h]

section Residue

variable [SmoothOfRelativeDimension d X.hom] [LocallyOfFiniteType X.hom]
  {W : X.left.Opens} (hW : IsAffineOpen W) (p : Ideal Γ(X.left, W)) [hp : p.IsMaximal]

omit [SmoothOfRelativeDimension d X.hom] in
/-- The assumptions of `exists_eq_constant_smul` hold for the pullback of the residue module. -/
private theorem exists_point :
    ∃ (z : space X) (D : Opens (space X)),
      canonicalSection _ (pullbackUnitMap (d := d) (AffineResidueModule.residueMap hW p)) D = 0 ∧
      (∀ p : space X, p ≠ z → p ∈ D) ∧
      ∀ (V : X.left.Opens) (hzV : z ∈ analyticOpen X V) (u : Γ(X.left, V)),
        ComplexPoints.eval u z ((ComplexPoints.schemePoint_mem_iff z V).mp hzV) = 0 →
          regular X d u • canonicalSection _
            (pullbackUnitMap (d := d) (AffineResidueModule.residueMap hW p)) (analyticOpen X V) =
              0 := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have hx := AffineResidueModule.isClosed_closedPoint hW p
  let z : space X := ⟨pointOfClosedPoint X.hom _ hx, pointOfClosedPoint_comp X.hom _ hx⟩
  have hz : ComplexPoints.schemePoint (y := X.hom) z = AffineResidueModule.closedPoint hW p :=
    pointOfClosedPoint_apply X.hom _ hx _
  let D' : X.left.Opens := ⟨{AffineResidueModule.closedPoint hW p}ᶜ, hx.isOpen_compl⟩
  refine ⟨z, analyticOpen X D', ?_, fun y hy ↦ ?_, fun V hzV u hu ↦ ?_⟩
  · have h₁ := regular_smul_eq_zero (d := d) (AffineResidueModule.residueMap hW p)
      (V := D') (1 : Γ(X.left, D'))
      (AffineResidueModule.residueModule_section_eq_zero hW p (V := D') (fun h ↦ h rfl) _)
    have h₂ : regular X d (1 : Γ(X.left, D')) = 1 := by
      rw [regular_def]
      exact map_one (RegularFunctions.regularMap.app (op D')).hom
    rwa [h₂, one_smul] at h₁
  · intro h
    exact hy (eq_of_schemePoint_eq (h.trans hz.symm))
  · refine regular_smul_eq_zero (d := d) (AffineResidueModule.residueMap hW p) u
      (AffineResidueModule.residueMap_app_eq_zero hW p u fun h ↦ ?_)
    refine (eval_ne_zero_iff u z ((ComplexPoints.schemePoint_mem_iff z V).mp hzV)).2 ?_ hu
    refine (ComplexPoints.schemePoint_mem_iff z _).1 ?_
    rw [hz]
    exact h

omit [SmoothOfRelativeDimension d X.hom] in
private theorem epi_pullbackUnitMap :
    Epi (pullbackUnitMap (d := d) (AffineResidueModule.residueMap hW p)) := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have := AffineResidueModule.epi_residueMap hW p (AffineResidueModule.isClosed_closedPoint hW p)
  have h₁ : Epi ((pullback X d).map (AffineResidueModule.residueMap hW p)) := inferInstance
  unfold pullbackUnitMap
  exact epi_comp' (IsIso.epi_of_iso _) h₁

/-- The analytic pullback of the residue module of a closed point is flasque. -/
theorem isFlasque_pullback_residueModule :
    TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf _).obj
      ((pullback X d).obj (AffineResidueModule.residueModule hW p))) := by
  obtain ⟨z, D, hD, hzD, hz⟩ := exists_point (d := d) hW p
  have := epi_pullbackUnitMap (d := d) hW p
  exact isFlasque_of_canonicalSection _ _ z hD hzD hz

/-- Two morphisms from the structure sheaf are equal if they agree on the global section one. -/
private theorem unit_hom_ext {Y : TopCat.{0}} {R : TopCat.Sheaf RingCat.{0} Y}
    {M : SheafOfModules.{0} R} (f g : SheafOfModules.unit R ⟶ M)
    (h : f.val.app (op ⊤) (1 : R.obj.obj (op ⊤)) = g.val.app (op ⊤) (1 : R.obj.obj (op ⊤))) :
    f = g := by
  apply M.unitHomEquiv.injective
  refine Subtype.ext (funext fun V ↦ ?_)
  have h₁ (f : SheafOfModules.unit R ⟶ M) : f.val.app V (1 : R.obj.obj V) =
      M.val.map (homOfLE (le_top : V.unop ≤ ⊤)).op (f.val.app (op ⊤) (1 : R.obj.obj (op ⊤))) := by
    refine Eq.trans ?_ (PresheafOfModules.naturality_apply f.val
      (homOfLE (le_top : V.unop ≤ ⊤)).op (1 : R.obj.obj (op ⊤)))
    refine congrArg (f.val.app V) ?_
    exact (map_one (R.obj.map (homOfLE (le_top : V.unop ≤ ⊤)).op).hom).symm
  exact (h₁ f).trans ((congrArg _ h).trans (h₁ g).symm)

omit [SmoothOfRelativeDimension d X.hom] [LocallyOfFiniteType X.hom] in
private theorem pullbackUnitMap_regular {F : X.left.Modules}
    (s : AffineModuleVanishing.unitModule X.left ⟶ F) {V : X.left.Opens} (r : Γ(X.left, V)) :
    (pullbackUnitMap (d := d) s).val.app (op (analyticOpen X V)) (regular X d r) =
      ((pullbackPushforwardAdjunction X d).unit.app F).val.app (op V) (s.val.app (op V) r) := by
  rw [regular_def]
  exact congr($(regularUnit_comp (d := d) s).val.app (op V) r)

/-- Every morphism from the holomorphic structure sheaf to the analytic pullback of the residue
module of a closed point is the pullback of a morphism from the algebraic structure sheaf. -/
theorem exists_pullback_map_eq
    (g : (pullback X d).obj (AffineModuleVanishing.unitModule X.left) ⟶
      (pullback X d).obj (AffineResidueModule.residueModule hW p)) :
    ∃ s : AffineModuleVanishing.unitModule X.left ⟶ AffineResidueModule.residueModule hW p,
      (pullback X d).map s = g := by
  obtain ⟨z, D, hD, hzD, hz⟩ := exists_point (d := d) hW p
  have := epi_pullbackUnitMap (d := d) hW p
  let g' : SheafOfModules.unit (holomorphicRingSheaf X d) ⟶
      (pullback X d).obj (AffineResidueModule.residueModule hW p) :=
    (CoherentAnalyticHypercohomology.pullbackUnitIso X d).inv ≫ g
  obtain ⟨c, hc⟩ := exists_eq_constant_smul _ _ z hD hzD hz (analyticOpen X ⊤)
    (g'.val.app (op (analyticOpen X ⊤))
      (1 : (holomorphicRingSheaf X d).obj.obj (op (analyticOpen X ⊤))))
  let π := AffineResidueModule.residueMap hW p
  -- Multiply the canonical morphism by the constant `c`.
  let s : AffineModuleVanishing.unitModule X.left ⟶ AffineResidueModule.residueModule hW p :=
    (AffineResidueModule.residueModule hW p).unitHomEquiv.symm
      ⟨fun V ↦ π.val.app V (ComplexPoints.constHom (y := X.hom) V.unop c), fun {V V'} i ↦ by
        refine (PresheafOfModules.naturality_apply π.val i _).symm.trans ?_
        exact congrArg (π.val.app V') (ComplexPoints.map_constHom (y := X.hom) i.unop.le c)⟩
  have hs : s.val.app (op ⊤) (1 : Γ(X.left, ⊤)) =
      π.val.app (op ⊤) (ComplexPoints.constHom (y := X.hom) ⊤ c) :=
    congrArg (fun t ↦ t.val (op ⊤))
      ((AffineResidueModule.residueModule hW p).unitHomEquiv.apply_symm_apply
        ⟨fun V ↦ π.val.app V (ComplexPoints.constHom (y := X.hom) V.unop c), _⟩)
  refine ⟨s, ?_⟩
  have h₁ : pullbackUnitMap (d := d) s = g' := by
    refine unit_hom_ext _ _ (Eq.trans ?_ hc.symm)
    have h₂ : regular X d (1 : Γ(X.left, ⊤)) = 1 := by
      rw [regular_def]
      exact map_one (RegularFunctions.regularMap.app (op ⊤)).hom
    have h₃ : regular X d (ComplexPoints.constHom (y := X.hom) ⊤ c) =
        constant X d (analyticOpen X ⊤) c :=
      ext_of_valueAt X d _ _ _ fun z hz ↦ by
        rw [valueAt_regular, valueAt_constant]
        exact ComplexPoints.eval_constHom c z _
    have h₄ := pullbackUnitMap_regular (d := d) s (1 : Γ(X.left, ⊤))
    rw [hs, ← pullbackUnitMap_regular (d := d) π, h₂, h₃] at h₄
    exact h₄.trans (app_eq_smul _ _ _ _)
  exact (cancel_epi _).1 h₁

end Residue

end MathlibExt.AlgebraicGeometry.AnalyticResidueModule
