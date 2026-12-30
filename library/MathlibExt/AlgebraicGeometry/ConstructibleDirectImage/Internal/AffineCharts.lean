/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal.AlgebraPoints
public import MathlibExt.AlgebraicGeometry.PerverseSheaves
import MathlibExt.AlgebraicGeometry.ComplexAnalytificationProper
import MathlibExt.AlgebraicGeometry.ComplexPointUltralimits
import MathlibExt.AlgebraicGeometry.SmoothAffineAnalyticRealization

/-!
# Affine charts of the space of complex points

Let `X` be a scheme over `ℂ` and `U` an affine open of `X`. The complex points of `X` in `U`
(`opensPts U`) are the complex points of the algebra of functions on `U` (`affineChart`), and this
is compatible with morphisms of schemes (`affineChart_map`). The cells of the chart are described
by the scheme points underlying the complex points (`exists_cell_subset`,
`affineChart_mem_cell`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Topology Set
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open WantedExt.AlgebraicGeometry.AffineAnalyticCartanBWanted

namespace MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal

variable {X Y : ComplexScheme}

/-- The functions on an open subset of a scheme over `ℂ` form an algebra over `ℂ`. -/
abbrev sectionAlgebra (X : ComplexScheme) (U : X.left.Opens) : Algebra ℂ Γ(X.left, U) :=
  (ComplexPoints.constHom (y := X.hom) U).toAlgebra

attribute [local instance] sectionAlgebra

/-- The complex points of an open subset. -/
def opensPts (U : X.left.Opens) : Set (space X) := {p : ComplexPoints X.hom | p.Mem U}

/-- The complex points of an open subset form an open set. -/
theorem isOpen_opensPts (U : X.left.Opens) : IsOpen (opensPts U) :=
  ComplexPoints.isOpen_setOf_mem U

/-- A complex point belongs to `opensPts U` if and only if its scheme point belongs to `U`. -/
theorem mem_opensPts {U : X.left.Opens} {p : ComplexPoints X.hom} :
    p ∈ opensPts U ↔ p.schemePoint ∈ U := (p.schemePoint_mem_iff U).symm

/- Evaluation of the functions on an open subset at one of its complex points. -/
private def evPt {U : X.left.Opens} (p : opensPts U) : ComplexPts Γ(X.left, U) :=
  ⟨⟨ComplexPoints.evalHom p.1 p.2, fun r ↦ ComplexPoints.eval_constHom r p.1 p.2⟩⟩

/-- The chart of the space of complex points defined by an affine open. -/
@[no_expose] def affineChart {U : X.left.Opens} (hU : IsAffineOpen U) :
    opensPts U ≃ₜ ComplexPts Γ(X.left, U) where
  toFun := evPt
  invFun x := ⟨ofCharacter hU (x.ev : Γ(X.left, U) →+* ℂ) x.ev.commutes,
    ofCharacter_mem hU _ x.ev.commutes⟩
  left_inv p := by
    apply Subtype.ext
    apply ComplexPoints.ext
    let c : Γ(X.left, U) →+* ℂ := ((evPt p).ev : Γ(X.left, U) →+* ℂ)
    have hc : ∀ r, c (ComplexPoints.constHom (y := X.hom) U r) = r := (evPt p).ev.commutes
    let q : ComplexPoints X.hom := p.1
    have hq : q.Mem U := p.2
    rw [← ComplexPoints.specMap_evaluation hU (R := CommRingCat.of ℂ) q.hom hq.ge,
      ← ComplexPoints.specMap_evaluation hU (R := CommRingCat.of ℂ) (ofCharacter hU c hc).hom
        (ofCharacter_mem hU c hc).ge]
    congr 2
    ext g
    exact ofCharacter_eval hU c hc g
  right_inv x := ComplexPts.ext' fun g ↦ ofCharacter_eval hU _ x.ev.commutes g
  continuous_toFun := ComplexPts.continuous_iff.mpr fun g ↦ ComplexPoints.continuous_eval U g
  continuous_invFun := by
    refine Continuous.subtype_mk (continuousOfEval hU _
      (fun x ↦ ofCharacter_mem hU _ x.ev.commutes) fun g ↦ ?_) _
    have : (fun x : ComplexPts Γ(X.left, U) ↦ ComplexPoints.eval g
        (ofCharacter hU (x.ev : Γ(X.left, U) →+* ℂ) x.ev.commutes)
        (ofCharacter_mem hU _ x.ev.commutes)) = fun x ↦ x.ev g :=
      funext fun x ↦ ofCharacter_eval hU _ x.ev.commutes g
    rw [this]
    exact ComplexPts.continuous_ev g

/-- The algebra homomorphism on functions defined by a morphism over `ℂ`. -/
def appLEAlgHom (f : X ⟶ Y) (V : Y.left.Opens) (U : X.left.Opens) (h : U ≤ f.left ⁻¹ᵁ V) :
    Γ(Y.left, V) →ₐ[ℂ] Γ(X.left, U) where
  toRingHom := (f.left.appLE V U h).hom
  commutes' c := by
    change (f.left.appLE V U h).hom (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ Y.hom.appLE ⊤ V _).hom c) =
      ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appLE ⊤ U _).hom c
    rw [← CommRingCat.comp_apply, Category.assoc, Scheme.Hom.appLE_comp_appLE]
    congr 3
    simp only [Over.w]

/-- The value at `p` of the pullback of a function `g` along `f` is the value of `g` at `f(p)`. -/
private theorem eval_appLE (f : X ⟶ Y) (V : Y.left.Opens) (U : X.left.Opens) (h : U ≤ f.left ⁻¹ᵁ V)
    (g : Γ(Y.left, V)) (p : ComplexPoints X.hom) (hp : p.Mem U)
    (hp' : (ComplexPoints.map f.left f.w p).Mem V) :
    ComplexPoints.eval (f.left.appLE V U h g) p hp =
      ComplexPoints.eval g (ComplexPoints.map f.left f.w p) hp' := by
  rw [ComplexPoints.eval_map_point f.left f.w g p hp', ← ComplexPoints.eval_map h _ p hp]
  rfl

/-- In affine charts, the map on complex points is induced by the pullback of functions. -/
theorem affineChart_map (f : X ⟶ Y) {V : Y.left.Opens} {U : X.left.Opens}
    (hV : IsAffineOpen V) (hU : IsAffineOpen U) (h : U ≤ f.left ⁻¹ᵁ V) (p : opensPts U)
    (hp : spaceMap f p.1 ∈ opensPts V) :
    affineChart hV ⟨spaceMap f p.1, hp⟩ = ComplexPts.comap (appLEAlgHom f V U h)
      (affineChart hU p) :=
  ComplexPts.ext' fun g ↦ (eval_appLE f V U h g p.1 p.2 hp).symm

/- The prime of the scheme point underlying a complex point consists of the functions vanishing
at it. -/
private theorem mem_primeIdealOf_iff {U : X.left.Opens} (hU : IsAffineOpen U)
    {p : ComplexPoints X.hom} (hp : p.Mem U) (f : Γ(X.left, U)) :
    f ∈ (hU.primeIdealOf ⟨p.schemePoint, (p.schemePoint_mem_iff U).mpr hp⟩).asIdeal ↔
      ComplexPoints.eval f p hp = 0 := by
  have h1 := hU.mem_basicOpen_iff_notMem_primeIdealOf
    ⟨p.schemePoint, (p.schemePoint_mem_iff U).mpr hp⟩ f
  have h2 := (p.schemePoint_mem_iff (X.left.basicOpen f)).trans
    (ComplexPoints.mem_basicOpen_iff f hp)
  exact not_iff_not.mp (h1.symm.trans h2)

/-- Every point of an affine open lying in a locally closed subset has a cell whose complex points
lie over that subset. -/
theorem exists_cell_subset {U : X.left.Opens} (hU : IsAffineOpen U) (ξ : U) {T : Set X.left}
    (hT : IsLocallyClosed T) (hξ : ξ.1 ∈ T) :
    ∃ g ∉ (hU.primeIdealOf ξ).asIdeal, ∀ p : opensPts U,
      affineChart hU p ∈ ComplexPts.cell (hU.primeIdealOf ξ).asIdeal g →
        ComplexPoints.schemePoint (y := X.hom) p.1 ∈ T := by
  obtain ⟨O, C, hO, hC, rfl⟩ := hT
  obtain ⟨g, hgO, hg⟩ := hU.exists_basicOpen_le (V := ⟨O, hO⟩) ⟨ξ.1, hξ.1⟩ ξ.2
  refine ⟨g, (hU.mem_basicOpen_iff_notMem_primeIdealOf ξ g).mp hg, fun p hp ↦ ⟨?_, ?_⟩⟩
  · exact hgO ((ComplexPoints.schemePoint_mem_iff (y := X.hom) p.1 _).mpr
      ((ComplexPoints.mem_basicOpen_iff (y := X.hom) g p.2).mpr hp.2))
  · let q := hU.primeIdealOf ⟨ComplexPoints.schemePoint (y := X.hom) p.1,
      (ComplexPoints.schemePoint_mem_iff (y := X.hom) p.1 U).mpr p.2⟩
    have hle : hU.primeIdealOf ξ ≤ q := fun f hf ↦
      (mem_primeIdealOf_iff hU (p := p.1) p.2 f).mpr (hp.1 f hf)
    have hsp := ((PrimeSpectrum.le_iff_specializes _ _).mp hle).map hU.fromSpec.continuous
    rw [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf] at hsp
    exact hsp.mem_closed hC hξ.2

/-- The complex points over the closure of a point of an affine open and over a basic open lie in
the corresponding cell. -/
theorem affineChart_mem_cell {U : X.left.Opens} (hU : IsAffineOpen U) (ξ : U)
    (g : Γ(X.left, U)) (p : opensPts U) (h : ξ.1 ⤳ ComplexPoints.schemePoint (y := X.hom) p.1)
    (hg : ComplexPoints.schemePoint (y := X.hom) p.1 ∈ X.left.basicOpen g) :
    affineChart hU p ∈ ComplexPts.cell (hU.primeIdealOf ξ).asIdeal g := by
  refine ⟨fun f hf ↦ ?_, ?_⟩
  · by_contra h0
    have h1 : ComplexPoints.schemePoint (y := X.hom) p.1 ∈ X.left.basicOpen f :=
      (ComplexPoints.schemePoint_mem_iff (y := X.hom) p.1 _).mpr
        ((ComplexPoints.mem_basicOpen_iff (y := X.hom) f p.2).mpr h0)
    exact (hU.mem_basicOpen_iff_notMem_primeIdealOf ξ f).mp
      (h.mem_open (X.left.basicOpen f).2 h1) hf
  · exact (ComplexPoints.mem_basicOpen_iff (y := X.hom) g p.2).mp
      ((ComplexPoints.schemePoint_mem_iff (y := X.hom) p.1 _).mp hg)

/-- Intersections of affine opens in a separated scheme over `ℂ` are affine. -/
theorem isAffineOpen_inf (X : ComplexScheme) [IsSeparated X.hom] {U V : X.left.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) : IsAffineOpen (U ⊓ V) :=
  isAffineHom_diagonal_iff.mp (inferInstance : IsAffineHom (pullback.diagonal X.hom)) ⊤
    (isAffineOpen_top _) U (by simp) V (by simp) hU hV

/-- A complex point of two open subsets is a complex point of their intersection. -/
theorem mem_inf {U V : X.left.Opens} {p : ComplexPoints X.hom} (hU : p.Mem U)
    (hV : p.Mem V) : p.Mem (U ⊓ V) :=
  (p.schemePoint_mem_iff _).mp ⟨(p.schemePoint_mem_iff U).mpr hU, (p.schemePoint_mem_iff V).mpr hV⟩

/-- The functions on an affine open of a scheme locally of finite type over `ℂ` are a finitely
generated algebra. -/
theorem finiteType_sections (X : ComplexScheme) [LocallyOfFiniteType X.hom]
    {U : X.left.Opens} (hU : IsAffineOpen U) : Algebra.FiniteType ℂ Γ(X.left, U) := by
  have h : (X.hom.appLE ⊤ U (by simp)).hom.FiniteType :=
    LocallyOfFiniteType.finiteType_appLE X.hom (isAffineOpen_top _) hU _
  have h' : ((Scheme.ΓSpecIso (.of ℂ)).inv).hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv).2
  exact h.comp h'

end MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal
