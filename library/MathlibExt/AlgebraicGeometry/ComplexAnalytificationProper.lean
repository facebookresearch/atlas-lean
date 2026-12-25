/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Topology.Maps.Proper.Basic
public import MathlibExt.AlgebraicGeometry.ComplexAnalytification

import Mathlib.Analysis.Complex.Basic
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.Order.Filter.FilterProduct
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Topology.Ultrafilter

/-!
# Separated schemes and proper morphisms on complex points

Let `y : Y ⟶ Spec ℂ` be a scheme over `ℂ` and let `ComplexPoints y` carry the analytic topology.

## Main definitions

* `ComplexPoints.evalExtend V g`: the values of a regular function `g` on an open set `V`, extended
  by zero to all complex points.

## Main results

* `ComplexPoints.t2Space`: the complex points of a separated scheme over `ℂ` form a Hausdorff space.
* `ComplexPoints.isProperMap_map`: a proper morphism of schemes over `ℂ` induces a proper map on
  complex points.
* `ComplexPoints.isCompact_inter_setOf_mem`: the complex points of an affine open set that lie in a
  given closed set form a compact set if every regular function on the affine open set is bounded
  on them.
* `ComplexPoints.eq_of_forall_eval_eq` and `ComplexPoints.schemePoint_injective`: a complex point of
  an affine open set is determined by the values of the regular functions, and every complex point
  is determined by its underlying point of the scheme.
-/

public noncomputable section

open CategoryTheory Filter Topology TopologicalSpace
open _root_.AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.ComplexAnalytification

-- Limits along an ultrafilter `𝒰` are taken in a valuation ring: the germs along `𝒰` that have a
-- limit form a valuation ring of the ultraproduct of copies of `ℂ`, and taking the limit is a
-- local homomorphism from it to `ℂ`. An ultrafilter on the complex points of an affine open set is
-- a point of the scheme with values in the ultraproduct, and the ultrafilter converges when that
-- point extends to the valuation ring. The valuative criteria for separated and for proper
-- morphisms then give the uniqueness and the existence of limits.

section RingValuedPoints

variable {Y : Scheme.{0}} {R S : Type} [CommRing R] [CommRing S]

/-- The value of a regular function on `V` at an `R`-valued point of `V`. -/
private def value (t : Spec (.of R) ⟶ Y) (V : Y.Opens) (h : t ⁻¹ᵁ V = ⊤) : Γ(Y, V) →+* R :=
  (t.appLE V ⊤ h.ge ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

private theorem value_congr {t t' : Spec (.of R) ⟶ Y} (ht : t = t') {V : Y.Opens}
    (h : t ⁻¹ᵁ V = ⊤) (h' : t' ⁻¹ᵁ V = ⊤) : value t V h = value t' V h' := by
  subst ht
  rfl

private theorem preimage_map_comp (φ : R →+* S) {t : Spec (.of R) ⟶ Y} {V : Y.Opens}
    (h : t ⁻¹ᵁ V = ⊤) : (Spec.map (CommRingCat.ofHom φ) ≫ t) ⁻¹ᵁ V = ⊤ := by
  rw [Scheme.Hom.comp_preimage, h]
  rfl

private theorem value_map_comp (φ : R →+* S) (t : Spec (.of R) ⟶ Y) {V : Y.Opens}
    (h : t ⁻¹ᵁ V = ⊤) (h' : (Spec.map (CommRingCat.ofHom φ) ≫ t) ⁻¹ᵁ V = ⊤) (g : Γ(Y, V)) :
    value (Spec.map (CommRingCat.ofHom φ) ≫ t) V h' g = φ (value t V h g) := by
  have h₁ := Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom φ)) t V ⊤ ⊤ h.ge le_top
  have h₂ : (Spec.map (CommRingCat.ofHom φ)).appLE ⊤ ⊤ le_top ≫ (Scheme.ΓSpecIso (.of S)).hom =
      (Scheme.ΓSpecIso (.of R)).hom ≫ CommRingCat.ofHom φ := by
    rw [← Scheme.ΓSpecIso_naturality]
    exact congrArg (· ≫ _) (Scheme.Hom.appLE_eq_app _)
  change ((Spec.map (CommRingCat.ofHom φ) ≫ t).appLE V ⊤ _ ≫ (Scheme.ΓSpecIso (.of S)).hom).hom g =
    ((t.appLE V ⊤ h.ge ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ CommRingCat.ofHom φ).hom g
  rw [← h₁, Category.assoc, h₂, Category.assoc]

private theorem value_res (t : Spec (.of R) ⟶ Y) {V W : Y.Opens} (i : W ≤ V)
    (hV : t ⁻¹ᵁ V = ⊤) (hW : t ⁻¹ᵁ W = ⊤) (g : Γ(Y, V)) :
    value t W hW (Y.presheaf.map (homOfLE i).op g) = value t V hV g := by
  simp only [value]
  rw [← Scheme.Hom.map_appLE t (U := W) (U' := V) (V := ⊤) hW.ge (homOfLE i).op]
  rfl

private theorem map_value_fromSpec (t : Spec (.of R) ⟶ Y) {U : Y.Opens} (hU : IsAffineOpen U)
    (h : t ⁻¹ᵁ U = ⊤) : Spec.map (CommRingCat.ofHom (value t U h)) ≫ hU.fromSpec = t := by
  have h₁ := hU.SpecMap_appLE_fromSpec t (isAffineOpen_top _) h.ge
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h₁
  change Spec.map (t.appLE U ⊤ h.ge ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ hU.fromSpec = t
  rw [Spec.map_comp, Category.assoc, h₁, ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id,
    Category.id_comp]

private theorem preimage_map_fromSpec {U : Y.Opens} (hU : IsAffineOpen U) (φ : Γ(Y, U) →+* R) :
    (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) ⁻¹ᵁ U = ⊤ := by
  rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self]
  rfl

private theorem value_map_fromSpec {U : Y.Opens} (hU : IsAffineOpen U) (φ : Γ(Y, U) →+* R)
    (h : (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) ⁻¹ᵁ U = ⊤) :
    value (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) U h = φ := by
  have h' := map_value_fromSpec _ hU h
  rw [cancel_mono] at h'
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h')

end RingValuedPoints

section LimitRing

variable {α : Type} (𝒰 : Ultrafilter α)

private theorem exists_tendsto_of_norm_le {f : α → ℂ} {C : ℝ} (h : ∀ᶠ a in 𝒰, ‖f a‖ ≤ C) :
    ∃ c, Tendsto f 𝒰 (𝓝 c) := by
  obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds (𝒰.map f)
    (le_principal_iff.mpr (h.mono fun a ha ↦ by simpa using ha))
  exact ⟨c, hc⟩

/-- The germs along an ultrafilter of the complex functions that have a limit form a valuation
ring of the ultraproduct of copies of `ℂ`. -/
private def limitRing : ValuationSubring (Germ (𝒰 : Filter α) ℂ) where
  carrier := {x | ∃ c : ℂ, x.Tendsto (𝓝 c)}
  mul_mem' := by
    rintro x x' ⟨a, ha⟩ ⟨b, hb⟩
    induction x, x' using Germ.inductionOn₂
    exact ⟨a * b, Filter.Tendsto.mul ha hb⟩
  one_mem' := ⟨1, tendsto_const_nhds⟩
  add_mem' := by
    rintro x x' ⟨a, ha⟩ ⟨b, hb⟩
    induction x, x' using Germ.inductionOn₂
    exact ⟨a + b, Filter.Tendsto.add ha hb⟩
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  neg_mem' := by
    rintro x ⟨a, ha⟩
    induction x using Germ.inductionOn
    exact ⟨-a, Filter.Tendsto.neg ha⟩
  mem_or_inv_mem' := by
    intro x
    induction x using Germ.inductionOn with
    | _ f =>
    rcases Ultrafilter.eventually_or.mp (Eventually.of_forall fun a ↦ le_total ‖f a‖ 1) with h | h
    · exact Or.inl (exists_tendsto_of_norm_le 𝒰 h)
    · refine Or.inr (exists_tendsto_of_norm_le 𝒰 (f := fun a ↦ (f a)⁻¹) (C := 1) ?_)
      exact h.mono fun a ha ↦ by rw [norm_inv]; exact inv_le_one_of_one_le₀ ha

private theorem germ_tendsto_unique {x : Germ (𝒰 : Filter α) ℂ} {a b : ℂ}
    (ha : x.Tendsto (𝓝 a)) (hb : x.Tendsto (𝓝 b)) : a = b := by
  induction x using Germ.inductionOn
  exact tendsto_nhds_unique ha hb

/-- The limit of a germ in the limit ring. -/
private def limitHom : limitRing 𝒰 →+* ℂ where
  toFun x := x.2.choose
  map_one' := germ_tendsto_unique 𝒰 (Exists.choose_spec (1 : limitRing 𝒰).2) tendsto_const_nhds
  map_zero' := germ_tendsto_unique 𝒰 (Exists.choose_spec (0 : limitRing 𝒰).2) tendsto_const_nhds
  map_mul' x x' := by
    refine germ_tendsto_unique 𝒰 (Exists.choose_spec (x * x').2) ?_
    have ha := x.2.choose_spec
    have hb := x'.2.choose_spec
    generalize x.2.choose = a at ha ⊢
    generalize x'.2.choose = b at hb ⊢
    obtain ⟨x, hx⟩ := x
    obtain ⟨x', hx'⟩ := x'
    induction x, x' using Germ.inductionOn₂
    exact Filter.Tendsto.mul ha hb
  map_add' x x' := by
    refine germ_tendsto_unique 𝒰 (Exists.choose_spec (x + x').2) ?_
    have ha := x.2.choose_spec
    have hb := x'.2.choose_spec
    generalize x.2.choose = a at ha ⊢
    generalize x'.2.choose = b at hb ⊢
    obtain ⟨x, hx⟩ := x
    obtain ⟨x', hx'⟩ := x'
    induction x, x' using Germ.inductionOn₂
    exact Filter.Tendsto.add ha hb

private theorem tendsto_limitHom (x : limitRing 𝒰) :
    (x : Germ (𝒰 : Filter α) ℂ).Tendsto (𝓝 (limitHom 𝒰 x)) :=
  x.2.choose_spec

private theorem limitHom_eq {x : limitRing 𝒰} {c : ℂ}
    (h : (x : Germ (𝒰 : Filter α) ℂ).Tendsto (𝓝 c)) : limitHom 𝒰 x = c :=
  germ_tendsto_unique 𝒰 (tendsto_limitHom 𝒰 x) h

private theorem limitHom_isLocalHom : IsLocalHom (limitHom 𝒰) :=
  IsLocalHom.of_surjective _ fun c ↦
    ⟨⟨((fun _ ↦ c : α → ℂ) : Germ (𝒰 : Filter α) ℂ), c, tendsto_const_nhds⟩,
      limitHom_eq 𝒰 tendsto_const_nhds⟩

end LimitRing

namespace ComplexPoints

variable {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)}

open Classical in
/-- Let `g` be a regular function on an open set `V` of a scheme over `ℂ`, and `p` a complex point
of the scheme. `evalExtend V g p` is the value of `g` at `p` if `p` is a point of `V`, and `0`
otherwise. -/
def evalExtend (V : Y.Opens) (g : Γ(Y, V)) (p : ComplexPoints y) : ℂ :=
  if h : p.Mem V then eval g p h else 0

theorem evalExtend_of_mem {V : Y.Opens} (g : Γ(Y, V)) {p : ComplexPoints y} (h : p.Mem V) :
    evalExtend V g p = eval g p h :=
  dite_eq_left h

theorem evalExtend_of_notMem {V : Y.Opens} (g : Γ(Y, V)) {p : ComplexPoints y} (h : ¬ p.Mem V) :
    evalExtend V g p = 0 :=
  dite_eq_right h

/-- The extension by zero of a regular function on an open set `V` of a scheme over `ℂ` is
continuous on the set of complex points of `V`, in the analytic topology. -/
theorem continuousOn_evalExtend (V : Y.Opens) (g : Γ(Y, V)) :
    ContinuousOn (evalExtend (y := y) V g) {p | p.Mem V} := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_eval V g).congr fun p ↦ (evalExtend_of_mem g p.2).symm

/-- Let `g` be a regular function on an open set `U` of a scheme over `ℂ` and `p` a complex point of
`U`. Then `p` lies in the basic open set of `g` if and only if the value of `g` at `p` is
nonzero. -/
theorem mem_basicOpen_iff {U : Y.Opens} (g : Γ(Y, U)) {p : ComplexPoints y}
    (hp : p.Mem U) : p.Mem (Y.basicOpen g) ↔ eval g p hp ≠ 0 := by
  have h₁ : p.hom ⁻¹ᵁ Y.basicOpen g = (Spec (.of ℂ)).basicOpen (p.hom.appLE U ⊤ hp.ge g) := by
    rw [Scheme.basicOpen_appLE, top_inf_eq]
  change p.hom ⁻¹ᵁ Y.basicOpen g = ⊤ ↔ _
  rw [h₁]
  constructor
  · intro h h0
    have h₂ : p.hom.appLE U ⊤ hp.ge g = 0 := by
      apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).hom).1
      rw [map_zero]
      exact h0
    rw [h₂, Scheme.basicOpen_zero] at h
    have : IsLocalRing.closedPoint ℂ ∈ (⊥ : (Spec (.of ℂ)).Opens) := by rw [h]; trivial
    exact this
  · intro h
    refine Scheme.basicOpen_of_isUnit _ ?_
    have h₂ := (isUnit_iff_ne_zero.mpr h).map (Scheme.ΓSpecIso (.of ℂ)).inv.hom
    simpa [eval] using h₂

end ComplexPoints

section UltraPoint

open ComplexPoints

variable {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)} (𝒰 : Ultrafilter (ComplexPoints y))

/-- The germ along `𝒰` of the evaluations of regular functions on an open set containing
`𝒰`-almost every point. -/
private def germHom (V : Y.Opens) (hV : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem V) :
    Γ(Y, V) →+* Germ (𝒰 : Filter (ComplexPoints y)) ℂ where
  toFun g := (evalExtend V g : ComplexPoints y → ℂ)
  map_one' := Germ.coe_eq.mpr (hV.mono fun p hp ↦ by
    simp only [evalExtend_of_mem _ hp, eval_one])
  map_zero' := Germ.coe_eq.mpr (hV.mono fun p hp ↦ by
    simp only [evalExtend_of_mem _ hp, eval_zero])
  map_mul' g h := Germ.coe_eq.mpr (hV.mono fun p hp ↦ by
    simp only [evalExtend_of_mem _ hp, eval_mul])
  map_add' g h := Germ.coe_eq.mpr (hV.mono fun p hp ↦ by
    simp only [evalExtend_of_mem _ hp, eval_add])

private theorem germHom_res {V W : Y.Opens} (i : W ≤ V)
    (hV : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem V)
    (hW : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem W) (g : Γ(Y, V)) :
    germHom 𝒰 W hW (Y.presheaf.map (homOfLE i).op g) = germHom 𝒰 V hV g :=
  Germ.coe_eq.mpr (hW.mono fun p hp ↦ by
    rw [evalExtend_of_mem _ hp, evalExtend_of_mem _ (hp.mono i), eval_map])

/-- The point of `Y` with values in the ultraproduct of copies of `ℂ` given by an ultrafilter on
the complex points of an affine open subset. -/
private def ultraPoint {U : Y.Opens} (hU : IsAffineOpen U)
    (h : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem U) :
    Spec (.of (Germ (𝒰 : Filter (ComplexPoints y)) ℂ)) ⟶ Y :=
  Spec.map (CommRingCat.ofHom (germHom 𝒰 U h)) ≫ hU.fromSpec

private theorem ultraPoint_eq {U W : Y.Opens} (hU : IsAffineOpen U) (hW : IsAffineOpen W)
    (i : W ≤ U) (hU' : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem U)
    (hW' : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem W) :
    ultraPoint 𝒰 hU hU' = ultraPoint 𝒰 hW hW' := by
  have h : CommRingCat.ofHom (germHom 𝒰 U hU') =
      Y.presheaf.map (homOfLE i).op ≫ CommRingCat.ofHom (germHom 𝒰 W hW') := by
    ext g
    exact (germHom_res 𝒰 i hU' hW' g).symm
  rw [ultraPoint, h, Spec.map_comp, Category.assoc, hU.map_fromSpec hW, ultraPoint]

/-- Every open set containing the ultraproduct point contains almost every complex point, and the
values of regular functions at the ultraproduct point are the germs of their values. -/
private theorem ultraPoint_spec {U : Y.Opens} (hU : IsAffineOpen U)
    (h : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem U) {V : Y.Opens}
    (hV : ultraPoint 𝒰 hU h ⁻¹ᵁ V = ⊤) :
    ∃ hV' : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem V,
      value (ultraPoint 𝒰 hU h) V hV = germHom 𝒰 V hV' := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = ultraPoint 𝒰 hU h := ⟨_, rfl⟩
  rw [← hξ] at hV
  have hξU : ξ ⁻¹ᵁ U = ⊤ := by rw [hξ]; exact preimage_map_fromSpec hU _
  have hval : value ξ U hξU = germHom 𝒰 U h := by
    subst hξ
    exact value_map_fromSpec hU _ _
  let x₀ : Spec (.of (Germ (𝒰 : Filter (ComplexPoints y)) ℂ)) := IsLocalRing.closedPoint _
  have hx₀ {V : Y.Opens} : ξ ⁻¹ᵁ V = ⊤ ↔ ξ x₀ ∈ V :=
    (IsLocalRing.closedPoint_mem_iff (ξ ⁻¹ᵁ V)).symm
  obtain ⟨f, hfV, hxf⟩ := hU.exists_basicOpen_le ⟨ξ x₀, hx₀.mp hV⟩ (hx₀.mp hξU)
  have hD : ξ ⁻¹ᵁ Y.basicOpen f = ⊤ := hx₀.mpr hxf
  have hf0 : germHom 𝒰 U h f ≠ 0 := by
    have hunit : IsUnit (value ξ (Y.basicOpen f) hD
        (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op f)) :=
      (RingedSpace.isUnit_res_basicOpen _ f).map _
    rw [value_res (hV := hξU), hval] at hunit
    exact hunit.ne_zero
  have hf𝒰 : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem (Y.basicOpen f) := by
    have hne : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), evalExtend U f p ≠ 0 := by
      rw [ne_eq, ← Germ.coe_zero] at hf0
      exact Ultrafilter.eventually_not.mpr fun h0 ↦ hf0 (Germ.coe_eq.mpr h0)
    filter_upwards [hne, h] with p hp hpU
    rw [evalExtend_of_mem _ hpU] at hp
    exact (mem_basicOpen_iff f hpU).mpr hp
  have hV𝒰 : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem V := hf𝒰.mono fun p hp ↦ hp.mono hfV
  refine ⟨hV𝒰, ?_⟩
  ext g
  -- a function on `V` is, near the point, a fraction of functions on `U`
  have := hU.isLocalization_basicOpen f
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj f (Y.presheaf.map (homOfLE hfV).op g)
  have ha' : Y.presheaf.map (homOfLE hfV).op g *
      Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op f ^ n =
        Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op a := ha
  have h₁ := congrArg (value ξ (Y.basicOpen f) hD) ha'
  have h₂ := congrArg (germHom 𝒰 (Y.basicOpen f) hf𝒰) ha'
  rw [map_mul, map_pow, value_res (hV := hV), value_res (hV := hξU), value_res (hV := hξU),
    hval] at h₁
  rw [map_mul, map_pow, germHom_res (hV := hV𝒰), germHom_res (hV := h),
    germHom_res (hV := h)] at h₂
  subst hξ
  exact mul_right_cancel₀ (pow_ne_zero n hf0) (h₁.trans h₂.symm)

/-- If the ultraproduct point extends to the limit ring, then the ultrafilter converges to the
complex point obtained by taking limits. -/
private theorem le_nhds_of_extension {U : Y.Opens} (hU : IsAffineOpen U)
    (h : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem U)
    (l : Spec (.of (limitRing 𝒰)) ⟶ Y)
    (hl : Spec.map (CommRingCat.ofHom (limitRing 𝒰).subtype) ≫ l = ultraPoint 𝒰 hU h)
    (x : ComplexPoints y) (hx : Spec.map (CommRingCat.ofHom (limitHom 𝒰)) ≫ l = x.hom) :
    (𝒰 : Filter (ComplexPoints y)) ≤ 𝓝 x := by
  have hloc := limitHom_isLocalHom 𝒰
  rw [nhds_generateFrom]
  refine le_iInf₂ fun s hs ↦ ?_
  obtain ⟨hxs, V, g, O, hO, rfl⟩ := hs
  obtain ⟨hxV, hgx⟩ := hxs
  -- the extension lies in `V`, since its closed point does
  have hlV : l ⁻¹ᵁ V = ⊤ := by
    have hmem : IsLocalRing.closedPoint ℂ ∈
        (Spec.map (CommRingCat.ofHom (limitHom 𝒰)) ≫ l) ⁻¹ᵁ V := by
      have hxV' : x.hom ⁻¹ᵁ V = ⊤ := hxV
      rw [hx, hxV']
      trivial
    refine (IsLocalRing.closedPoint_mem_iff (l ⁻¹ᵁ V)).mp ?_
    rw [← IsLocalRing.comap_closedPoint (limitHom 𝒰)]
    exact hmem
  have hξV : ultraPoint 𝒰 hU h ⁻¹ᵁ V = ⊤ := by
    rw [← hl]
    exact preimage_map_comp _ hlV
  obtain ⟨hV𝒰, hval⟩ := ultraPoint_spec 𝒰 hU h hξV
  have h₁ : germHom 𝒰 V hV𝒰 g = (value l V hlV g : Germ (𝒰 : Filter (ComplexPoints y)) ℂ) := by
    rw [← hval, value_congr hl.symm hξV (preimage_map_comp _ hlV), value_map_comp _ _ hlV]
    rfl
  have h₂ : eval g x hxV = limitHom 𝒰 (value l V hlV g) := by
    rw [← value_map_comp _ _ hlV (preimage_map_comp _ hlV),
      value_congr hx (preimage_map_comp _ hlV) hxV]
    rfl
  have h₃ : Tendsto (evalExtend (y := y) V g) 𝒰 (𝓝 (eval g x hxV)) := by
    have := tendsto_limitHom 𝒰 (value l V hlV g)
    rwa [← h₁, ← h₂] at this
  rw [le_principal_iff]
  filter_upwards [h₃ (hO.mem_nhds hgx), hV𝒰] with p hp hpV
  rw [Set.mem_preimage, evalExtend_of_mem _ hpV] at hp
  exact ⟨hpV, hp⟩

/-- If the values of the regular functions on an affine open set converge along the ultrafilter,
the ultraproduct point extends to the limit ring, and its reduction is the limit. -/
private theorem exists_extension {U : Y.Opens} (hU : IsAffineOpen U)
    (h : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem U) (φ : Γ(Y, U) →+* ℂ)
    (hφ : ∀ g, Tendsto (evalExtend (y := y) U g) 𝒰 (𝓝 (φ g))) :
    ∃ l : Spec (.of (limitRing 𝒰)) ⟶ Y,
      Spec.map (CommRingCat.ofHom (limitRing 𝒰).subtype) ≫ l = ultraPoint 𝒰 hU h ∧
        Spec.map (CommRingCat.ofHom (limitHom 𝒰)) ≫ l =
          Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec := by
  let r : Γ(Y, U) →+* limitRing 𝒰 :=
    (germHom 𝒰 U h).codRestrict (limitRing 𝒰).toSubring fun g ↦ ⟨φ g, hφ g⟩
  have hr : (limitHom 𝒰).comp r = φ := RingHom.ext fun g ↦ limitHom_eq 𝒰 (hφ g)
  refine ⟨Spec.map (CommRingCat.ofHom r) ≫ hU.fromSpec, ?_, ?_⟩
  · rw [← Spec.map_comp_assoc]
    rfl
  · rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hr]

private theorem exists_affine_mem (x : ComplexPoints y) :
    ∃ U : Y.Opens, IsAffineOpen U ∧ x.Mem U := by
  obtain ⟨U, hU, hx, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := x.schemePoint) (U := (⊤ : Y.Opens)) trivial
  exact ⟨U, hU, (schemePoint_mem_iff x U).mp hx⟩

/-- An ultrafilter on the complex points of a quasi-compact open set lives on an affine one. -/
private theorem exists_affine_eventually {V : Y.Opens} (hV : IsCompact (V : Set Y))
    (h : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem V) :
    ∃ W : Y.Opens, IsAffineOpen W ∧ W ≤ V ∧
      ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem W := by
  obtain ⟨s, hs, rfl⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp hV
  have h' : (⋃ i ∈ s, {p : ComplexPoints y | p.Mem i}) ∈ 𝒰 := by
    refine h.mono fun p hp ↦ ?_
    have hp' := (schemePoint_mem_iff p _).mpr hp
    simp only [Opens.mem_iSup] at hp'
    obtain ⟨i, hi, hpi⟩ := hp'
    exact Set.mem_biUnion hi ((schemePoint_mem_iff p _).mp hpi)
  obtain ⟨i, hi, hi𝒰⟩ := (Ultrafilter.finite_biUnion_mem_iff hs).mp h'
  exact ⟨i, i.2, le_iSup₂_of_le i hi le_rfl, hi𝒰⟩

variable {𝒰} in
private theorem tendsto_evalExtend {x : ComplexPoints y} (hx : (𝒰 : Filter (ComplexPoints y)) ≤ 𝓝 x)
    {U : Y.Opens} (hxU : x.Mem U) (g : Γ(Y, U)) :
    Tendsto (evalExtend (y := y) U g) 𝒰 (𝓝 (evalHom x hxU g)) := by
  refine tendsto_nhds.mpr fun O hO hgx ↦ ?_
  filter_upwards [hx ((isOpen_basicSet U g hO).mem_nhds ⟨hxU, hgx⟩)] with p ⟨hpU, hp⟩
  rw [Set.mem_preimage, evalExtend_of_mem _ hpU]
  exact hp

private theorem ext_of_subtype_comp {l l' : Spec (.of (limitRing 𝒰)) ⟶ Spec (.of ℂ)}
    (h : Spec.map (CommRingCat.ofHom (limitRing 𝒰).subtype) ≫ l =
      Spec.map (CommRingCat.ofHom (limitRing 𝒰).subtype) ≫ l') : l = l' := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective l
  obtain ⟨b, rfl⟩ := Spec.map_surjective l'
  rw [← Spec.map_comp, ← Spec.map_comp] at h
  congr 1
  ext c
  exact ConcreteCategory.congr_hom (Spec.map_injective h) c

end UltraPoint

namespace ComplexPoints

variable {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)}

/-- Two complex points of an affine open set `U` of a scheme over `ℂ` are equal if every regular
function on `U` has the same value at both. -/
theorem eq_of_forall_eval_eq {U : Y.Opens} (hU : IsAffineOpen U) {p q : ComplexPoints y}
    (hp : p.Mem U) (hq : q.Mem U) (h : ∀ g : Γ(Y, U), eval g p hp = eval g q hq) : p = q := by
  have h' : value p.hom U hp = value q.hom U hq := RingHom.ext h
  refine ComplexPoints.ext ?_
  rw [← map_value_fromSpec p.hom hU hp, h', map_value_fromSpec q.hom hU hq]

/-- Two complex points of a scheme over `ℂ` with the same underlying point of the scheme are
equal. -/
theorem schemePoint_injective : Function.Injective (schemePoint : ComplexPoints y → Y) := by
  intro p q hpq
  obtain ⟨U, hU, hp⟩ := exists_affine_mem p
  have hq : q.Mem U := (schemePoint_mem_iff q U).mp (hpq ▸ (schemePoint_mem_iff p U).mpr hp)
  refine eq_of_forall_eval_eq hU hp hq fun g ↦ ?_
  let g' : Γ(Y, U) := g - constHom (y := y) U (eval g p hp)
  have hg' (x : ComplexPoints y) (hx : x.Mem U) : eval g' x hx = eval g x hx - eval g p hp := by
    refine (map_sub (evalHom x hx) _ _).trans ?_
    rw [evalHom_apply, evalHom_apply, eval_constHom]
  have h₁ : ¬ p.Mem (Y.basicOpen g') := fun h ↦ (mem_basicOpen_iff g' hp).mp h (by
    rw [hg', sub_self])
  have h₂ : ¬ q.Mem (Y.basicOpen g') := fun h ↦ h₁ <|
    (schemePoint_mem_iff p _).mp (hpq ▸ (schemePoint_mem_iff q _).mpr h)
  have h₃ : eval g' q hq = 0 := by
    by_contra h
    exact h₂ ((mem_basicOpen_iff g' hq).mpr h)
  rw [hg', sub_eq_zero] at h₃
  exact h₃.symm

/-- **The complex points of a separated scheme over `ℂ` form a Hausdorff space** in the analytic
topology. -/
theorem t2Space (y : Y ⟶ Spec (.of ℂ)) [IsSeparated y] : T2Space (ComplexPoints y) := by
  refine t2_iff_ultrafilter.mpr fun {x x'} 𝒰 hx hx' ↦ ?_
  obtain ⟨U, hU, hxU⟩ := exists_affine_mem x
  obtain ⟨U', hU', hxU'⟩ := exists_affine_mem x'
  have hU𝒰 : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem U :=
    hx ((isOpen_setOf_mem U).mem_nhds hxU)
  have hU'𝒰 : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem U' :=
    hx' ((isOpen_setOf_mem U').mem_nhds hxU')
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated y
  obtain ⟨W, hW, hWle, hW𝒰⟩ := exists_affine_eventually 𝒰 (V := U ⊓ U')
    (QuasiSeparatedSpace.inter_isCompact _ _ U.isOpen hU.isCompact U'.isOpen hU'.isCompact)
    ((hU𝒰.and hU'𝒰).mono fun p hp ↦ by
      rw [← schemePoint_mem_iff]
      exact ⟨(schemePoint_mem_iff p U).mpr hp.1, (schemePoint_mem_iff p U').mpr hp.2⟩)
  -- both limits extend the same ultraproduct point to the limit ring
  obtain ⟨l, hl, hlx⟩ := exists_extension 𝒰 hU hU𝒰 _ (tendsto_evalExtend hx hxU)
  obtain ⟨l', hl', hlx'⟩ := exists_extension 𝒰 hU' hU'𝒰 _ (tendsto_evalExtend hx' hxU')
  rw [ultraPoint_eq 𝒰 hU hW (hWle.trans inf_le_left) hU𝒰 hW𝒰] at hl
  rw [ultraPoint_eq 𝒰 hU' hW (hWle.trans inf_le_right) hU'𝒰 hW𝒰] at hl'
  have hcomp : l' ≫ y = l ≫ y := by
    refine ext_of_subtype_comp 𝒰 ?_
    rw [← Category.assoc, ← Category.assoc, hl, hl']
  let S : ValuativeCommSq y :=
    { R := limitRing 𝒰
      K := Germ (𝒰 : Filter (ComplexPoints y)) ℂ
      i₁ := ultraPoint 𝒰 hW hW𝒰
      i₂ := l ≫ y
      commSq := ⟨by rw [← hl, Category.assoc]; rfl⟩ }
  have := IsSeparated.valuativeCriterion y S
  have heq : l = l' := congrArg CommSq.LiftStruct.l
    (Subsingleton.elim (α := S.commSq.LiftStruct) ⟨l, hl, rfl⟩ ⟨l', hl', hcomp⟩)
  refine ComplexPoints.ext ?_
  rw [← map_value_fromSpec x.hom hU hxU, ← map_value_fromSpec x'.hom hU' hxU']
  exact hlx.symm.trans ((congrArg (_ ≫ ·) heq).trans hlx')

/-- **A proper morphism of schemes over `ℂ` induces a proper map on complex points** for the
analytic topologies. -/
theorem isProperMap_map {Y' : Scheme.{0}} {y' : Y' ⟶ Spec (.of ℂ)} (f : Y ⟶ Y')
    (hf : f ≫ y' = y) [IsProper f] : IsProperMap (map f hf) := by
  refine isProperMap_iff_ultrafilter.mpr ⟨continuous_map f hf, fun 𝒰 x' hx' ↦ ?_⟩
  obtain ⟨V, hV, hxV⟩ := exists_affine_mem x'
  have hV𝒰 : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem (f ⁻¹ᵁ V) :=
    hx' ((isOpen_setOf_mem V).mem_nhds hxV)
  obtain ⟨W, hW, hWV, hW𝒰⟩ := exists_affine_eventually 𝒰 (V := f ⁻¹ᵁ V)
    (f.isCompact_preimage hV.isCompact) hV𝒰
  -- the ultraproduct point of the source, and its image extended to the limit ring
  have hlim (g : Γ(Y', V)) :
      (germHom 𝒰 W hW𝒰 (f.appLE V W hWV g)).Tendsto (𝓝 (eval g x' hxV)) := by
    refine tendsto_nhds.mpr fun O hO hg ↦ ?_
    filter_upwards [hx' ((isOpen_basicSet V g hO).mem_nhds ⟨hxV, hg⟩), hW𝒰] with p ⟨hpV, hp⟩ hpW
    rw [Set.mem_preimage, evalExtend_of_mem _ hpW]
    rw [eval_map_point] at hp
    have h := eval_map hWV (f.app V g) p hpW
    exact h.symm ▸ hp
  let r : Γ(Y', V) →+* limitRing 𝒰 :=
    ((germHom 𝒰 W hW𝒰).comp (f.appLE V W hWV).hom).codRestrict (limitRing 𝒰).toSubring
      fun g ↦ ⟨_, hlim g⟩
  have hr : (limitHom 𝒰).comp r = evalHom x' hxV :=
    RingHom.ext fun g ↦ limitHom_eq 𝒰 (hlim g)
  let i₂ : Spec (.of (limitRing 𝒰)) ⟶ Y' := Spec.map (CommRingCat.ofHom r) ≫ hV.fromSpec
  have hsq : ultraPoint 𝒰 hW hW𝒰 ≫ f =
      Spec.map (CommRingCat.ofHom (limitRing 𝒰).subtype) ≫ i₂ := by
    rw [ultraPoint, Category.assoc, ← hV.SpecMap_appLE_fromSpec f hW hWV, ← Spec.map_comp_assoc,
      ← Spec.map_comp_assoc]
    rfl
  let S : ValuativeCommSq f :=
    { R := limitRing 𝒰
      K := Germ (𝒰 : Filter (ComplexPoints y)) ℂ
      i₁ := ultraPoint 𝒰 hW hW𝒰
      i₂ := i₂
      commSq := ⟨hsq⟩ }
  have hval : ValuativeCriterion f := by
    have h : IsProper f := inferInstance
    rw [IsProper.eq_valuativeCriterion] at h
    exact h.1.1.1
  obtain ⟨⟨⟨l, hl, hl'⟩⟩⟩ := hval.existence S
  have hlx : (Spec.map (CommRingCat.ofHom (limitHom 𝒰)) ≫ l) ≫ f = x'.hom := by
    rw [Category.assoc, hl']
    change Spec.map (CommRingCat.ofHom (limitHom 𝒰)) ≫ Spec.map (CommRingCat.ofHom r) ≫
      hV.fromSpec = _
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hr]
    exact map_value_fromSpec x'.hom hV hxV
  have hly : (Spec.map (CommRingCat.ofHom (limitHom 𝒰)) ≫ l) ≫ f ≫ y' = 𝟙 _ := by
    rw [← Category.assoc, hlx, x'.hom_comp]
  rw [hf] at hly
  exact ⟨⟨_, hly⟩, ComplexPoints.ext hlx, le_nhds_of_extension 𝒰 hW hW𝒰 l hl ⟨_, hly⟩ rfl⟩

private theorem fromSpec_comp {U : Y.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ≫ y = Spec.map (CommRingCat.ofHom (constHom (y := y) U)) := by
  have h := (isAffineOpen_top (Spec (.of ℂ))).SpecMap_appLE_fromSpec y hU (by simp)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
  exact h.symm

/-- **Compactness on an affine open set.** Let `U` be an affine open set of a scheme over `ℂ` and
`C` a set of complex points that is closed in the analytic topology. If every regular function on
`U` is bounded on the complex points of `U` in `C`, then these complex points form a compact
set. -/
theorem isCompact_inter_setOf_mem {U : Y.Opens} (hU : IsAffineOpen U) {C : Set (ComplexPoints y)}
    (hC : IsClosed C)
    (hb : ∀ g : Γ(Y, U), ∃ B : ℝ, ∀ p ∈ C, ∀ hp : p.Mem U, ‖eval g p hp‖ ≤ B) :
    IsCompact (C ∩ {p | p.Mem U}) := by
  refine isCompact_iff_ultrafilter_le_nhds.mpr fun 𝒰 h𝒰 ↦ ?_
  rw [le_principal_iff] at h𝒰
  have hU𝒰 : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem U :=
    mem_of_superset h𝒰 Set.inter_subset_right
  have hlim (g : Γ(Y, U)) : ∃ c, Tendsto (evalExtend (y := y) U g) 𝒰 (𝓝 c) := by
    obtain ⟨B, hB⟩ := hb g
    refine exists_tendsto_of_norm_le 𝒰 (C := B) ?_
    filter_upwards [h𝒰] with p ⟨hpC, hpU⟩
    rw [evalExtend_of_mem _ hpU]
    exact hB p hpC hpU
  let r : Γ(Y, U) →+* limitRing 𝒰 := (germHom 𝒰 U hU𝒰).codRestrict (limitRing 𝒰).toSubring hlim
  let φ : Γ(Y, U) →+* ℂ := (limitHom 𝒰).comp r
  have hφ (g : Γ(Y, U)) : Tendsto (evalExtend (y := y) U g) 𝒰 (𝓝 (φ g)) :=
    tendsto_limitHom 𝒰 (r g)
  obtain ⟨l, hl, hlx⟩ := exists_extension 𝒰 hU hU𝒰 φ hφ
  have hφc : φ.comp (constHom (y := y) U) = RingHom.id ℂ := by
    ext c
    refine tendsto_nhds_unique (hφ _) (Tendsto.congr' ?_ tendsto_const_nhds)
    filter_upwards [hU𝒰] with p hp
    rw [evalExtend_of_mem _ hp, eval_constHom]
    rfl
  let x : ComplexPoints y := ⟨Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec, by
    rw [Category.assoc, fromSpec_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hφc]
    exact Spec.map_id _⟩
  have hx : (𝒰 : Filter (ComplexPoints y)) ≤ 𝓝 x :=
    le_nhds_of_extension 𝒰 hU hU𝒰 l hl x hlx
  exact ⟨x, ⟨isClosed_iff_ultrafilter.mp hC x 𝒰 hx (mem_of_superset h𝒰 Set.inter_subset_left),
    preimage_map_fromSpec hU φ⟩, hx⟩

end ComplexPoints

end MathlibExt.AlgebraicGeometry.ComplexAnalytification
