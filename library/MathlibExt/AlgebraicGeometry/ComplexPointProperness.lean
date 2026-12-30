/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ComplexAnalytification
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

import MathlibExt.AlgebraicGeometry.AnalyticSkyscraper
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.Order.Filter.FilterProduct
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Topology.Compactness.Compact

/-!
# Complex points of proper schemes

The space of complex points of a proper scheme over the complex numbers is compact and Hausdorff.
-/

public section

open CategoryTheory TopologicalSpace Opposite Filter Topology

namespace MathlibExt.AlgebraicGeometry.ComplexPointProperness

open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ComplexAnalytification

variable {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)}

/-! ### Bounded germs along an ultrafilter -/

section Germs

variable {α : Type} (𝒰 : Ultrafilter α)

/-- The germs of complex functions along an ultrafilter form a field. -/
private abbrev Germs : Type := (𝒰 : Filter α).Germ ℂ

/-- The bounded germs of complex functions form a valuation ring. -/
private noncomputable def boundedGerms : ValuationSubring (Germs 𝒰) where
  carrier := {x | ∃ B : ℝ, x.LiftPred fun z ↦ ‖z‖ ≤ B}
  mul_mem' {x₁ x₂} h₁ h₂ := by
    obtain ⟨B₁, h₁⟩ := h₁
    obtain ⟨B₂, h₂⟩ := h₂
    induction x₁, x₂ using Germ.inductionOn₂ with
    | _ f g =>
      refine ⟨|B₁| * B₂, ?_⟩
      have h₁' : ∀ᶠ q in (𝒰 : Filter α), ‖f q‖ ≤ B₁ := h₁
      have h₂' : ∀ᶠ q in (𝒰 : Filter α), ‖g q‖ ≤ B₂ := h₂
      change ∀ᶠ q in (𝒰 : Filter α), ‖(f * g) q‖ ≤ |B₁| * B₂
      filter_upwards [h₁', h₂'] with q hq hq'
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_mul (hq.trans (le_abs_self _)) hq' (norm_nonneg _) (abs_nonneg _)
  one_mem' := ⟨1, (Eventually.of_forall fun q ↦ by simp : ∀ᶠ q in (𝒰 : Filter α), ‖(1 : ℂ)‖ ≤ 1)⟩
  add_mem' {x₁ x₂} h₁ h₂ := by
    obtain ⟨B₁, h₁⟩ := h₁
    obtain ⟨B₂, h₂⟩ := h₂
    induction x₁, x₂ using Germ.inductionOn₂ with
    | _ f g =>
      refine ⟨B₁ + B₂, ?_⟩
      have h₁' : ∀ᶠ q in (𝒰 : Filter α), ‖f q‖ ≤ B₁ := h₁
      have h₂' : ∀ᶠ q in (𝒰 : Filter α), ‖g q‖ ≤ B₂ := h₂
      change ∀ᶠ q in (𝒰 : Filter α), ‖(f + g) q‖ ≤ B₁ + B₂
      filter_upwards [h₁', h₂'] with q hq hq'
      exact (norm_add_le _ _).trans (add_le_add hq hq')
  zero_mem' := ⟨0, (Eventually.of_forall fun q ↦ by simp : ∀ᶠ q in (𝒰 : Filter α), ‖(0 : ℂ)‖ ≤ 0)⟩
  neg_mem' {x} h := by
    obtain ⟨B, h⟩ := h
    induction x using Germ.inductionOn with
    | _ f =>
      have h' : ∀ᶠ q in (𝒰 : Filter α), ‖f q‖ ≤ B := h
      refine ⟨B, (?_ : ∀ᶠ q in (𝒰 : Filter α), ‖(-f) q‖ ≤ B)⟩
      filter_upwards [h'] with q hq
      rwa [Pi.neg_apply, norm_neg]
  mem_or_inv_mem' x := by
    induction x using Germ.inductionOn with
    | _ f =>
      rcases 𝒰.em fun q ↦ ‖f q‖ ≤ 1 with h | h
      · exact Or.inl ⟨1, h⟩
      · refine Or.inr ⟨1, (?_ : ∀ᶠ q in (𝒰 : Filter α), ‖(f⁻¹) q‖ ≤ 1)⟩
        filter_upwards [h] with q hq
        rw [Pi.inv_apply, norm_inv]
        exact inv_le_one_of_one_le₀ (not_le.1 hq).le

private theorem exists_tendsto (x : boundedGerms 𝒰) :
    ∃ r : ℂ, Germ.Tendsto (x : Germs 𝒰) (𝓝 r) := by
  obtain ⟨x, B, hB⟩ := x
  induction x using Germ.inductionOn with
  | _ f =>
    have hB' : ∀ᶠ q in (𝒰 : Filter α), ‖f q‖ ≤ B := hB
    obtain ⟨r, -, hr⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds (𝒰.map f) (by
      refine le_principal_iff.2 (Filter.mem_map.2 ?_)
      filter_upwards [hB'] with q hq
      exact mem_closedBall_zero_iff.2 hq)
    exact ⟨r, hr⟩

private theorem tendsto_unique {x : Germs 𝒰} {r r' : ℂ} (h : x.Tendsto (𝓝 r))
    (h' : x.Tendsto (𝓝 r')) : r = r' := by
  induction x using Germ.inductionOn with
  | _ f => exact tendsto_nhds_unique (Germ.coe_tendsto.1 h) (Germ.coe_tendsto.1 h')

private theorem tendsto_mul {x₁ x₂ : Germs 𝒰} {r₁ r₂ : ℂ} (h₁ : x₁.Tendsto (𝓝 r₁))
    (h₂ : x₂.Tendsto (𝓝 r₂)) : (x₁ * x₂).Tendsto (𝓝 (r₁ * r₂)) := by
  revert h₁ h₂
  exact Germ.inductionOn₂ x₁ x₂ fun f g h₁ h₂ ↦
    Tendsto.mul (Germ.coe_tendsto.1 h₁) (Germ.coe_tendsto.1 h₂)

private theorem tendsto_add {x₁ x₂ : Germs 𝒰} {r₁ r₂ : ℂ} (h₁ : x₁.Tendsto (𝓝 r₁))
    (h₂ : x₂.Tendsto (𝓝 r₂)) : (x₁ + x₂).Tendsto (𝓝 (r₁ + r₂)) := by
  revert h₁ h₂
  exact Germ.inductionOn₂ x₁ x₂ fun f g h₁ h₂ ↦
    Tendsto.add (Germ.coe_tendsto.1 h₁) (Germ.coe_tendsto.1 h₂)

/-- The limit of a bounded germ along the ultrafilter. -/
private noncomputable def standardPart : boundedGerms 𝒰 →+* ℂ where
  toFun x := (exists_tendsto 𝒰 x).choose
  map_one' := tendsto_unique 𝒰 (exists_tendsto 𝒰 1).choose_spec
    (tendsto_const_nhds : Tendsto (fun _ : α ↦ (1 : ℂ)) 𝒰 (𝓝 1))
  map_zero' := tendsto_unique 𝒰 (exists_tendsto 𝒰 0).choose_spec
    (tendsto_const_nhds : Tendsto (fun _ : α ↦ (0 : ℂ)) 𝒰 (𝓝 0))
  map_mul' x₁ x₂ := tendsto_unique 𝒰 (exists_tendsto 𝒰 (x₁ * x₂)).choose_spec
    (tendsto_mul 𝒰 (exists_tendsto 𝒰 x₁).choose_spec (exists_tendsto 𝒰 x₂).choose_spec)
  map_add' x₁ x₂ := tendsto_unique 𝒰 (exists_tendsto 𝒰 (x₁ + x₂)).choose_spec
    (tendsto_add 𝒰 (exists_tendsto 𝒰 x₁).choose_spec (exists_tendsto 𝒰 x₂).choose_spec)

private theorem tendsto_standardPart (x : boundedGerms 𝒰) :
    Germ.Tendsto (x : Germs 𝒰) (𝓝 (standardPart 𝒰 x)) :=
  (exists_tendsto 𝒰 x).choose_spec

/-- The constant germs. -/
private noncomputable def constGerm : ℂ →+* Germs 𝒰 where
  toFun c := ((fun _ ↦ c : α → ℂ) : Germs 𝒰)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The constant germs are bounded. -/
private noncomputable def constBounded : ℂ →+* boundedGerms 𝒰 :=
  (constGerm 𝒰).codRestrict (boundedGerms 𝒰).toSubring fun c ↦
    ⟨‖c‖, (Eventually.of_forall fun _ ↦ le_rfl : ∀ᶠ _ in (𝒰 : Filter α), ‖c‖ ≤ ‖c‖)⟩

private theorem standardPart_constBounded (c : ℂ) :
    standardPart 𝒰 (constBounded 𝒰 c) = c :=
  tendsto_unique 𝒰 (tendsto_standardPart 𝒰 _)
    (tendsto_const_nhds : Tendsto (fun _ : α ↦ c) 𝒰 (𝓝 c))

end Germs

/-! ### Morphisms from the spectrum of a ring to an affine open -/

section Affine

variable {R : CommRingCat.{0}} {U : Y.Opens} (hU : IsAffineOpen U)

private theorem specMap_comp_fromSpec (f : Spec R ⟶ Y) (e : ⊤ ≤ f ⁻¹ᵁ U) :
    Spec.map (f.appLE U ⊤ e ≫ (Scheme.ΓSpecIso R).hom) ≫ hU.fromSpec = f := by
  have h := hU.SpecMap_appLE_fromSpec f (isAffineOpen_top (Spec R)) e
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h
  rw [Spec.map_comp, Category.assoc, h, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
    Spec.map_id, Category.id_comp]

private theorem appLE_eq_of_eq (f : Spec R ⟶ Y) (e : ⊤ ≤ f ⁻¹ᵁ U) (φ : Γ(Y, U) ⟶ R)
    (h : Spec.map φ ≫ hU.fromSpec = f) :
    f.appLE U ⊤ e ≫ (Scheme.ΓSpecIso R).hom = φ := by
  refine Spec.map_injective ?_
  rw [← cancel_mono hU.fromSpec, specMap_comp_fromSpec, h]

/-- The structure morphism of an affine open is given by the constant functions. -/
private theorem fromSpec_comp : hU.fromSpec ≫ y =
    Spec.map (CommRingCat.ofHom (ComplexPoints.constHom (y := y) U)) := by
  have h := (isAffineOpen_top (Spec (.of ℂ))).SpecMap_appLE_fromSpec y hU
    (show U ≤ y ⁻¹ᵁ ⊤ by simp)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
  exact h.symm

end Affine

/-! ### The point attached to an ultrafilter of complex points -/

section Points

open ComplexPoints

/-- The value of a regular function at a complex point, or zero outside its domain. -/
private noncomputable def value {U : Y.Opens} (g : Γ(Y, U)) (q : ComplexPoints y) : ℂ :=
  open scoped Classical in if h : q.Mem U then eval g q h else 0

private theorem value_of_mem {U : Y.Opens} (g : Γ(Y, U)) {q : ComplexPoints y} (h : q.Mem U) :
    value g q = eval g q h := by
  rw [value, dite_eq_left h]

variable (𝒰 : Ultrafilter (ComplexPoints y))

/-- An ultrafilter contains the complex points of an open subscheme. -/
private abbrev EvMem (U : Y.Opens) : Prop :=
  ∀ᶠ q : ComplexPoints y in (𝒰 : Filter (ComplexPoints y)), q.Mem U

/-- The germ of a regular function along an ultrafilter that contains its domain. -/
private noncomputable def germHom {U : Y.Opens} (hU : EvMem 𝒰 U) :
    Γ(Y, U) →+* Germs 𝒰 where
  toFun g := ((value g : ComplexPoints y → ℂ) : Germs 𝒰)
  map_one' := Germ.coe_eq.2 (hU.mono fun q hq ↦ by
    rw [value_of_mem _ hq]
    exact eval_one q hq)
  map_mul' g h := Germ.coe_eq.2 (hU.mono fun q hq ↦ by
    change value (g * h) q = value g q * value h q
    rw [value_of_mem _ hq, value_of_mem _ hq, value_of_mem _ hq]
    exact eval_mul q hq g h)
  map_zero' := Germ.coe_eq.2 (hU.mono fun q hq ↦ by
    rw [value_of_mem _ hq]
    exact eval_zero q hq)
  map_add' g h := Germ.coe_eq.2 (hU.mono fun q hq ↦ by
    change value (g + h) q = value g q + value h q
    rw [value_of_mem _ hq, value_of_mem _ hq, value_of_mem _ hq]
    exact eval_add q hq g h)

private theorem germHom_map {U V : Y.Opens} (h : V ≤ U) (hV : EvMem 𝒰 V)
    (hU : EvMem 𝒰 U) (g : Γ(Y, U)) :
    germHom 𝒰 hV (Y.presheaf.map (homOfLE h).op g) = germHom 𝒰 hU g :=
  Germ.coe_eq.2 (hV.mono fun q hq ↦ by
    rw [value_of_mem _ hq, value_of_mem _ (hq.mono h)]
    exact eval_map h g q hq)

/-- The point of an affine open attached to an ultrafilter that contains the open. -/
private noncomputable def genericPoint {U : Y.Opens} (hU : IsAffineOpen U)
    (h : EvMem 𝒰 U) : Spec (.of (Germs 𝒰)) ⟶ Y :=
  Spec.map (CommRingCat.ofHom (germHom 𝒰 h)) ≫ hU.fromSpec

private theorem genericPoint_eq_of_le {U V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ U) (h₁ : EvMem 𝒰 U) (h₂ : EvMem 𝒰 V) :
    genericPoint 𝒰 hV h₂ = genericPoint 𝒰 hU h₁ := by
  rw [genericPoint, genericPoint, ← hU.map_fromSpec hV (homOfLE h).op, ← Category.assoc,
    ← Spec.map_comp]
  congr 2
  ext g
  exact germHom_map 𝒰 h h₂ h₁ g

private theorem genericPoint_comp {U : Y.Opens} (hU : IsAffineOpen U) (h : EvMem 𝒰 U) :
    genericPoint 𝒰 hU h ≫ y = Spec.map (CommRingCat.ofHom (constGerm 𝒰)) := by
  rw [genericPoint, Category.assoc, fromSpec_comp, ← Spec.map_comp]
  congr 1
  ext c
  exact Germ.coe_eq.2 (h.mono fun q hq ↦ by
    rw [value_of_mem _ hq]
    exact eval_constHom c q hq)

/-- The complex point attached to a morphism from the spectrum of the ring of bounded germs. -/
private noncomputable def limitPoint (l : Spec (.of (boundedGerms 𝒰)) ⟶ Y)
    (hl : l ≫ y = Spec.map (CommRingCat.ofHom (constBounded 𝒰))) : ComplexPoints y :=
  ⟨Spec.map (CommRingCat.ofHom (standardPart 𝒰)) ≫ l, by
    rw [Category.assoc, hl, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext c
    exact standardPart_constBounded 𝒰 c⟩

private instance isLocalHom_standardPart : IsLocalHom (standardPart 𝒰) :=
  IsLocalHom.of_surjective _ fun c ↦ ⟨constBounded 𝒰 c, standardPart_constBounded 𝒰 c⟩

variable {𝒰} in
/-- A morphism from the spectrum of the ring of bounded germs that extends the generic point of an
ultrafilter describes the values of the regular functions near the limit point. -/
private theorem tendsto_value {U : Y.Opens} {hU : IsAffineOpen U} {h : EvMem 𝒰 U}
    {l : Spec (.of (boundedGerms 𝒰)) ⟶ Y}
    (hl : l ≫ y = Spec.map (CommRingCat.ofHom (constBounded 𝒰)))
    (hgen : Spec.map (CommRingCat.ofHom (algebraMap (boundedGerms 𝒰) (Germs 𝒰))) ≫ l =
      genericPoint 𝒰 hU h) {V : Y.Opens} (hV : IsAffineOpen V) (hp : (limitPoint 𝒰 l hl).Mem V) :
    EvMem 𝒰 V ∧ ∀ g : Γ(Y, V), Tendsto (value (y := y) g) 𝒰
      (𝓝 (eval g (limitPoint 𝒰 l hl) hp)) := by
  -- The whole spectrum maps to `V`.
  have hclosed : l (IsLocalRing.closedPoint (boundedGerms 𝒰)) ∈ V := by
    have h₁ := (mem_iff (IsLocalRing.closedPoint ℂ)).1 hp
    have h₂ : Spec.map (CommRingCat.ofHom (standardPart 𝒰)) (IsLocalRing.closedPoint ℂ) =
        IsLocalRing.closedPoint (boundedGerms 𝒰) :=
      IsLocalRing.comap_closedPoint (standardPart 𝒰)
    rw [← h₂]
    exact h₁
  have hlV : l ⁻¹ᵁ V = ⊤ := IsLocalRing.closed_point_mem_iff.1 hclosed
  let φ : Γ(Y, V) ⟶ .of (boundedGerms 𝒰) := l.appLE V ⊤ hlV.ge ≫ (Scheme.ΓSpecIso _).hom
  have hφ : Spec.map φ ≫ hV.fromSpec = l := specMap_comp_fromSpec hV l hlV.ge
  -- The generic point lies in a basic open of `U` that is contained in `V`.
  let pt : Spec (.of (Germs 𝒰)) := IsLocalRing.closedPoint (Germs 𝒰)
  have hx₀V : genericPoint 𝒰 hU h pt ∈ V := by
    rw [← hgen]
    have h₁ : Spec.map (CommRingCat.ofHom (algebraMap (boundedGerms 𝒰) (Germs 𝒰))) pt ∈
        l ⁻¹ᵁ V := by
      rw [hlV]
      trivial
    exact h₁
  have hx₀U : genericPoint 𝒰 hU h pt ∈ U := by
    have h₁ : genericPoint 𝒰 hU h pt ∈ Set.range hU.fromSpec := ⟨_, rfl⟩
    rwa [hU.range_fromSpec] at h₁
  obtain ⟨f, hf, hxf⟩ := hU.exists_basicOpen_le ⟨_, hx₀V⟩ hx₀U
  have hf₀ : germHom 𝒰 h f ≠ 0 := by
    intro h₀
    have h₁ : Spec.map (CommRingCat.ofHom (germHom 𝒰 h)) pt ∈
        hU.fromSpec ⁻¹ᵁ Y.basicOpen f := hxf
    rw [hU.fromSpec_preimage_basicOpen] at h₁
    refine h₁ ?_
    change germHom 𝒰 h f ∈ pt.asIdeal
    rw [h₀]
    exact pt.asIdeal.zero_mem
  have hD : EvMem 𝒰 (Y.basicOpen f) := by
    have h₁ : ∀ᶠ q in (𝒰 : Filter (ComplexPoints y)), ¬ value f q = 0 := by
      refine Ultrafilter.eventually_not.2 fun h₁ ↦ hf₀ ?_
      exact Germ.coe_eq.2 h₁
    filter_upwards [h, h₁] with q hq hq'
    rw [value_of_mem _ hq] at hq'
    exact (AnalyticSkyscraper.eval_ne_zero_iff f q hq).1 hq'
  have hEV : EvMem 𝒰 V := hD.mono fun q hq ↦ hq.mono hf
  refine ⟨hEV, fun g ↦ ?_⟩
  -- The germs of regular functions on `V` are bounded.
  have h₁ : CommRingCat.ofHom (germHom 𝒰 hEV) =
      φ ≫ CommRingCat.ofHom (algebraMap (boundedGerms 𝒰) (Germs 𝒰)) := by
    refine Spec.map_injective ?_
    rw [← cancel_mono hV.fromSpec, Spec.map_comp, Category.assoc, hφ, hgen]
    change genericPoint 𝒰 hV hEV = _
    rw [← genericPoint_eq_of_le 𝒰 hV (hU.basicOpen f) hf hEV hD,
      genericPoint_eq_of_le 𝒰 hU (hU.basicOpen f) (Y.basicOpen_le f) h hD]
  have h₂ : germHom 𝒰 hEV g = (φ g : Germs 𝒰) := congr($h₁ g)
  have h₃ : eval g (limitPoint 𝒰 l hl) hp = standardPart 𝒰 (φ g) := by
    have h₄ := appLE_eq_of_eq hV (limitPoint 𝒰 l hl).hom hp.ge
      (φ ≫ CommRingCat.ofHom (standardPart 𝒰)) (by
        rw [Spec.map_comp, Category.assoc, hφ]
        rfl)
    exact congr($h₄ g)
  rw [h₃]
  have h₅ := tendsto_standardPart 𝒰 (φ g)
  rw [← h₂] at h₅
  exact h₅

/-- An ultrafilter converges to the limit point attached to an extension of its generic point. -/
private theorem le_nhds_limitPoint {U : Y.Opens} {hU : IsAffineOpen U} {h : EvMem 𝒰 U}
    {l : Spec (.of (boundedGerms 𝒰)) ⟶ Y}
    (hl : l ≫ y = Spec.map (CommRingCat.ofHom (constBounded 𝒰)))
    (hgen : Spec.map (CommRingCat.ofHom (algebraMap (boundedGerms 𝒰) (Germs 𝒰))) ≫ l =
      genericPoint 𝒰 hU h) : (𝒰 : Filter (ComplexPoints y)) ≤ 𝓝 (limitPoint 𝒰 l hl) := by
  refine tendsto_id'.1 (TopologicalSpace.tendsto_nhds_generateFrom_iff.2 ?_)
  rintro _ ⟨V, g, O, hO, rfl⟩ ⟨hp, hpO⟩
  obtain ⟨V', hV', hpV', hVV'⟩ := exists_isAffineOpen_mem_and_subset
    ((schemePoint_mem_iff _ _).2 hp)
  have hp' : (limitPoint 𝒰 l hl).Mem V' := (schemePoint_mem_iff _ _).1 hpV'
  obtain ⟨h₁, h₂⟩ := tendsto_value hl hgen hV' hp'
  have h₃ : Tendsto (value (y := y) (Y.presheaf.map (homOfLE hVV').op g)) 𝒰
      (𝓝 (eval g (limitPoint 𝒰 l hl) hp)) :=
    (h₂ _).mono_right (le_of_eq (congrArg 𝓝 (eval_map hVV' g _ hp')))
  filter_upwards [h₁, h₃.eventually (hO.mem_nhds hpO)] with q hq hq'
  have hq₁ : value (Y.presheaf.map (homOfLE hVV').op g) q = eval g q (hq.mono hVV') :=
    (value_of_mem _ hq).trans (eval_map hVV' g q hq)
  rw [hq₁] at hq'
  exact ⟨hq.mono hVV', hq'⟩

/-- The square of the valuative criterion attached to an ultrafilter. -/
private noncomputable def square {U : Y.Opens} (hU : IsAffineOpen U) (h : EvMem 𝒰 U) :
    ValuativeCommSq y where
  R := boundedGerms 𝒰
  K := Germs 𝒰
  i₁ := genericPoint 𝒰 hU h
  i₂ := Spec.map (CommRingCat.ofHom (constBounded 𝒰))
  commSq := ⟨by
    rw [genericPoint_comp, ← Spec.map_comp]
    rfl⟩

private theorem valuativeCriterion [IsProper y] : ValuativeCriterion y := by
  have h : IsProper y := inferInstance
  rw [IsProper.eq_valuativeCriterion] at h
  exact h.1.1.1

/-- The complex points of a proper scheme over the complex numbers form a compact space. -/
theorem compactSpace_complexPoints [IsProper y] : CompactSpace (ComplexPoints y) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ ↦ ?_⟩
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace y
  -- The ultrafilter contains the complex points of some affine open.
  obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map (schemePoint (y := y)))
    (by simp)
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  have h : EvMem 𝒰 U := by
    have h₁ : (schemePoint (y := y)) ⁻¹' U ∈ 𝒰 := hx (U.2.mem_nhds hxU)
    filter_upwards [h₁] with q hq
    exact (schemePoint_mem_iff q U).1 hq
  obtain ⟨⟨⟨l⟩, -⟩⟩ := valuativeCriterion (y := y) (square 𝒰 hU h)
  exact ⟨limitPoint 𝒰 l.l l.fac_right, trivial, le_nhds_limitPoint 𝒰 l.fac_right l.fac_left⟩

private theorem germHom_constHom {U : Y.Opens} (h : EvMem 𝒰 U) (c : ℂ) :
    germHom 𝒰 h (constHom (y := y) U c) = constGerm 𝒰 c :=
  Germ.coe_eq.2 (h.mono fun q hq ↦ by
    rw [value_of_mem _ hq]
    exact eval_constHom c q hq)

variable {𝒰} in
/-- If an ultrafilter converges to a complex point, its generic point extends to the ring of bounded
germs, and the extension specializes to the complex point. -/
private theorem exists_lift_of_le_nhds {p : ComplexPoints y}
    (h : (𝒰 : Filter (ComplexPoints y)) ≤ 𝓝 p) {V : Y.Opens} (hV : IsAffineOpen V)
    (hp : p.Mem V) : ∃ (hE : EvMem 𝒰 V) (l : Spec (.of (boundedGerms 𝒰)) ⟶ Y),
      l ≫ y = Spec.map (CommRingCat.ofHom (constBounded 𝒰)) ∧
      Spec.map (CommRingCat.ofHom (algebraMap (boundedGerms 𝒰) (Germs 𝒰))) ≫ l =
        genericPoint 𝒰 hV hE ∧ Spec.map (CommRingCat.ofHom (standardPart 𝒰)) ≫ l = p.hom := by
  have hE : EvMem 𝒰 V := h ((isOpen_setOf_mem V).mem_nhds hp)
  have hlim (g : Γ(Y, V)) : Tendsto (value (y := y) g) 𝒰 (𝓝 (eval g p hp)) := by
    refine (nhds_basis_opens _).tendsto_right_iff.2 fun O hO ↦ ?_
    have h₁ : basicSet V g O ∈ 𝒰 := h ((isOpen_basicSet V g hO.2).mem_nhds ⟨hp, hO.1⟩)
    filter_upwards [h₁] with q hq
    obtain ⟨hq, hq'⟩ := hq
    rwa [value_of_mem _ hq]
  let ψ : Γ(Y, V) →+* boundedGerms 𝒰 :=
    (germHom 𝒰 hE).codRestrict (boundedGerms 𝒰).toSubring fun g ↦
      ⟨‖eval g p hp‖ + 1, by
        have h₁ : ∀ᶠ q in (𝒰 : Filter (ComplexPoints y)), ‖value g q‖ < ‖eval g p hp‖ + 1 :=
          (hlim g).norm.eventually_lt_const (lt_add_one _)
        have h₂ : ∀ᶠ q in (𝒰 : Filter (ComplexPoints y)), ‖value g q‖ ≤ ‖eval g p hp‖ + 1 :=
          h₁.mono fun q hq ↦ hq.le
        exact h₂⟩
  refine ⟨hE, Spec.map (CommRingCat.ofHom ψ) ≫ hV.fromSpec, ?_, ?_, ?_⟩
  · have h₁ : ψ.comp (constHom (y := y) V) = constBounded 𝒰 :=
      RingHom.ext fun c ↦ Subtype.ext (germHom_constHom 𝒰 hE c)
    rw [Category.assoc, fromSpec_comp, ← Spec.map_comp]
    exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) h₁
  · rw [← Category.assoc, ← Spec.map_comp]
    rfl
  · rw [← Category.assoc, ← Spec.map_comp, ← specMap_comp_fromSpec hV p.hom hp.ge]
    congr 2
    ext g
    exact tendsto_unique 𝒰 (tendsto_standardPart 𝒰 (ψ g)) (hlim g)

/-- Let an ultrafilter of complex points contain the points of an affine open subset, and let every
regular function on this subset be bounded along the ultrafilter. Then the ultrafilter converges to
a point of the affine open subset. -/
theorem exists_le_nhds_of_bounded {U : Y.Opens} (hU : IsAffineOpen U)
    (h : ∀ᶠ q in (𝒰 : Filter (ComplexPoints y)), q.Mem U)
    (hb : ∀ g : Γ(Y, U), ∃ B : ℝ, ∀ᶠ q in (𝒰 : Filter (ComplexPoints y)),
      ∀ hq : q.Mem U, ‖eval g q hq‖ ≤ B) :
    ∃ p : ComplexPoints y, p.Mem U ∧ (𝒰 : Filter (ComplexPoints y)) ≤ 𝓝 p := by
  have hE : EvMem 𝒰 U := h
  let ψ : Γ(Y, U) →+* boundedGerms 𝒰 :=
    (germHom 𝒰 hE).codRestrict (boundedGerms 𝒰).toSubring fun g ↦ by
      obtain ⟨B, hB⟩ := hb g
      have h₂ : ∀ᶠ q in (𝒰 : Filter (ComplexPoints y)), ‖value g q‖ ≤ B := by
        filter_upwards [h, hB] with q hq hq'
        rw [value_of_mem _ hq]
        exact hq' hq
      exact ⟨B, h₂⟩
  let l : Spec (.of (boundedGerms 𝒰)) ⟶ Y := Spec.map (CommRingCat.ofHom ψ) ≫ hU.fromSpec
  have hl : l ≫ y = Spec.map (CommRingCat.ofHom (constBounded 𝒰)) := by
    have h₁ : ψ.comp (constHom (y := y) U) = constBounded 𝒰 :=
      RingHom.ext fun c ↦ Subtype.ext (germHom_constHom 𝒰 hE c)
    rw [Category.assoc, fromSpec_comp, ← Spec.map_comp]
    exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) h₁
  have hgen : Spec.map (CommRingCat.ofHom (algebraMap (boundedGerms 𝒰) (Germs 𝒰))) ≫ l =
      genericPoint 𝒰 hU hE := by
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  refine ⟨limitPoint 𝒰 l hl, (mem_iff (IsLocalRing.closedPoint ℂ)).2 ?_,
    le_nhds_limitPoint 𝒰 hl hgen⟩
  have h₁ : (limitPoint 𝒰 l hl).hom (IsLocalRing.closedPoint ℂ) ∈ Set.range hU.fromSpec :=
    ⟨Spec.map (CommRingCat.ofHom ψ) (Spec.map (CommRingCat.ofHom (standardPart 𝒰))
      (IsLocalRing.closedPoint ℂ)), rfl⟩
  rwa [hU.range_fromSpec] at h₁

/-- The complex points of a proper scheme over the complex numbers form a Hausdorff space. -/
theorem t2Space_complexPoints [IsProper y] : T2Space (ComplexPoints y) := by
  refine t2_iff_ultrafilter.2 fun {p q} 𝒰 hp hq ↦ ?_
  have : Y.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from y]
    infer_instance
  obtain ⟨U, hU, hpU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := p.schemePoint) trivial
  obtain ⟨V, hV, hqV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := q.schemePoint) trivial
  obtain ⟨hEU, l, hly, hl, hlp⟩ := exists_lift_of_le_nhds hp hU ((schemePoint_mem_iff _ _).1 hpU)
  obtain ⟨hEV, l', hly', hl', hlq⟩ := exists_lift_of_le_nhds hq hV ((schemePoint_mem_iff _ _).1 hqV)
  -- The two generic points agree.
  have hUV : IsAffineOpen (U ⊓ V) := hU.inf hV
  have hEUV : EvMem 𝒰 (U ⊓ V) := by
    filter_upwards [hEU, hEV] with r hr hr'
    exact (schemePoint_mem_iff _ _).1
      ⟨(schemePoint_mem_iff _ _).2 hr, (schemePoint_mem_iff _ _).2 hr'⟩
  have hgen : genericPoint 𝒰 hV hEV = genericPoint 𝒰 hU hEU :=
    (genericPoint_eq_of_le 𝒰 hV hUV inf_le_right hEV hEUV).symm.trans
      (genericPoint_eq_of_le 𝒰 hU hUV inf_le_left hEU hEUV)
  obtain ⟨u⟩ := valuativeCriterion (y := y) (square 𝒰 hU hEU)
  let L : (square 𝒰 hU hEU).commSq.LiftStruct := ⟨l, hl, hly⟩
  let L' : (square 𝒰 hU hEU).commSq.LiftStruct := ⟨l', hl'.trans hgen, hly'⟩
  have h₁ : L = L' := (u.eq_default L).trans (u.eq_default L').symm
  have h₂ : l = l' := congrArg (fun L ↦ L.l) h₁
  refine ComplexPoints.ext ?_
  rw [← hlp, ← hlq, h₂]

end Points

end MathlibExt.AlgebraicGeometry.ComplexPointProperness
