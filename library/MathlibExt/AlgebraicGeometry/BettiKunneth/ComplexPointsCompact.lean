/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ComplexAnalytification
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Complex points of proper and separated schemes

The complex points of a proper complex scheme are compact (`compactSpace_of_isProper`) and those of
a separated complex scheme are Hausdorff (`t2Space_of_isSeparated`), for the topology of
`MathlibExt.AlgebraicGeometry.ComplexAnalytification`.

Both follow from the valuative criterion. Consider an ultrafilter on the complex points such that
some affine open contains almost all points. The values of the regular functions on this open define
a point of the scheme with values in the field of germs of complex functions along the ultrafilter.
The germs that have a limit form a valuation ring of this field, and taking the limit is a ring
homomorphism from it to `ℂ`.

* On a proper scheme, every ultrafilter has such an affine open, by quasi-compactness, and the point
  extends to the valuation ring. Composing the extension with the limit gives a complex point to
  which the ultrafilter converges.
* On a separated scheme, suppose that the ultrafilter converges to a complex point. Then every
  affine open around this limit contains almost all points, and the limit comes from an extension of
  the point to the valuation ring. This extension is unique, and so is the limit.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Filter Topology
open _root_.AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.BettiKunneth

open ComplexAnalytification ComplexAnalytification.ComplexPoints

section GermLimits

variable {α : Type} (𝒰 : Ultrafilter α)

/-- The field of germs of complex functions along an ultrafilter. -/
private abbrev GermField : Type := (𝒰 : Filter α).Germ ℂ

/-- The valuation ring of the germs of complex functions along an ultrafilter that have a limit. -/
private def limitRing : ValuationSubring (GermField 𝒰) where
  carrier := {κ | ∃ c : ℂ, κ.Tendsto (𝓝 c)}
  mul_mem' {κ κ'} := by
    rintro ⟨c, hc⟩ ⟨c', hc'⟩
    induction κ using Filter.Germ.inductionOn with | _ f => ?_
    induction κ' using Filter.Germ.inductionOn with | _ g => ?_
    exact ⟨c * c', Filter.Tendsto.mul (Filter.Germ.coe_tendsto.mp hc)
      (Filter.Germ.coe_tendsto.mp hc')⟩
  one_mem' := ⟨1, tendsto_const_nhds⟩
  add_mem' {κ κ'} := by
    rintro ⟨c, hc⟩ ⟨c', hc'⟩
    induction κ using Filter.Germ.inductionOn with | _ f => ?_
    induction κ' using Filter.Germ.inductionOn with | _ g => ?_
    exact ⟨c + c', Filter.Tendsto.add (Filter.Germ.coe_tendsto.mp hc)
      (Filter.Germ.coe_tendsto.mp hc')⟩
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  neg_mem' {κ} := by
    rintro ⟨c, hc⟩
    induction κ using Filter.Germ.inductionOn with | _ f => ?_
    exact ⟨-c, Filter.Tendsto.neg (Filter.Germ.coe_tendsto.mp hc)⟩
  mem_or_inv_mem' κ := by
    induction κ using Filter.Germ.inductionOn with | _ f => ?_
    have key (g : α → ℂ) (hg : ∀ᶠ a in (𝒰 : Filter α), ‖g a‖ ≤ 1) :
        ∃ c : ℂ, Tendsto g 𝒰 (𝓝 c) := by
      obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds (𝒰.map g)
        (le_principal_iff.mpr (hg.mono fun a ha => by simpa using ha))
      exact ⟨c, hc⟩
    rcases 𝒰.eventually_or.mp (Filter.Eventually.of_forall fun a => le_total ‖f a‖ 1) with h | h
    · exact Or.inl (key f h)
    · refine Or.inr (key f⁻¹ (h.mono fun a ha => ?_))
      rw [Pi.inv_apply, norm_inv]
      exact inv_le_one_of_one_le₀ ha

variable {𝒰} in
private theorem germ_tendsto_unique {κ : GermField 𝒰} {c c' : ℂ} (h : κ.Tendsto (𝓝 c))
    (h' : κ.Tendsto (𝓝 c')) : c = c' := by
  induction κ using Filter.Germ.inductionOn with | _ f => ?_
  exact tendsto_nhds_unique (Filter.Germ.coe_tendsto.mp h) (Filter.Germ.coe_tendsto.mp h')

variable {𝒰} in
private theorem germ_tendsto_add {κ κ' : GermField 𝒰} {c c' : ℂ} (h : κ.Tendsto (𝓝 c))
    (h' : κ'.Tendsto (𝓝 c')) : (κ + κ').Tendsto (𝓝 (c + c')) := by
  induction κ using Filter.Germ.inductionOn with | _ f => ?_
  induction κ' using Filter.Germ.inductionOn with | _ g => ?_
  exact Filter.Tendsto.add (Filter.Germ.coe_tendsto.mp h) (Filter.Germ.coe_tendsto.mp h')

variable {𝒰} in
private theorem germ_tendsto_mul {κ κ' : GermField 𝒰} {c c' : ℂ} (h : κ.Tendsto (𝓝 c))
    (h' : κ'.Tendsto (𝓝 c')) : (κ * κ').Tendsto (𝓝 (c * c')) := by
  induction κ using Filter.Germ.inductionOn with | _ f => ?_
  induction κ' using Filter.Germ.inductionOn with | _ g => ?_
  exact Filter.Tendsto.mul (Filter.Germ.coe_tendsto.mp h) (Filter.Germ.coe_tendsto.mp h')

/-- The limit of a germ, as a ring homomorphism. -/
private def germLim : limitRing 𝒰 →+* ℂ where
  toFun κ := κ.2.choose
  map_one' := germ_tendsto_unique (1 : limitRing 𝒰).2.choose_spec
    (Filter.Germ.coe_tendsto.mpr tendsto_const_nhds)
  map_mul' κ κ' := germ_tendsto_unique (κ * κ').2.choose_spec
    (germ_tendsto_mul κ.2.choose_spec κ'.2.choose_spec)
  map_zero' := germ_tendsto_unique (0 : limitRing 𝒰).2.choose_spec
    (Filter.Germ.coe_tendsto.mpr tendsto_const_nhds)
  map_add' κ κ' := germ_tendsto_unique (κ + κ').2.choose_spec
    (germ_tendsto_add κ.2.choose_spec κ'.2.choose_spec)

private theorem germLim_spec (κ : limitRing 𝒰) : (κ : GermField 𝒰).Tendsto (𝓝 (germLim 𝒰 κ)) :=
  κ.2.choose_spec

private theorem germLim_eq (κ : limitRing 𝒰) {c : ℂ} (h : (κ : GermField 𝒰).Tendsto (𝓝 c)) :
    germLim 𝒰 κ = c :=
  germ_tendsto_unique (germLim_spec 𝒰 κ) h

/-- The constant germs. -/
private def constGerm : ℂ →+* limitRing 𝒰 where
  toFun c := ⟨((fun _ => c : α → ℂ) : GermField 𝒰), c, tendsto_const_nhds⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem germLim_constGerm (c : ℂ) : germLim 𝒰 (constGerm 𝒰 c) = c :=
  germLim_eq 𝒰 _ (Filter.Germ.coe_tendsto.mpr tendsto_const_nhds)

private instance isLocalHom_germLim : IsLocalHom (germLim 𝒰) where
  map_nonunit κ hκ := by
    have h0 : germLim 𝒰 κ ≠ 0 := hκ.ne_zero
    have h1 : (κ : GermField 𝒰) ≠ 0 := by
      intro h
      refine h0 (germLim_eq 𝒰 κ ?_)
      rw [h]
      exact Filter.Germ.coe_tendsto.mpr tendsto_const_nhds
    have h2 : (κ : GermField 𝒰)⁻¹ ∈ limitRing 𝒰 := by
      have h3 := germLim_spec 𝒰 κ
      refine ⟨(germLim 𝒰 κ)⁻¹, ?_⟩
      generalize (κ : GermField 𝒰) = κ' at h3
      induction κ' using Filter.Germ.inductionOn with | _ f => ?_
      exact Filter.Tendsto.inv₀ (Filter.Germ.coe_tendsto.mp h3) h0
    exact IsUnit.of_mul_eq_one ⟨_, h2⟩ (Subtype.ext (mul_inv_cancel₀ h1))

end GermLimits

section Characters

variable {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)} {U V : Y.Opens} {A B : Type} [CommRing A]
  [CommRing B]

/-- The morphism from the spectrum of `A` given by a ring homomorphism from the functions on an
affine open. -/
private def charMap (hU : IsAffineOpen U) (φ : Γ(Y, U) →+* A) : Spec (.of A) ⟶ Y :=
  Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec

/-- The ring homomorphism attached to a morphism from the spectrum of `A` with values in `U`. -/
private def charOf (ℓ : Spec (.of A) ⟶ Y) (h : ⊤ ≤ ℓ ⁻¹ᵁ U) : Γ(Y, U) →+* A :=
  (ℓ.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of A)).hom).hom

private theorem charMap_charOf (hU : IsAffineOpen U) (ℓ : Spec (.of A) ⟶ Y) (h : ⊤ ≤ ℓ ⁻¹ᵁ U) :
    charMap hU (charOf ℓ h) = ℓ := by
  change Spec.map (ℓ.appLE U ⊤ h ≫ (Scheme.ΓSpecIso _).hom) ≫ _ = _
  rw [Spec.map_comp, Category.assoc,
    IsAffineOpen.SpecMap_appLE_fromSpec ℓ hU (isAffineOpen_top _) h,
    IsAffineOpen.fromSpec_top, ← Scheme.isoSpec_Spec_hom, Iso.hom_inv_id_assoc]

private theorem charMap_evalHom (hU : IsAffineOpen U) (p : ComplexPoints y) (hp : p.Mem U) :
    charMap hU (p.evalHom hp) = p.hom :=
  charMap_charOf hU p.hom hp.ge

private theorem charMap_injective (hU : IsAffineOpen U) {φ ψ : Γ(Y, U) →+* A}
    (h : charMap hU φ = charMap hU ψ) : φ = ψ := by
  rw [charMap, charMap, cancel_mono, Spec.map_inj] at h
  exact congrArg CommRingCat.Hom.hom h

private theorem specMap_comp_charMap (hU : IsAffineOpen U) (φ : Γ(Y, U) →+* A) (f : A →+* B) :
    Spec.map (CommRingCat.ofHom f) ≫ charMap hU φ = charMap hU (f.comp φ) := by
  rw [charMap, charMap, ← Category.assoc, ← Spec.map_comp]
  rfl

private theorem charMap_restrict (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (φ : Γ(Y, V) →+* A) :
    charMap hU (φ.comp (Y.presheaf.map (homOfLE h).op).hom) = charMap hV φ := by
  rw [charMap, charMap, ← hU.map_fromSpec hV (homOfLE h).op, ← Category.assoc, ← Spec.map_comp]
  rfl

private theorem charMap_comp (hU : IsAffineOpen U) (φ : Γ(Y, U) →+* A) (c : ℂ →+* A)
    (h : ∀ z, φ (constHom (y := y) U z) = c z) :
    charMap hU φ ≫ y = Spec.map (CommRingCat.ofHom c) := by
  rw [charMap, Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec y
    (isAffineOpen_top _) hU (show U ≤ y ⁻¹ᵁ ⊤ by simp), IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  exact ConcreteCategory.hom_ext _ _ h

private theorem preimage_charMap_basicOpen (hU : IsAffineOpen U) (φ : Γ(Y, U) →+* A) (h : Γ(Y, U)) :
    charMap hU φ ⁻¹ᵁ Y.basicOpen h = PrimeSpectrum.basicOpen (φ h) := by
  rw [charMap, Scheme.Hom.comp_preimage, hU.fromSpec_preimage_basicOpen]
  rfl

private theorem preimage_charMap (hU : IsAffineOpen U) (φ : Γ(Y, U) →+* A) :
    charMap hU φ ⁻¹ᵁ U = ⊤ := by
  rw [charMap, Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self, Scheme.Hom.preimage_top]

end Characters

section Sampling

variable {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)} {U V : Y.Opens}

private theorem mem_basicOpen_iff (hU : IsAffineOpen U) (p : ComplexPoints y) (hp : p.Mem U)
    (f : Γ(Y, U)) : p.Mem (Y.basicOpen f) ↔ eval f p hp ≠ 0 := by
  have h1 : p.hom ⁻¹ᵁ Y.basicOpen f = PrimeSpectrum.basicOpen (eval f p hp) := by
    rw [← charMap_evalHom hU p hp, preimage_charMap_basicOpen]
    rfl
  change p.hom ⁻¹ᵁ Y.basicOpen f = ⊤ ↔ _
  rw [h1]
  constructor
  · intro h h0
    rw [h0, PrimeSpectrum.basicOpen_zero] at h
    have h2 : (⊥ : PrimeSpectrum ℂ) ∈ (⊥ : Opens (PrimeSpectrum ℂ)) := by
      rw [h]; trivial
    exact h2
  · intro h
    exact eq_top_iff.mpr fun q _ hq =>
      q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hq (isUnit_iff_ne_zero.mpr h))

open Classical in
/-- The value of a regular function at a complex point, and zero outside its domain. -/
private def sample (g : Γ(Y, U)) (p : ComplexPoints y) : ℂ := if h : p.Mem U then eval g p h else 0

private theorem sample_of_mem (g : Γ(Y, U)) {p : ComplexPoints y} (h : p.Mem U) :
    sample g p = eval g p h := dite_eq_left h

variable (𝒰 : Ultrafilter (ComplexPoints y))

/-- Regular functions on an open set containing almost all points, as germs. -/
private def sampleHom (hU : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem U) :
    Γ(Y, U) →+* GermField 𝒰 where
  toFun g := ((sample g : ComplexPoints y → ℂ) : GermField 𝒰)
  map_one' := Filter.Germ.coe_eq.mpr (hU.mono fun p hp =>
    (sample_of_mem _ hp).trans (eval_one p hp))
  map_mul' g h := Filter.Germ.coe_eq.mpr (hU.mono fun p hp => by
    change sample (g * h) p = sample g p * sample h p
    rw [sample_of_mem _ hp, sample_of_mem _ hp, sample_of_mem _ hp, eval_mul])
  map_zero' := Filter.Germ.coe_eq.mpr (hU.mono fun p hp =>
    (sample_of_mem _ hp).trans (eval_zero p hp))
  map_add' g h := Filter.Germ.coe_eq.mpr (hU.mono fun p hp => by
    change sample (g + h) p = sample g p + sample h p
    rw [sample_of_mem _ hp, sample_of_mem _ hp, sample_of_mem _ hp, eval_add])

private theorem sampleHom_constHom (hU : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem U) (c : ℂ) :
    sampleHom 𝒰 hU (constHom (y := y) U c) = (constGerm 𝒰 c : GermField 𝒰) :=
  Filter.Germ.coe_eq.mpr (hU.mono fun p hp => by rw [sample_of_mem _ hp, eval_constHom])

private theorem sampleHom_restrict (h : V ≤ U)
    (hU : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem U)
    (hV : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem V) :
    (sampleHom 𝒰 hV).comp (Y.presheaf.map (homOfLE h).op).hom = sampleHom 𝒰 hU :=
  RingHom.ext fun g => Filter.Germ.coe_eq.mpr (hV.mono fun p hp => by
    rw [sample_of_mem _ hp, sample_of_mem _ (hp.mono h)]
    exact eval_map h g p hp)

private theorem charMap_sampleHom_restrict (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (mU : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem U)
    (mV : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem V) :
    charMap hU (sampleHom 𝒰 mU) = charMap hV (sampleHom 𝒰 mV) := by
  rw [← sampleHom_restrict 𝒰 h mU mV, charMap_restrict]

/-- If the generic point given by an ultrafilter lies in an affine open `V`, then almost all points
lie in `V`, and the point is given by the germs of the regular functions on `V`. -/
private theorem exists_eq_sampleHom (hU : IsAffineOpen U)
    (mU : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem U) (hV : IsAffineOpen V)
    (θ : Γ(Y, V) →+* GermField 𝒰) (e : charMap hU (sampleHom 𝒰 mU) = charMap hV θ) :
    ∃ mV : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem V, θ = sampleHom 𝒰 mV := by
  let η : Spec (.of (GermField 𝒰)) := (⊥ : PrimeSpectrum (GermField 𝒰))
  have h1 : charMap hU (sampleHom 𝒰 mU) η ∈ U := by
    have h : η ∈ charMap hU (sampleHom 𝒰 mU) ⁻¹ᵁ U := by rw [preimage_charMap]; trivial
    exact h
  have h2 : charMap hU (sampleHom 𝒰 mU) η ∈ V := by
    have h : η ∈ charMap hV θ ⁻¹ᵁ V := by rw [preimage_charMap]; trivial
    rw [e]
    exact h
  obtain ⟨f, g, hfg, hx⟩ := exists_basicOpen_le_affine_inter hU hV _ ⟨h1, h2⟩
  have h3 : sampleHom 𝒰 mU f ≠ 0 := by
    intro h0
    have h : η ∈ charMap hU (sampleHom 𝒰 mU) ⁻¹ᵁ Y.basicOpen f := hx
    rw [preimage_charMap_basicOpen, h0, PrimeSpectrum.basicOpen_zero] at h
    exact h
  have h4 : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), sample f p ≠ 0 :=
    Ultrafilter.eventually_not.mpr fun h => h3 (Filter.Germ.coe_eq.mpr h)
  have mB : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem (Y.basicOpen f) := by
    filter_upwards [mU, h4] with p hp hf
    rw [mem_basicOpen_iff hU p hp f, ← sample_of_mem f hp]
    exact hf
  have hBV : Y.basicOpen f ≤ V := hfg ▸ Y.basicOpen_le g
  have mV : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem V := mB.mono fun p hp => hp.mono hBV
  refine ⟨mV, charMap_injective hV ?_⟩
  rw [← e, charMap_sampleHom_restrict 𝒰 hU (hU.basicOpen f) (Y.basicOpen_le f) mU mB,
    ← charMap_sampleHom_restrict 𝒰 hV (hU.basicOpen f) hBV mV mB]

end Sampling

section Compactness

variable {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)} (𝒰 : Ultrafilter (ComplexPoints y))

/-- Almost all complex points lie in one affine open. -/
private theorem exists_affine_eventually_mem [CompactSpace Y] :
    ∃ U : Y.Opens, IsAffineOpen U ∧ ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem U := by
  by_contra! h
  have hc (z : Y) : ∃ U : Y.Opens, IsAffineOpen U ∧ z ∈ U := by
    obtain ⟨U, hU, hz, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : Y.Opens))
        (x := z) trivial
    exact ⟨U, hU, hz⟩
  choose U hU hz using hc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun z => (U z : Set Y))
    (fun z => (U z).isOpen) fun z _ => Set.mem_iUnion.mpr ⟨z, hz z⟩
  have h1 : ∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), ∀ z ∈ t, ¬p.Mem (U z) :=
    (Filter.eventually_all_finset t).mpr fun z _ => h (U z) (hU z)
  obtain ⟨p, hp⟩ := h1.exists
  have h2 := ht (Set.mem_univ p.schemePoint)
  simp only [Set.mem_iUnion] at h2
  obtain ⟨z, hz, hpz⟩ := h2
  exact hp z hz ((p.schemePoint_mem_iff (U z)).mp hpz)

/-- Convergence of an ultrafilter to a complex point, tested on regular functions on affine
opens. -/
private theorem le_nhds_of_forall (z : ComplexPoints y)
    (h : ∀ (V : Y.Opens) (_ : IsAffineOpen V) (hz : z.Mem V),
      (∀ᶠ p in (𝒰 : Filter (ComplexPoints y)), p.Mem V) ∧
        ∀ g : Γ(Y, V), Tendsto (sample (y := y) g) 𝒰 (𝓝 (eval g z hz))) :
    (𝒰 : Filter (ComplexPoints y)) ≤ 𝓝 z := by
  rw [nhds_generateFrom]
  refine le_iInf₂ fun S hS => le_principal_iff.mpr ?_
  obtain ⟨hzS, V₀, g₀, T, hT, rfl⟩ := hS
  obtain ⟨hz₀, hzT⟩ := hzS
  obtain ⟨V, hV, hzV, hle⟩ := exists_isAffineOpen_mem_and_subset
    ((z.schemePoint_mem_iff V₀).mpr hz₀)
  have hzV' : z.Mem V := (z.schemePoint_mem_iff V).mp hzV
  obtain ⟨mV, hlim⟩ := h V hV hzV'
  let g := Y.presheaf.map (homOfLE (show V ≤ V₀ from hle)).op g₀
  have h1 : eval g z hzV' ∈ T := by
    rw [eval_map]
    exact hzT
  filter_upwards [mV, hlim g (hT.mem_nhds h1)] with p hp hpT
  refine ⟨hp.mono hle, ?_⟩
  rw [← eval_map (show V ≤ V₀ from hle) g₀ p hp, ← sample_of_mem _ hp]
  exact hpT

/-- Every ultrafilter on the complex points of a proper scheme has a limit. -/
private theorem exists_le_nhds [IsProper y] :
    ∃ z : ComplexPoints y, (𝒰 : Filter (ComplexPoints y)) ≤ 𝓝 z := by
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace y
  obtain ⟨U, hU, mU⟩ := exists_affine_eventually_mem 𝒰
  let S : ValuativeCommSq y :=
    { R := limitRing 𝒰
      K := GermField 𝒰
      i₁ := charMap hU (sampleHom 𝒰 mU)
      i₂ := Spec.map (CommRingCat.ofHom (constGerm 𝒰))
      commSq := ⟨by
        rw [charMap_comp hU (sampleHom 𝒰 mU)
          ((algebraMap (limitRing 𝒰) (GermField 𝒰)).comp (constGerm 𝒰))
          (sampleHom_constHom 𝒰 mU), ← Spec.map_comp]
        rfl⟩ }
  have hy : ValuativeCriterion.Existence y := by
    have h := ‹IsProper y›
    rw [IsProper.eq_valuativeCriterion] at h
    exact h.1.1.1.existence
  have := hy S
  let ℓ : Spec (.of (limitRing 𝒰)) ⟶ Y := S.commSq.lift
  have hℓ₁ : Spec.map (CommRingCat.ofHom (algebraMap (limitRing 𝒰) (GermField 𝒰))) ≫ ℓ =
      charMap hU (sampleHom 𝒰 mU) := S.commSq.fac_left
  have hℓ₂ : ℓ ≫ y = Spec.map (CommRingCat.ofHom (constGerm 𝒰)) := S.commSq.fac_right
  let z : ComplexPoints y := ⟨Spec.map (CommRingCat.ofHom (germLim 𝒰)) ≫ ℓ, by
    rw [Category.assoc, hℓ₂, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    exact ConcreteCategory.hom_ext _ _ (germLim_constGerm 𝒰)⟩
  refine ⟨z, le_nhds_of_forall 𝒰 z fun V hV hz => ?_⟩
  have hℓV : ⊤ ≤ ℓ ⁻¹ᵁ V := by
    have h1 : z.hom (IsLocalRing.closedPoint ℂ) ∈ V := (mem_iff _).mp hz
    have h2 : IsLocalRing.closedPoint (limitRing 𝒰) ∈ ℓ ⁻¹ᵁ V := by
      rw [← IsLocalRing.comap_closedPoint (germLim 𝒰)]
      exact h1
    exact ((IsLocalRing.closedPoint_mem_iff _).mp h2).ge
  let ψ := charOf ℓ hℓV
  have hψ : charMap hV ψ = ℓ := charMap_charOf hV ℓ hℓV
  obtain ⟨mV, hθ⟩ := exists_eq_sampleHom 𝒰 hU mU hV
    ((algebraMap (limitRing 𝒰) (GermField 𝒰)).comp ψ)
    (by rw [← specMap_comp_charMap, hψ, hℓ₁])
  refine ⟨mV, fun g => ?_⟩
  have h1 : z.evalHom hz = (germLim 𝒰).comp ψ := by
    apply charMap_injective hV
    rw [charMap_evalHom, ← specMap_comp_charMap, hψ]
    rfl
  have h2 : eval g z hz = germLim 𝒰 (ψ g) := congrArg (fun f => f g) h1
  have h3 : ((ψ g : limitRing 𝒰) : GermField 𝒰) = (sample g : ComplexPoints y → ℂ) :=
    congrArg (fun f => f g) hθ
  rw [h2, ← Filter.Germ.coe_tendsto, ← h3]
  exact germLim_spec 𝒰 (ψ g)

/-- **The complex points of a proper complex scheme are compact.** -/
theorem compactSpace_of_isProper (y : Y ⟶ Spec (.of ℂ)) [IsProper y] :
    CompactSpace (ComplexPoints y) :=
  ⟨isCompact_iff_ultrafilter_le_nhds.mpr fun 𝒰 _ =>
    (exists_le_nhds 𝒰).imp fun _ hz => ⟨trivial, hz⟩⟩

end Compactness

section Separation

variable {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)} {U : Y.Opens} (𝒰 : Ultrafilter (ComplexPoints y))

/-- The values of a regular function converge to its value at each point of its domain. -/
private theorem tendsto_sample {p : ComplexPoints y} (g : Γ(Y, U)) (hp : p.Mem U) :
    Tendsto (sample (y := y) g) (𝓝 p) (𝓝 (eval g p hp)) := by
  refine tendsto_nhds.mpr fun T hT h => ?_
  filter_upwards [(isOpen_basicSet U g hT).mem_nhds ⟨hp, h⟩] with q hq
  obtain ⟨hq, hqT⟩ := hq
  rw [Set.mem_preimage, sample_of_mem g hq]
  exact hqT

/-- If an ultrafilter converges to a point of an open `U`, then the germs of the regular functions
on `U` have limits, which are their values at that point. -/
private theorem exists_lift_of_le_nhds {p : ComplexPoints y}
    (hp : (𝒰 : Filter (ComplexPoints y)) ≤ 𝓝 p)
    (hpU : p.Mem U) :
    ∃ (mU : ∀ᶠ q in (𝒰 : Filter (ComplexPoints y)), q.Mem U) (ψ : Γ(Y, U) →+* limitRing 𝒰),
      (algebraMap (limitRing 𝒰) (GermField 𝒰)).comp ψ = sampleHom 𝒰 mU ∧
        (germLim 𝒰).comp ψ = p.evalHom hpU := by
  have mU : ∀ᶠ q in (𝒰 : Filter (ComplexPoints y)), q.Mem U :=
    hp ((isOpen_setOf_mem U).mem_nhds hpU)
  have h (g : Γ(Y, U)) : (sampleHom 𝒰 mU g).Tendsto (𝓝 (eval g p hpU)) :=
    Filter.Germ.coe_tendsto.mpr ((tendsto_sample g hpU).mono_left hp)
  refine ⟨mU, (sampleHom 𝒰 mU).codRestrict (limitRing 𝒰).toSubring fun g => ⟨_, h g⟩, ?_, ?_⟩
  · rfl
  · exact RingHom.ext fun g => germLim_eq 𝒰 _ (h g)

/-- **The complex points of a separated complex scheme are Hausdorff.** -/
theorem t2Space_of_isSeparated (y : Y ⟶ Spec (.of ℂ)) [IsSeparated y] :
    T2Space (ComplexPoints y) := by
  rw [t2_iff_ultrafilter]
  intro p q 𝒰 hp hq
  obtain ⟨U, hU, hpU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : Y.Opens)) (x := p.schemePoint) trivial
  obtain ⟨V, hV, hqV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : Y.Opens)) (x := q.schemePoint) trivial
  obtain ⟨mU, ψ, hψ, hψ'⟩ := exists_lift_of_le_nhds 𝒰 hp ((p.schemePoint_mem_iff U).mp hpU)
  obtain ⟨mV, φ, hφ, hφ'⟩ := exists_lift_of_le_nhds 𝒰 hq ((q.schemePoint_mem_iff V).mp hqV)
  have : Y.IsSeparated := ⟨by rw [← Limits.terminal.comp_from y]; infer_instance⟩
  have hW : IsAffineOpen (U ⊓ V) := hU.inf hV
  have mW : ∀ᶠ r in (𝒰 : Filter (ComplexPoints y)), r.Mem (U ⊓ V) := by
    filter_upwards [mU, mV] with r hr hr'
    rw [← schemePoint_mem_iff] at hr hr' ⊢
    exact ⟨hr, hr'⟩
  have e : charMap hU (sampleHom 𝒰 mU) = charMap hV (sampleHom 𝒰 mV) :=
    (charMap_sampleHom_restrict 𝒰 hU hW inf_le_left mU mW).trans
      (charMap_sampleHom_restrict 𝒰 hV hW inf_le_right mV mW).symm
  have hc {W : Y.Opens} (mW : ∀ᶠ r in (𝒰 : Filter (ComplexPoints y)), r.Mem W)
      (θ : Γ(Y, W) →+* limitRing 𝒰)
      (hθ : (algebraMap (limitRing 𝒰) (GermField 𝒰)).comp θ = sampleHom 𝒰 mW) (c : ℂ) :
      θ (constHom (y := y) W c) = constGerm 𝒰 c :=
    Subtype.ext ((RingHom.congr_fun hθ _).trans (sampleHom_constHom 𝒰 mW c))
  let S : ValuativeCommSq y :=
    { R := limitRing 𝒰
      K := GermField 𝒰
      i₁ := charMap hU (sampleHom 𝒰 mU)
      i₂ := Spec.map (CommRingCat.ofHom (constGerm 𝒰))
      commSq := ⟨by
        rw [charMap_comp hU (sampleHom 𝒰 mU)
          ((algebraMap (limitRing 𝒰) (GermField 𝒰)).comp (constGerm 𝒰))
          (sampleHom_constHom 𝒰 mU), ← Spec.map_comp]
        rfl⟩ }
  have hS : Subsingleton S.commSq.LiftStruct := IsSeparated.valuativeCriterion y S
  let ℓ₁ : S.commSq.LiftStruct :=
    { l := charMap hU ψ
      fac_left := (specMap_comp_charMap hU ψ _).trans (congrArg (charMap hU) hψ)
      fac_right := charMap_comp hU ψ _ (hc mU ψ hψ) }
  let ℓ₂ : S.commSq.LiftStruct :=
    { l := charMap hV φ
      fac_left := ((specMap_comp_charMap hV φ _).trans (congrArg (charMap hV) hφ)).trans e.symm
      fac_right := charMap_comp hV φ _ (hc mV φ hφ) }
  have h : charMap hU ψ = charMap hV φ := congrArg CommSq.LiftStruct.l (Subsingleton.elim ℓ₁ ℓ₂)
  refine ComplexPoints.ext ?_
  rw [← charMap_evalHom hU p ((p.schemePoint_mem_iff U).mp hpU), ← hψ',
    ← specMap_comp_charMap, h, specMap_comp_charMap, hφ', charMap_evalHom]

end Separation

end MathlibExt.AlgebraicGeometry.BettiKunneth
