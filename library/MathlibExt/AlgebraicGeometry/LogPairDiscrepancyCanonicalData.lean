/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.LogPairs
import MathlibExt.RingTheory.KrullDimTranscendenceDegree
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# Canonical data on a normal variety

We construct the frames of `MathlibExt.AlgebraicGeometry.LogPairs` over a perfect field.
The function field has differential rank equal to the dimension of the variety. We use the
localization rank comparisons also used in `MathlibExt.AlgebraicGeometry.Curve.ChartRingSmooth`
and compute the dimension by `Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType`. At a
codimension-one point, the maximal ideal is principal and the residue field has strictly
smaller transcendence degree. The cotangent sequence therefore bounds the number of local
generators by the generic rank, so the differentials are free there.

To control the support, choose a single differential basis on a nonempty affine open and
localize it both at the generic point and at the prime points in that open. Its top wedge
has order zero throughout the open. The complement contains only finitely many prime points.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.LogPairDiscrepancyWanted

open Module KaehlerDifferential IsLocalRing
open scoped TensorProduct

universe u

variable (k : Type u) [Field k]

/-! ### Differential rank over fields and local domains -/

-- Pass from the polynomial algebra on a separating transcendence basis to the field
-- by a localization followed by a separable algebraic extension.
open scoped IntermediateField.algebraAdjoinAdjoin in
private lemma field_rank [PerfectField k] (F : Type u) [Field F] [Algebra k F]
    [Algebra.EssFiniteType k F] : Algebra.trdeg k F = (finrank F Ω[F⁄k] : Cardinal) := by
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k F
  let A := Algebra.adjoin k (Set.range ((↑) : s → F))
  let E := IntermediateField.adjoin k (Set.range ((↑) : s → F))
  have : Algebra.IsSeparable E F := by
    unfold E
    rw [show Set.range ((↑) : s → F) = (s : Set F) from Subtype.range_coe]
    exact hsep
  have := Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial k s
  have hA : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card s) k A :=
    .of_algEquiv _ hs.1.aevalEquiv
  have := hA.isStandardSmooth
  have : Algebra.FormallyEtale A E := .of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallyEtale E F := .of_isSeparable _ _
  have : Algebra.FormallyEtale A F := .comp A E F
  have hr : Module.rank A Ω[A⁄k] = Nat.card s :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential _
  rw [← (tensorKaehlerEquivOfFormallyEtale k A F).finrank_eq, Module.finrank_baseChange,
    Module.finrank, hr, Cardinal.toNat_natCast, ← hs.cardinalMk_eq_trdeg]
  simp

-- If lifts of a residue transcendence basis exhausted the transcendence degree of R,
-- the residue map would be injective first on their polynomial algebra and then on R.
private lemma residue_rank [PerfectField k] (R : Type u) [CommRing R] [IsDomain R]
    [IsLocalRing R] [Algebra k R] [Algebra.EssFiniteType k R] (h : ¬ IsField R) :
    Algebra.trdeg k (ResidueField R) < Algebra.trdeg k R := by
  let f := IsScalarTower.toAlgHom k R (ResidueField R)
  have hf : Function.Surjective f := residue_surjective
  have : Algebra.EssFiniteType k (ResidueField R) := .of_surjective f hf
  obtain ⟨s, hs, _⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k
    (ResidueField R)
  choose v hv using fun i : s => hf i.val
  have hi : AlgebraicIndependent k (f ∘ v) := by
    rw [show f ∘ v = ((↑) : s → ResidueField R) from funext hv]
    exact hs.1
  have hv' := hi.of_comp f
  by_contra! hle
  rw [← hs.cardinalMk_eq_trdeg] at hle
  let A := Algebra.adjoin k (Set.range v)
  have : Algebra.IsAlgebraic A R :=
    (hv'.isTranscendenceBasis_of_trdeg_le_of_finite hle).isAlgebraic
  have hinj : Function.Injective (algebraMap A (ResidueField R)) := by
    intro a b hab
    obtain ⟨p, rfl⟩ := hv'.aevalEquiv.surjective a
    obtain ⟨q, rfl⟩ := hv'.aevalEquiv.surjective b
    apply congrArg hv'.aevalEquiv
    apply (algebraicIndependent_iff_injective_aeval.mp hi)
    rw [Function.comp_def, ← MvPolynomial.comp_aeval_apply, ← MvPolynomial.comp_aeval_apply]
    exact hab
  have inj : Function.Injective (residue R) := Algebra.IsAlgebraic.injective_tower_top R hinj
  exact h (isField_iff_maximalIdeal_eq.mpr (ker_residue.symm.trans
    ((RingHom.injective_iff_ker_eq_bot _).mp inj)))

private lemma fiber_bound (R : Type u) [CommRing R] [Algebra k R] [IsLocalRing R]
    [Algebra.EssFiniteType k R] (hp : (maximalIdeal R).IsPrincipal) :
    finrank (ResidueField R) (ResidueField R ⊗[R] Ω[R⁄k]) ≤
      finrank (ResidueField R) Ω[ResidueField R⁄k] + 1 := by
  let F := ResidueField R
  let g := mapBaseChange k R F
  let I := RingHom.ker (algebraMap R F)
  have hf : Function.Surjective (algebraMap R F) := residue_surjective
  have : Algebra.EssFiniteType k F :=
    .of_surjective (IsScalarTower.toAlgHom k R F) residue_surjective
  have hi : I.IsPrincipal := (show I = maximalIdeal R from ker_residue).symm ▸ hp
  let a := Submodule.IsPrincipal.generator I
  let b := kerCotangentToTensor k R F
  have he := exact_kerCotangentToTensor_mapBaseChange k R F hf
  have hker : (LinearMap.ker g).IsPrincipal := by
    let t : I := ⟨a, Submodule.IsPrincipal.generator_mem I⟩
    refine ⟨b (I.toCotangent t), le_antisymm ?_ ?_⟩
    · intro x hx
      obtain ⟨y, rfl⟩ := (he x).mp hx
      obtain ⟨z, rfl⟩ := I.toCotangent_surjective y
      have ha : Ideal.span {a} = I := Submodule.IsPrincipal.span_singleton_generator I
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (show z.val ∈ Ideal.span {a} from ha.symm ▸ z.2)
      have hz : z = r • t := Subtype.ext (hr.trans (mul_comm _ _))
      rw [hz, map_smul, map_smul, ← algebraMap_smul F r]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ((he _).mpr ⟨_, rfl⟩))
  rw [← g.finrank_range_add_finrank_ker]
  refine Nat.add_le_add (Submodule.finrank_le _) ?_
  obtain ⟨v, hv⟩ := hker.principal
  rw [hv]
  exact (finrank_span_le_card {v}).trans (by simp)

private lemma trdeg_fraction (R F : Type u) [CommRing R] [IsDomain R] [Field F]
    [Algebra k R] [Algebra k F] [Algebra R F] [IsScalarTower k R F] [IsFractionRing R F] :
    Algebra.trdeg k R = Algebra.trdeg k F := by
  have : Algebra.IsAlgebraic R F := IsLocalization.isAlgebraic F (nonZeroDivisors R)
  rw [← trdeg_add_eq k R (A := F), trdeg_eq_zero (R := R), add_zero]

private lemma rank_fraction (R F : Type u) [CommRing R] [Field F]
    [Algebra k R] [Algebra k F] [Algebra R F] [IsScalarTower k R F] [IsFractionRing R F] :
    finrank R Ω[R⁄k] = finrank F Ω[F⁄k] := by
  unfold Module.finrank
  rw [IsLocalization.rank_eq F (nonZeroDivisors R) le_rfl,
    IsLocalizedModule.rank_eq (nonZeroDivisors R) le_rfl (KaehlerDifferential.map k k R F)]

-- Lift a basis of the closed fiber. Nakayama gives spanning; the rank bound gives
-- linear independence without assuming that the module of differentials is flat.
private lemma free_of_principal_maximalIdeal [PerfectField k] (R F : Type u)
    [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field F] [Algebra k R] [Algebra k F] [Algebra R F] [IsScalarTower k R F]
    [IsFractionRing R F] [Algebra.EssFiniteType k R] [Algebra.EssFiniteType k F]
    (hp : (maximalIdeal R).IsPrincipal) (h : ¬ IsField R) : Module.Free R Ω[R⁄k] := by
  have : Algebra.EssFiniteType k (ResidueField R) :=
    .of_surjective (IsScalarTower.toAlgHom k R (ResidueField R)) residue_surjective
  have hlt := residue_rank k R h
  rw [trdeg_fraction k R F, field_rank k F, field_rank k (ResidueField R),
    Nat.cast_lt] at hlt
  let b := Module.finBasis (ResidueField R) (ResidueField R ⊗[R] Ω[R⁄k])
  choose v hv using fun i => TensorProduct.mk_surjective R Ω[R⁄k] (ResidueField R)
    residue_surjective (b i)
  have hspan := (span_eq_top_of_tmul_eq_basis v b hv).ge
  refine Module.Free.of_basis (Basis.mk (linearIndependent_of_top_le_span_of_card_le_finrank
    hspan ?_) hspan)
  rw [Fintype.card_fin, rank_fraction k R F]
  exact (fiber_bound k R hp).trans hlt

private lemma free_on_localization (A B : Type u) [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (S : Submonoid A) [IsLocalization S B]
    (hf : Module.Free (Localization S) (LocalizedModule S Ω[A⁄k])) :
    Module.Free B Ω[B⁄k] := by
  let e := IsLocalization.algEquiv S (Localization S) B
  let : Algebra (Localization S) B := e.toRingHom.toAlgebra
  have : IsScalarTower A (Localization S) B :=
    IsScalarTower.of_algebraMap_eq fun r => (e.commutes r).symm
  have : Module.Free (Localization S) (Localization S ⊗[A] Ω[A⁄k]) :=
    Module.Free.of_equiv (LocalizedModule.equivTensorProduct S Ω[A⁄k])
  have : Module.Free B (B ⊗[A] Ω[A⁄k]) := Module.Free.of_equiv
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A (Localization S) B B Ω[A⁄k])
  exact Module.Free.of_equiv
    (IsLocalizedModule.isBaseChange S B (KaehlerDifferential.map k k A B)).equiv

/-! ### Affine opens, stalks and the function field -/

open _root_.AlgebraicGeometry TopologicalSpace Order CategoryTheory
open MathlibExt.AlgebraicGeometry.LogPairs
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

variable {k} {n : ℕ} (V : NormalVariety k n)

@[instance_reducible] private def chartAlgebra (U : V.X.left.Opens) : Algebra k Γ(V.X.left, U) :=
  ((V.X.left.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp
    (globalScalarMap V.X.hom)).toAlgebra

attribute [local instance] chartAlgebra localAlgebra fractionAlgebra

private lemma chart_finite {U : V.X.left.Opens} (hU : IsAffineOpen U) :
    Algebra.FiniteType k Γ(V.X.left, U) := by
  have h := V.X.hom.finiteType_appLE (isAffineOpen_top _) hU (by simp)
  exact h.comp (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (.of k)).inv.hom
    (ConcreteCategory.bijective_of_isIso _).surjective)

private lemma chart_tower (U : V.X.left.Opens) [Nonempty U] :
    IsScalarTower k Γ(V.X.left, U) (FunctionField V) := by
  refine IsScalarTower.of_algebraMap_eq fun a => ?_
  exact (V.X.left.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤))
    (genericPoint V.X.left) (((genericPoint_spec V.X.left).mem_open_set_iff U.isOpen).mpr
      (by simpa using ‹Nonempty U›))
    (globalScalarMap V.X.hom a)).symm

private lemma stalk_tower (U : V.X.left.Opens) (x : U) :
    let := V.X.left.presheaf.algebra_section_stalk x
    IsScalarTower k Γ(V.X.left, U) (LocalRing V x.val) := by
  let := V.X.left.presheaf.algebra_section_stalk x
  refine IsScalarTower.of_algebraMap_eq fun a => ?_
  exact (V.X.left.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤))
    x.val x.property (globalScalarMap V.X.hom a)).symm

private lemma local_tower (x : V.X.left) :
    IsScalarTower k (LocalRing V x) (FunctionField V) :=
  IsScalarTower.of_algebraMap_eq fun a => ((localToField V x).commutes a).symm

private lemma ess_finite (x : V.X.left) : Algebra.EssFiniteType k (LocalRing V x) := by
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⊤) (x := x) (by trivial)
  let y : U := ⟨x, hx⟩
  let := V.X.left.presheaf.algebra_section_stalk y
  have := chart_finite V hU
  have := stalk_tower V U y
  have := hU.isLocalization_stalk y
  have : Algebra.EssFiniteType Γ(V.X.left, U) (LocalRing V x) :=
    .of_isLocalization _ (hU.primeIdealOf y).asIdeal.primeCompl
  exact .comp k Γ(V.X.left, U) _

private lemma field_finite : Algebra.EssFiniteType k (FunctionField V) :=
  ess_finite V (genericPoint V.X.left)

private lemma dim_chart [PerfectField k] {U : V.X.left.Opens} (hU : IsAffineOpen U)
    [Nonempty U] : topologicalKrullDim U = (finrank (FunctionField V) Ω[FunctionField V⁄k] :
      WithBot ℕ∞) := by
  have := chart_finite V hU
  have := chart_tower V U
  have := functionField_isFractionRing_of_isAffineOpen V.X.left U hU
  have := field_finite V
  refine (IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph).trans ?_
  change topologicalKrullDim (PrimeSpectrum Γ(V.X.left, U)) = _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k,
    trdeg_fraction k Γ(V.X.left, U) (FunctionField V), field_rank k (FunctionField V),
    Cardinal.toENat_nat]
  rfl

private lemma field_dimension [PerfectField k] :
    finrank (FunctionField V) Ω[FunctionField V⁄k] = n := by
  suffices h : (finrank (FunctionField V) Ω[FunctionField V⁄k] : WithBot ℕ∞) =
      topologicalKrullDim V.X.left by
    rw [V.dimension] at h
    exact_mod_cast h
  apply le_antisymm
  · obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
      (U := ⊤) (x := genericPoint V.X.left) (by trivial)
    let : Nonempty U := ⟨⟨_, hx⟩⟩
    rw [← dim_chart V hU]
    exact topologicalKrullDim_subspace_le _ _
  · rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints
      (α := V.X.left)), Order.krullDim_eq_iSup_coheight]
    refine iSup_le fun x => ?_
    obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by trivial)
    let : Nonempty U := ⟨⟨x, hx⟩⟩
    rw [← dim_chart V hU]
    change (coheight x : WithBot ℕ∞) ≤ topologicalKrullDim U.toScheme
    rw [topologicalKrullDim,
      Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := U.toScheme))]
    let y : U.toScheme := ⟨x, hx⟩
    exact (WithBot.coe_le_coe.mpr (coheight_eq_of_isOpenImmersion (x := y) U.ι).le).trans
      (coheight_le_krullDim y)

private lemma exists_free_chart : ∃ U : V.X.left.Opens, IsAffineOpen U ∧ Nonempty U ∧
    Module.Free Γ(V.X.left, U) Ω[Γ(V.X.left, U)⁄k] := by
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⊤) (x := genericPoint V.X.left) (by trivial)
  let : Nonempty U := ⟨⟨_, hx⟩⟩
  let A := Γ(V.X.left, U)
  have := chart_finite V hU
  have := chart_tower V U
  have := functionField_isFractionRing_of_isAffineOpen V.X.left U hU
  have : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : Module.FinitePresentation A Ω[A⁄k] := Module.finitePresentation_of_finite A _
  obtain ⟨r, hr, hfree, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    (nonZeroDivisors A) (KaehlerDifferential.map k k A (FunctionField V)) (FunctionField V)
  let W := V.X.left.basicOpen r
  have hW : Nonempty W := by
    apply Set.Nonempty.to_subtype
    by_contra h
    exact nonZeroDivisors.ne_zero hr ((basicOpen_eq_bot_iff r).mp
      ((Opens.not_nonempty_iff_eq_bot W).mp h))
  refine ⟨W, hU.basicOpen r, hW, ?_⟩
  have := hU.isLocalization_basicOpen r
  have : IsScalarTower k A Γ(V.X.left, W) := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    let i := homOfLE (V.X.left.basicOpen_le r)
    let j := homOfLE (le_top : U ≤ ⊤)
    exact ConcreteCategory.congr_hom (V.X.left.presheaf.map_comp j.op i.op)
      (globalScalarMap V.X.hom a)
  exact free_on_localization k A Γ(V.X.left, W) (.powers r) hfree

private lemma local_free [PerfectField k] (p : PrimePoint V) :
    Module.Free (LocalRing V p.val) Ω[LocalRing V p.val⁄k] := by
  let R := LocalRing V p.val
  have hdim : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le p.property.le
  have : Ring.DimensionLEOne R := ⟨fun {I} =>
    Ring.krullDimLE_one_iff_of_isPrime_bot.mp hdim I⟩
  have : IsIntegrallyClosed R := V.normal p.val
  have : IsDedekindDomain R := (isDedekindDomain_iff R (FunctionField V)).mpr
    ⟨inferInstance, inferInstance, inferInstance, fun h =>
      IsIntegrallyClosed.algebraMap_eq_of_integral h⟩
  have hn : ¬ IsField R := by
    intro h
    have hz := ringKrullDim_stalk_eq_coheight (X := V.X.left) (x := p.val)
    have hzero : ringKrullDim R = 0 := by let := h.toField; simp
    rw [hz, p.property] at hzero
    exact one_ne_zero hzero
  have := ess_finite V p.val
  have := field_finite V
  have := local_tower V p.val
  exact free_of_principal_maximalIdeal k R (FunctionField V)
    (maximalIdeal_isPrincipal_of_isDedekindDomain R) hn

/-! ### Top wedges and compatible frames -/

private def topBasis {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Basis (Fin n) R M) : Basis Unit R (⋀[R]^n M) :=
  (b.exteriorPower n).reindex (Classical.choice (Finite.card_eq.mp (by
    rw [Set.powersetCard.card, Nat.card_fin, Nat.choose_self]
    simp)))

private lemma tower_map (A B F : Type u) [CommRing A] [CommRing B] [CommRing F]
    [Algebra k A] [Algebra k B] [Algebra k F] [Algebra A B] [Algebra B F] [Algebra A F]
    [IsScalarTower k A B] [IsScalarTower k A F] [IsScalarTower k B F] [IsScalarTower A B F]
    (w : Ω[A⁄k]) : KaehlerDifferential.map k k A F w =
      KaehlerDifferential.map k k B F (KaehlerDifferential.map k k A B w) := by
  suffices KaehlerDifferential.map k k A F =
      ((KaehlerDifferential.map k k B F).restrictScalars A).comp
        (KaehlerDifferential.map k k A B) from LinearMap.congr_fun this w
  apply Derivation.liftKaehlerDifferential_unique
  ext a
  change KaehlerDifferential.map k k A F (D k A a) =
    KaehlerDifferential.map k k B F (KaehlerDifferential.map k k A B (D k A a))
  rw [map_D, map_D, map_D, IsScalarTower.algebraMap_apply A B F]

private def frameOfBasis (p : PrimePoint V)
    (b : Basis (Fin n) (LocalRing V p.val) Ω[LocalRing V p.val⁄k]) : CanonicalFrame V p := by
  letI := local_tower V p.val
  let R := LocalRing V p.val
  let F := FunctionField V
  let c := b.ofIsLocalizedModule F (nonZeroDivisors R) (KaehlerDifferential.map k k R F)
  refine ⟨topBasis b, topBasis c, ?_⟩
  have h : ⇑c = differentialMap (localToField V p.val) ∘ b := by
    funext i
    exact Basis.ofIsLocalizedModule_apply F (nonZeroDivisors R)
      (KaehlerDifferential.map k k R F) b i
  simp only [topBasis, Basis.reindex_apply, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, h, localTopMap, ExteriorAlgebra.powMapₛₗ_ιMulti]
  rfl

private lemma frame_exists [PerfectField k] (p : PrimePoint V) : Nonempty (CanonicalFrame V p) := by
  have := local_tower V p.val
  have := local_free V p
  have := ess_finite V p.val
  exact ⟨frameOfBasis V p (Module.finBasisOfFinrankEq _ _
    ((rank_fraction k (LocalRing V p.val) (FunctionField V)).trans (field_dimension V)))⟩

private lemma frames_on_chart [PerfectField k] (U : V.X.left.Opens) (hU : IsAffineOpen U)
    [Nonempty U] (hf : Module.Free Γ(V.X.left, U) Ω[Γ(V.X.left, U)⁄k]) :
    ∃ η : RationalTopForms V, η ≠ 0 ∧ ∀ p : PrimePoint V, p.val ∈ U →
      ∃ b : CanonicalFrame V p, b.rationalBasis () = η := by
  let A := Γ(V.X.left, U)
  let F := FunctionField V
  have := chart_finite V hU
  have := chart_tower V U
  have := functionField_isFractionRing_of_isAffineOpen V.X.left U hU
  let b := Module.finBasisOfFinrankEq A Ω[A⁄k]
    ((rank_fraction k A F).trans (field_dimension V))
  let c := topBasis (b.ofIsLocalizedModule F (nonZeroDivisors A)
    (KaehlerDifferential.map k k A F))
  refine ⟨c (), c.ne_zero (), fun p hp => ?_⟩
  let y : U := ⟨p.val, hp⟩
  let R := LocalRing V p.val
  let := V.X.left.presheaf.algebra_section_stalk y
  have := stalk_tower V U y
  have := local_tower V p.val
  have := functionField_isScalarTower V.X.left U y
  have := hU.isLocalization_stalk y
  let b' := b.ofIsLocalizedModule R (hU.primeIdealOf y).asIdeal.primeCompl
    (KaehlerDifferential.map k k A R)
  refine ⟨frameOfBasis V p b', ?_⟩
  suffices b'.ofIsLocalizedModule F (nonZeroDivisors R) (KaehlerDifferential.map k k R F) =
      b.ofIsLocalizedModule F (nonZeroDivisors A) (KaehlerDifferential.map k k A F) from
    congrArg (fun d => topBasis d ()) this
  ext i
  simp only [b', Basis.ofIsLocalizedModule_apply]
  exact (tower_map A R F (b i)).symm

private lemma has_data [PerfectField k] : Nonempty (CanonicalData V) := by
  obtain ⟨U, hU, hne, hf⟩ := exists_free_chart V
  obtain ⟨η, hη, he⟩ := frames_on_chart V U hU hf
  have h (p : PrimePoint V) : ∃ b : CanonicalFrame V p, p.val ∈ U → b.rationalBasis () = η := by
    by_cases hp : p.val ∈ U
    · obtain ⟨b, hb⟩ := he p hp
      exact ⟨b, fun _ => hb⟩
    exact ⟨Classical.choice (frame_exists V p), fun h => (hp h).elim⟩
  choose frames hframes using h
  refine ⟨{ form := η, nonzero := hη, frames := frames, finite := ?_ }⟩
  let Z := (U : Set V.X.left)ᶜ
  have hZ : IsClosed Z := U.isOpen.isClosed_compl
  have : QuasiSober Z := hZ.isClosedEmbedding_subtypeVal.quasiSober
  have hz : closure Z ≠ Set.univ := by
    rw [hZ.closure_eq]
    obtain ⟨x, hx⟩ := hne
    exact fun e => (show x ∈ Z from e.symm ▸ Set.mem_univ x) hx
  have hfin := NoetherianSpace.finite_coheight_one_of_closure_ne_univ hz
  refine (hfin.preimage (f := fun p : PrimePoint V => p.val) Subtype.val_injective.injOn).subset ?_
  intro p hp
  refine ⟨fun hmem => hp ?_, p.property⟩
  unfold canonicalCoefficient
  rw [← hframes p hmem, Basis.repr_self, Finsupp.single_eq_same, Scheme.ord_one]
  rfl

/-- Canonical data on a normal variety: for a field $k$ of characteristic zero and a normal variety
$V$ of dimension $n$ over $k$ (integral, Noetherian, separated, locally of finite type and
quasi-compact, with integrally closed local rings), canonical data on $V$ (recording that $k$ is
perfect): a nonzero rational top form together with, at every codimension-one point $p$, a basis of
the top Kähler forms of the local ring at $p$ and its image basis of the rational top forms, such
that the orders of the form in these bases are nonzero at only finitely many points. -/
public def canonical_data (k : Type u) [Field k] [CharZero k]
    (n : ℕ) (V : NormalVariety k n) : CanonicalData V :=
  Classical.choice (has_data V)

end WantedExt.AlgebraicGeometry.LogPairDiscrepancyWanted
