/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.KrullDimension
public import MathlibExt.AlgebraicGeometry.Variety
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import MathlibExt.RingTheory.Flat.GenericFlatness
import MathlibExt.RingTheory.Ideal.IntegralKrullDim

/-! # Dimension of fibres of a dominant map of varieties -/

namespace WantedExt.AlgebraicGeometry.FibreDimension

open _root_.AlgebraicGeometry CategoryTheory

universe u

section Dimension

variable (k : Type u) [Field k]

-- Dropping one variable from a rational point leaves a rational point. The polynomial
-- height formula then adds one both to its codimension and to the ambient dimension.
private lemma height_of_rational_point (σ : Type) [Finite σ] (f : MvPolynomial σ k →ₐ[k] k) :
    ((RingHom.ker f).height : WithBot ℕ∞) = ringKrullDim (MvPolynomial σ k) := by
  induction σ using Finite.induction_empty_option with
  | of_equiv e ih =>
    let g := (MvPolynomial.renameEquiv k e).symm
    rw [ringKrullDim_eq_of_ringEquiv g.toRingEquiv,
      ← g.symm.toRingEquiv.height_comap (RingHom.ker f)]
    exact ih (f.comp g.symm.toAlgHom)
  | h_empty =>
    have h := Ideal.height_le_ringKrullDim_of_ne_top (RingHom.ker_isPrime f).ne_top
    refine le_antisymm h ?_
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, Nat.card_of_isEmpty, Nat.cast_zero, add_zero]
    exact WithBot.coe_le_coe.mpr (show (0 : ℕ∞) ≤ (RingHom.ker f).height from bot_le)
  | @h_option σ _ ih =>
    let g := MvPolynomial.optionEquivLeft k σ
    let p := f.comp g.symm.toAlgHom
    have hm : (RingHom.ker p).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective p fun a => ⟨algebraMap k _ a, p.commutes a⟩
    rw [ringKrullDim_eq_of_ringEquiv g.toRingEquiv,
      ← g.symm.toRingEquiv.height_comap (RingHom.ker f),
      Polynomial.ringKrullDim_of_isNoetherianRing]
    change ((RingHom.ker p).height : WithBot ℕ∞) = _
    rw [Polynomial.height_eq_height_add_one ((RingHom.ker p).under (MvPolynomial σ k)),
      WithBot.coe_add, WithBot.coe_one, ← ih (p.comp Polynomial.CAlgHom)]
    rfl

-- Noether normalization allows us to lift the full height at the contracted point
-- by going down, since the polynomial ring is integrally closed.
private lemma height_of_maximal [IsAlgClosed k] {B : Type u} [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] (m : Ideal B) [m.IsMaximal] :
    (m.height : WithBot ℕ∞) = ringKrullDim B := by
  obtain ⟨n, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k B
  let A := MvPolynomial (Fin n) k
  let : Algebra A B := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hint⟩
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have hmax := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := A) m
  obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k hmax
  have hx' : m.under A = RingHom.ker (MvPolynomial.aeval (R := k) x) := by
    rw [hx]; ext; simp
  refine le_antisymm (Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top') ?_
  rw [ringKrullDim_eq_of_integral_of_injective (A := A) (B := B) hinj,
    ← height_of_rational_point k (Fin n) (MvPolynomial.aeval x), ← hx',
    Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (m.under A) m]
  exact WithBot.coe_le_coe.mpr le_self_add

end Dimension

open Order Topology Filter

section ClosedPoints

variable (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType π]

include π in
private lemma coheight_in_chart {B : CommRingCat.{u}} (i : Spec B ⟶ X) [IsOpenImmersion i]
    (x : Spec B) (hx : i x ∈ closedPoints X) :
    (coheight (i x) : WithBot ℕ∞) = ringKrullDim B := by
  have : Nonempty (Spec B) := ⟨x⟩
  have : IsDomain B := (affine_isIntegral_iff B).mp (isIntegral_of_isOpenImmersion i)
  have hm : x.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp
    (preimage_closedPoints_subset i.isOpenEmbedding.injective i.continuous hx)
  obtain ⟨g, hg⟩ := Spec.map_surjective (i ≫ π)
  have h : LocallyOfFiniteType (Spec.map g) := by rw [hg]; infer_instance
  have hft : g.hom.FiniteType := HasRingHomProperty.Spec_iff.mp h
  let : Algebra k B := g.hom.toAlgebra
  have : Algebra.FiniteType k B := hft
  rw [coheight_eq_of_isOpenImmersion i, ← idealHeight_eq_coheight B]
  exact height_of_maximal k x.asIdeal

-- The intersection of any two nonempty affine charts contains a closed point. Its
-- coheight computes both dimensions, so we can measure the whole scheme in either chart.
include π in
private lemma dim_eq_coheight_closed (z : X) (hz : IsClosed {z}) :
    topologicalKrullDim X = coheight z := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace π
  rw [topologicalKrullDim, krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))]
  refine le_antisymm ?_ (coheight_le_krullDim z)
  rw [krullDim_eq_iSup_coheight]
  refine iSup_le fun x => ?_
  obtain ⟨A, i, hi, ⟨a, rfl⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show x ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨B, j, hj, ⟨b, rfl⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show z ∈ (⊤ : X.Opens) from trivial)
  have hi' := i.isOpenEmbedding.isOpen_range
  have hj' := j.isOpenEmbedding.isOpen_range
  obtain ⟨_, ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩, hc⟩ := nonempty_inter_closedPoints
    (nonempty_preirreducible_inter hi' hj' ⟨_, a, rfl⟩ ⟨_, b, rfl⟩)
    (hi'.inter hj').isLocallyClosed
  calc
    (coheight (i a) : WithBot ℕ∞) = a.asIdeal.height := by
      rw [coheight_eq_of_isOpenImmersion i, idealHeight_eq_coheight]
    _ ≤ ringKrullDim A := Ideal.height_le_ringKrullDim_of_ne_top a.isPrime.ne_top
    _ = coheight (i c) := (coheight_in_chart k π i c hc).symm
    _ = ringKrullDim B := by
      rw [← hd] at hc ⊢
      exact coheight_in_chart k π j d hc
    _ = coheight (j b) := (coheight_in_chart k π j b hz).symm

end ClosedPoints

section Charts

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

private lemma affine_charts [LocallyOfFiniteType f] (x : X) :
    ∃ (A B : CommRingCat.{u}) (i : Spec B ⟶ X) (j : Spec A ⟶ Y) (g : A ⟶ B),
      IsOpenImmersion i ∧ IsOpenImmersion j ∧ x ∈ Set.range i ∧
        i ≫ f = Spec.map g ≫ j ∧ g.hom.FiniteType := by
  obtain ⟨A, j, hj, hx, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show f x ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨B, i, hi, hxi, hs⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show x ∈ f ⁻¹ᵁ j.opensRange from hx)
  have h : Set.range (i ≫ f) ⊆ Set.range j := by
    rintro _ ⟨b, rfl⟩
    exact hs ⟨b, rfl⟩
  obtain ⟨g, hg⟩ := Spec.map_surjective (IsOpenImmersion.lift j (i ≫ f) h)
  have he : i ≫ f = Spec.map g ≫ j := by rw [hg, IsOpenImmersion.lift_fac]
  have : LocallyOfFiniteType (Spec.map g ≫ j) := by rw [← he]; infer_instance
  exact ⟨A, B, i, j, g, hi, hj, hxi, he,
    HasRingHomProperty.Spec_iff.mp (locallyOfFiniteType_of_comp (Spec.map g) j)⟩

variable {A B : CommRingCat.{u}} (i : Spec B ⟶ X) (j : Spec A ⟶ Y) (g : A ⟶ B)

private lemma chart_apply (h : i ≫ f = Spec.map g ≫ j) (b : Spec B) :
    f (i b) = j (Spec.map g b) := by
  rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]

-- Over a maximal ideal p, every prime of B/pB contracts to p. Thus its spectrum
-- embeds in the fibre, which suffices for the lower bound even if X is not affine.
private lemma quotient_dim_le [IsOpenImmersion i] (h : i ≫ f = Spec.map g ≫ j) (p : Spec A)
    (hp : p.asIdeal.IsMaximal) :
    ringKrullDim (B ⧸ p.asIdeal.map g.hom) ≤ topologicalKrullDim (f.fiber (j p)) := by
  let I := p.asIdeal.map g.hom
  let q := PrimeSpectrum.comap (Ideal.Quotient.mk I)
  have hq : ∀ t, Spec.map g (q t) = p := by
    intro t
    apply PrimeSpectrum.ext
    refine (hp.eq_of_le (Spec.map g (q t)).isPrime.ne_top ?_).symm
    change p.asIdeal ≤ (q t).asIdeal.comap g.hom
    rw [← Ideal.map_le_iff_le_comap]
    intro a ha
    change Ideal.Quotient.mk I a ∈ t.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact t.asIdeal.zero_mem
  let e : PrimeSpectrum (B ⧸ I) → f ⁻¹' {j p} := fun t =>
    ⟨i (q t), (chart_apply f i j g h (q t)).trans (congrArg j (hq t))⟩
  have he : IsInducing e := IsInducing.subtypeVal.of_comp_iff.mp <|
    i.isOpenEmbedding.isInducing.comp
      (PrimeSpectrum.comap_isInducing_of_surjective _ _ Ideal.Quotient.mk_surjective)
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    (f.fiberHomeo (j p)).isHomeomorph.topologicalKrullDim_eq]
  exact he.topologicalKrullDim_le

private lemma coheight_le_add_fiber [IsLocallyNoetherian Y] [LocallyOfFiniteType f]
    (x : X) (hx : IsClosed {f x}) :
    (coheight x : WithBot ℕ∞) ≤ coheight (f x) + topologicalKrullDim (f.fiber (f x)) := by
  obtain ⟨A, B, i, j, g, hi, hj, ⟨b, rfl⟩, h, hft⟩ := affine_charts f x
  let p := Spec.map g b
  have he : f (i b) = j p := chart_apply f i j g h b
  rw [he] at hx ⊢
  have hp : p.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp
    (preimage_closedPoints_subset j.isOpenEmbedding.injective j.continuous hx)
  have : IsNoetherianRing A := isLocallyNoetherian_Spec.mp
    (LocallyOfFiniteType.isLocallyNoetherian j)
  let : Algebra A B := g.hom.toAlgebra
  have : Algebra.FiniteType A B := hft
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  have : b.asIdeal.IsPrime := b.isPrime
  have : b.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  let I := p.asIdeal.map g.hom
  have hm : (b.asIdeal.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
      rw [Ideal.mk_ker]; exact Ideal.map_comap_le)
  rw [coheight_eq_of_isOpenImmersion i, coheight_eq_of_isOpenImmersion j,
    ← idealHeight_eq_coheight B, ← idealHeight_eq_coheight A]
  calc
    (b.asIdeal.height : WithBot ℕ∞) ≤
        ↑(p.asIdeal.height + (b.asIdeal.map (Ideal.Quotient.mk I)).height) :=
      WithBot.coe_le_coe.mpr (Ideal.height_le_height_add_of_liesOver p.asIdeal b.asIdeal)
    _ ≤ _ := by
      rw [WithBot.coe_add]
      exact add_le_add le_rfl ((Ideal.height_le_ringKrullDim_of_ne_top hm.ne_top).trans
        (quotient_dim_le f i j g h p hp))

end Charts

section Generic

-- After one localization on the base, going down gives a bound at *every* prime
-- of the source above the resulting principal open, not just at closed points.
private lemma generic_height_le {A B : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [CommRing B] [Algebra A B] [Algebra.FiniteType A B] :
    ∃ a : A, a ≠ 0 ∧ ∀ q : Ideal B, q.IsPrime → algebraMap A B a ∉ q →
      (q.under A).height ≤ q.height := by
  obtain ⟨a, ha, hflat⟩ := Module.Flat.exists_ne_zero_flat_localization_tensorProduct
    (A := A) (B := B) (M := B)
  let S := Submonoid.powers (algebraMap A B a)
  let C := Localization S
  have : Module.Flat A C :=
    (Module.Flat.equiv_iff ((TensorProduct.rid B C).restrictScalars A)).mp hflat
  have : Algebra.HasGoingDown A C := Algebra.HasGoingDown.of_flat
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  have : IsNoetherianRing C := IsLocalization.isNoetherianRing S C inferInstance
  refine ⟨a, ha, fun q hq h => ?_⟩
  have hd : Disjoint (S : Set B) (q : Set B) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr h
  let Q := q.map (algebraMap B C)
  have : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint S C q hq hd
  have hu : Q.under A = q.under A := by
    rw [← Ideal.under_under (B := B), IsLocalization.under_map_of_isPrime_disjoint S C hq hd]
  calc
    (q.under A).height = (Q.under A).height := by rw [hu]
    _ ≤ Q.height := by
      rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (Q.under A) Q]
      exact le_self_add
    _ = q.height := IsLocalization.height_map_of_disjoint S q hd

variable {X Y : Scheme.{u}}

private lemma generic_mem_open [IrreducibleSpace Y] {U : Set Y} (ho : IsOpen U)
    (hn : U.Nonempty) : genericPoint Y ∈ U := by
  obtain ⟨y, hy⟩ := hn
  exact (genericPoint_specializes y).mem_open ho hy

variable (f : X ⟶ Y) [LocallyOfFiniteType f] [IsLocallyNoetherian Y]

private lemma local_coheight_bound [IsIntegral Y] (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ᶠ y in 𝓝 (genericPoint Y),
      ∀ t ∈ U, f t = y → coheight y ≤ coheight t := by
  obtain ⟨A, B, i, j, g, hi, hj, hx, he, hft⟩ := affine_charts f x
  have : Nonempty (Spec A) := ⟨Spec.map g hx.choose⟩
  have : IsDomain A := (affine_isIntegral_iff A).mp (isIntegral_of_isOpenImmersion j)
  have : IsNoetherianRing A := isLocallyNoetherian_Spec.mp
    (LocallyOfFiniteType.isLocallyNoetherian j)
  let : Algebra A B := g.hom.toAlgebra
  have : Algebra.FiniteType A B := hft
  obtain ⟨a, ha, h⟩ := generic_height_le (A := A) (B := B)
  let D : Set (Spec A) := (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A))
  have ho : IsOpen (j '' D) := j.isOpenEmbedding.isOpenMap _ (PrimeSpectrum.basicOpen a).isOpen
  have hn : (j '' D).Nonempty := by
    refine Set.Nonempty.image j ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    exact ha
  refine ⟨Set.range i, i.isOpenEmbedding.isOpen_range, hx, ?_⟩
  filter_upwards [ho.mem_nhds (generic_mem_open ho hn)] with y hy
  rintro _ ⟨b, rfl⟩ rfl
  rw [chart_apply f i j g he] at hy ⊢
  obtain ⟨p, hp, heq⟩ := hy
  obtain rfl := j.isOpenEmbedding.injective heq
  rw [coheight_eq_of_isOpenImmersion i, coheight_eq_of_isOpenImmersion j,
    ← idealHeight_eq_coheight B, ← idealHeight_eq_coheight A]
  exact h b.asIdeal b.isPrime hp

-- Compactness makes the bound simultaneous on the whole fibre: intersect the
-- finitely many neighbourhoods of the generic point from a finite source cover.
private lemma generic_coheight_bound [IsIntegral Y] [CompactSpace X] :
    ∀ᶠ y in 𝓝 (genericPoint Y), ∀ t : X, f t = y → coheight y ≤ coheight t := by
  choose U ho hm h using local_coheight_bound f
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hm x⟩)
  have h' : ∀ᶠ y in 𝓝 (genericPoint Y), ∀ x ∈ s, ∀ t ∈ U x,
      f t = y → coheight y ≤ coheight t :=
    (eventually_all_finset s).mpr fun x _ => h x
  filter_upwards [h'] with y hy t ht
  obtain ⟨x, hx, htx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ t))
  exact hy x hx t htx ht

-- A constructible set is constant near the generic point in the sense of membership.
omit [IsLocallyNoetherian Y] in
private lemma constructible_at_generic [IrreducibleSpace Y] {s : Set Y} (hs : IsConstructible s) :
    ∀ᶠ y in 𝓝 (genericPoint Y), y ∈ s ↔ genericPoint Y ∈ s := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact U ho _ =>
    by_cases h : (genericPoint Y) ∈ U
    · filter_upwards [ho.mem_nhds h] with y hy using iff_of_true hy h
    · exact Eventually.of_forall fun y => iff_of_false
        (fun hy => h (generic_mem_open ho ⟨y, hy⟩)) h
  | union _ _ _ _ h₁ h₂ =>
    filter_upwards [h₁, h₂] with y hy₁ hy₂ using or_congr hy₁ hy₂
  | compl _ _ h =>
    filter_upwards [h] with y hy using not_congr hy

private lemma generic_in_image [IrreducibleSpace X] [IrreducibleSpace Y]
    [CompactSpace X] [CompactSpace Y] [IsDominant f] :
    ∀ᶠ y in 𝓝 (genericPoint Y), y ∈ Set.range f := by
  have hg := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, f.denseRange.closure_range] at hg
  have h : IsConstructible (Set.range f) := by
    rw [← Set.image_univ]
    exact f.isConstructible_image .univ
  exact (constructible_at_generic h).mono fun _ hy =>
    hy.mpr ⟨genericPoint X, hg.eq (genericPoint_spec Y)⟩

end Generic

-- In the specialization order, the fibre inclusion preserves strict chains. A
-- chain in the fibre ending at t therefore contributes its length to the height
-- of t in X, while the coheight of t in X accounts for the base dimension.
private lemma add_fiber_le {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y) [Nonempty (f.fiber y)]
    (h : ∀ t : X, f t = y → coheight y ≤ coheight t) :
    (coheight y : WithBot ℕ∞) + topologicalKrullDim (f.fiber y) ≤ topologicalKrullDim X := by
  have : Nonempty X := Nonempty.map (f.fiberι y) inferInstance
  have hs : StrictMono (f.fiberι y) := by
    intro a b hab
    rw [lt_iff_le_not_ge, Scheme.le_iff_specializes, Scheme.le_iff_specializes,
      (f.fiberι y).isEmbedding.isInducing.specializes_iff,
      (f.fiberι y).isEmbedding.isInducing.specializes_iff]
    exact lt_iff_le_not_ge.mp hab
  rw [topologicalKrullDim, topologicalKrullDim,
    krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := f.fiber y)),
    krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    krullDim_eq_iSup_height_of_nonempty, krullDim_eq_iSup_height_add_coheight_of_nonempty,
    ← WithBot.coe_add, WithBot.coe_le_coe, ENat.add_iSup]
  refine iSup_le fun t => le_iSup_of_le (f.fiberι y t) ?_
  rw [add_comm]
  exact add_le_add (height_le_height_apply_of_strictMono _ hs t)
    (h _ (f.fiberHomeo y t).property)

private lemma integral_variety (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (CommRingCat.of k))] [IsVariety k X] [IrreducibleSpace X] : IsIntegral X := by
  have : Subsingleton (Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : IsReduced X := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian
    (X ↘ Spec (CommRingCat.of k))
  exact isIntegral_of_irreducibleSpace_of_isReduced X

/-- **Theorem on the dimension of fibres.** Let `k` be an algebraically closed field and
let `φ : W ⟶ V` be a dominant morphism over `k` of irreducible varieties. The varieties
are separated, geometrically reduced and of finite type over `k`.

For every closed point `P` of `V` in the image of `φ`, the fibre has dimension at least
`dim W - dim V`. There is a nonempty open subset of `V` such that for every closed point
in it, the fibre is nonempty and has dimension exactly `dim W - dim V`. Here dimension
means the topological Krull dimension of the whole scheme fibre, not the dimension of
each of its components separately. The comparisons are written additively, without
subtracting in the extended dimension type.

Source: J. S. Milne, *Algebraic Geometry*, v5.10 (2008), Theorem 10.9(b), pp. 155–156,
https://www.jmilne.org/math/CourseNotes/AG510.pdf. -/
public theorem dimension_of_fibres (k : Type u) [Field k] [IsAlgClosed k]
    (W V : Scheme.{u}) [W.Over (Spec (CommRingCat.of k))] [V.Over (Spec (CommRingCat.of k))]
    [IsVariety k W] [IsVariety k V] [IrreducibleSpace W] [IrreducibleSpace V]
    (φ : W ⟶ V) [φ.IsOver (Spec (CommRingCat.of k))] [IsDominant φ] :
    (∀ P : V, IsClosed ({P} : Set V) → P ∈ Set.range (fun w : W => φ w) →
      topologicalKrullDim W ≤ topologicalKrullDim V + topologicalKrullDim (φ.fiber P)) ∧
    ∃ U : Set V, IsOpen U ∧ U.Nonempty ∧ ∀ P ∈ U, IsClosed ({P} : Set V) →
      Nonempty (φ.fiber P) ∧
        topologicalKrullDim W = topologicalKrullDim V + topologicalKrullDim (φ.fiber P) := by
  let S := Spec (CommRingCat.of k)
  have : IsIntegral W := integral_variety k W
  have : IsIntegral V := integral_variety k V
  have : LocallyOfFiniteType (φ ≫ V ↘ S) := by
    rw [comp_over φ S]
    infer_instance
  have : LocallyOfFiniteType φ := locallyOfFiniteType_of_comp φ (V ↘ S)
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (V ↘ S)
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace (W ↘ S)
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (W ↘ S)
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (V ↘ S)
  have lower (P : V) (hP : IsClosed {P}) (h : P ∈ Set.range φ) :
      topologicalKrullDim W ≤ topologicalKrullDim V + topologicalKrullDim (φ.fiber P) := by
    obtain ⟨w, hw⟩ := h
    obtain ⟨x, rfl : φ x = P, hx⟩ := nonempty_inter_closedPoints
      (Z := φ ⁻¹' {P}) ⟨w, hw⟩ (hP.preimage φ.continuous).isLocallyClosed
    rw [dim_eq_coheight_closed k (W ↘ S) x hx, dim_eq_coheight_closed k (V ↘ S) (φ x) hP]
    exact coheight_le_add_fiber φ x hP
  refine ⟨lower, ?_⟩
  obtain ⟨U, hU, ho, hg⟩ := mem_nhds_iff.mp ((generic_in_image φ).and (generic_coheight_bound φ))
  refine ⟨U, ho, ⟨_, hg⟩, fun P hP hc => ?_⟩
  obtain ⟨hmem, hb⟩ := hU hP
  have hn : Nonempty (φ.fiber P) := by
    obtain ⟨x, rfl⟩ := hmem
    exact ⟨φ.asFiber x⟩
  refine ⟨hn, le_antisymm (lower P hc hmem) ?_⟩
  rw [dim_eq_coheight_closed k (V ↘ S) P hc]
  exact add_fiber_le φ P hb

end WantedExt.AlgebraicGeometry.FibreDimension
