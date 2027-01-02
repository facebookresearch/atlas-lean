/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.LogPairDiscrepancyCanonicalData
import MathlibExt.AlgebraicGeometry.Group.SchemeTangentSpace

/-!
# Canonical comparison on birational models of log pairs

Let $P$ be a log pair on $X$ over a field $k$ of characteristic zero. Every proper birational
$k$-morphism $W \to X$ from a normal variety of the same dimension admits `BirationalData`:
the function-field isomorphism is the generic stalk map, and the canonical form on $W$ is the
nonzero pullback of the form of $P$. Its divisor has finite support.

## References

* [R. Hartshorne, *Algebraic Geometry*
  (II.6)][hartshorne1977algebraicGeometry] (not read; unverified).
* [J. Kollár and S. Mori, *Birational Geometry of Algebraic Varieties*
  (§2.3)][kollarMori1998birationalGeometry] (not read; unverified).
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.LogPairDiscrepancyWanted

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace
open MathlibExt.AlgebraicGeometry.BirationalResolution
open MathlibExt.AlgebraicGeometry.LogPairs

universe u

private theorem generic_stalk {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) (hf : IsBirationalMorphism f) :
    f (genericPoint Y) = genericPoint X ∧ IsIso (f.stalkMap (genericPoint Y)) := by
  obtain ⟨e, he⟩ := hf
  have hne : Nonempty e.source := e.dense_source.nonempty.to_subtype
  have hres : IsOpenImmersion (e.source.ι ≫ f) := by
    rw [← he, Category.comp_id]
    infer_instance
  let y := genericPoint e.source.toScheme
  have hy : e.source.ι y = genericPoint Y := genericPoint_eq_of_isOpenImmersion e.source.ι
  rw [← hy]
  refine ⟨genericPoint_eq_of_isOpenImmersion (e.source.ι ≫ f), ?_⟩
  have hcomp : IsIso (f.stalkMap (e.source.ι y) ≫ e.source.ι.stalkMap y) := by
    rw [← Scheme.Hom.stalkMap_comp]
    exact (IsOpenImmersion.iff_isIso_stalkMap.mp hres).2 y
  exact IsIso.of_isIso_comp_right _ (e.source.ι.stalkMap y)

variable {k : Type u} [Field k] {n : ℕ} {V W : NormalVariety k n}

private theorem stalk_commutes (f : W.X ⟶ V.X) (x : W.X.left) (y : V.X.left)
    (h : f.left x = y) (a : k) :
    (eqToHom (congrArg V.X.left.presheaf.stalk h.symm) ≫ f.left.stalkMap x).hom
      (localScalar V y a) = localScalar W x a := by
  subst y
  exact DFunLike.congr_fun (Scheme.stalkMap_comp_stalkAlgebraMap f x) a

attribute [local instance] fractionAlgebra

private theorem exists_fieldIso (f : W.X ⟶ V.X)
    (h : f.left (genericPoint W.X.left) = genericPoint V.X.left)
    (hs : IsIso (f.left.stalkMap (genericPoint W.X.left))) :
    ∃ e : FunctionField V ≃ₐ[k] FunctionField W, e.toRingHom = (genericMap f h).hom := by
  let g : FunctionField V →ₐ[k] FunctionField W :=
    { (genericMap f h).hom with commutes' := stalk_commutes f _ _ h }
  have hg : IsIso (genericMap f h) := by unfold genericMap; infer_instance
  exact ⟨AlgEquiv.ofBijective g (ConcreteCategory.bijective_of_isIso (genericMap f h)), rfl⟩

private theorem differential_leftInverse {R S : Type u} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (e : R ≃ₐ[k] S) :
    Function.LeftInverse (differentialMap e.symm.toAlgHom) (differentialMap e.toAlgHom) := by
  intro x
  have hx : x ∈ Submodule.span R (Set.range (KaehlerDifferential.D k R)) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    dsimp only [differentialMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D]
    exact congrArg (KaehlerDifferential.D k R) (e.symm_apply_apply a)
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx =>
    rw [(differentialMap e.toAlgHom).map_smulₛₗ, (differentialMap e.symm.toAlgHom).map_smulₛₗ, hx]
    exact congrArg (fun c : R => c • x) (e.symm_apply_apply a)

private theorem top_leftInverse (e : FunctionField V ≃ₐ[k] FunctionField W) :
    Function.LeftInverse (rationalTopMap (V := W) (W := V) e.symm.toAlgHom)
      (rationalTopMap (V := V) (W := W) e.toAlgHom) := by
  intro η
  let idΩ : KaehlerDifferential k (FunctionField V) →ₗ[FunctionField V]
      KaehlerDifferential k (FunctionField V) := LinearMap.id
  calc
    _ = ExteriorAlgebra.powMapₛₗ n _ idΩ η :=
      (ExteriorAlgebra.powMapₛₗ_eq_comp n (differentialMap e.toAlgHom)
        (differentialMap e.symm.toAlgHom) idΩ (fun a => (e.symm_apply_apply a).symm)
        (fun x => (differential_leftInverse e x).symm) η).symm
    _ = η := ExteriorAlgebra.powMapₛₗ_eq_self n idΩ (fun _ => rfl) (fun _ => rfl) η

private theorem finite_orders (r : FunctionField W) (hr : r ≠ 0) :
    (Function.support fun p : PrimePoint W => W.X.left.ord r p.val).Finite := by
  obtain ⟨U, _, s, hU, hs, hunit⟩ := exists_isUnit_germ_eq W.X.left r hr
  let Z := (U : Set W.X.left)ᶜ
  have hclosed : IsClosed Z := U.isOpen.isClosed_compl
  have hsober : QuasiSober Z := hclosed.isClosedEmbedding_subtypeVal.quasiSober
  have hproper : closure Z ≠ Set.univ := by
    rw [hclosed.closure_eq, Set.compl_ne_univ]
    exact hU.elim fun x => ⟨x.val, x.property⟩
  have hfin := NoetherianSpace.finite_coheight_one_of_closure_ne_univ hproper
  refine (hfin.preimage (f := fun p : PrimePoint W => p.val) Subtype.val_injective.injOn).subset ?_
  intro p hp
  refine ⟨fun hx => hp ?_, p.property⟩
  rw [← hs]
  exact W.X.left.ord_of_isUnit hunit hx

-- Keep the canonical frames and replace their form. If there are no prime points,
-- there is no support to check; otherwise any one frame identifies the rational line.
private theorem finite_coefficients (C : CanonicalData W) (η : RationalTopForms W) (hη : η ≠ 0) :
    (Function.support (canonicalCoefficient W η C.frames)).Finite := by
  rcases isEmpty_or_nonempty (PrimePoint W) with hempty | hprime
  · exact Set.toFinite _
  have hdim : Module.finrank (FunctionField W) (RationalTopForms W) = 1 := by
    simpa using Module.finrank_eq_card_basis (C.frames hprime.some).rationalBasis
  obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one hdim C.nonzero η
  have hr₀ : r ≠ 0 := fun h => hη (by simpa [h] using hr.symm)
  have hcoeff (p : PrimePoint W) : canonicalCoefficient W η C.frames p =
      W.X.left.ord r p.val + canonicalCoefficient W C.form C.frames p := by
    let b := (C.frames p).rationalBasis
    have hb : b.repr C.form () ≠ 0 := by
      intro hz
      apply C.nonzero
      exact b.repr.injective (Finsupp.unique_ext (by simpa using hz))
    rw [← hr]
    change W.X.left.ord (b.repr (r • C.form) ()) p.val = _
    rw [b.repr.map_smul, Finsupp.smul_apply, smul_eq_mul, Scheme.ord_mul hr₀ hb]
    rfl
  simp_rw [show canonicalCoefficient W η C.frames = _ from funext hcoeff]
  exact ((finite_orders r hr₀).union C.finite).subset (Function.support_add _ _)

-- The frozen wanted declaration is a `def` of a Prop-valued class.
set_option linter.defProp false in
/-- Every proper birational model of a log pair carries the canonical comparison data: for a field
$k$ of characteristic zero and a log pair $P$ over $k$, every proper birational morphism
$f : W \to X$ from a normal variety $W$ of the same dimension to the variety $X$ of $P$ admits
`BirationalData`: $f$ maps the generic point to the generic point, the induced map of function
fields is a $k$-isomorphism, and $W$ has canonical data whose rational top form is the pullback of
that of $P$. -/
@[instance_reducible, nolint defsWithUnderscore]
public def model_calculus (k : Type u) [Field k] [CharZero k]
    (n : ℕ) (P : LogPair k n) : HasModelCalculus P := by
  refine ⟨fun W f _ hf => ?_⟩
  obtain ⟨h, hs⟩ := generic_stalk f.left hf
  obtain ⟨e, he⟩ := exists_fieldIso f h hs
  let η := rationalTopMap e.toAlgHom P.canonical.form
  have hη : η ≠ 0 := (map_ne_zero_iff _ (top_leftInverse e).injective).2 P.canonical.nonzero
  let C := canonical_data k n W
  exact ⟨⟨h, e, he, { C with form := η, nonzero := hη, finite := finite_coefficients C η hη }, rfl⟩⟩

end WantedExt.AlgebraicGeometry.LogPairDiscrepancyWanted
