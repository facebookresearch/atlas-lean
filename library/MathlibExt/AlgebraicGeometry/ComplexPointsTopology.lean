/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerverseSheaves
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import MathlibExt.AlgebraicGeometry.ComplexAnalytificationProper
import MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal.AffineCharts
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Separated schemes, proper morphisms and immersions on complex points

Let `X` and `Y` be schemes over `ℂ`, with their spaces of complex points `X(ℂ)` and `Y(ℂ)`.

* `t2Space_space`: if `X` is separated, then `X(ℂ)` is a Hausdorff space.
* `locallyCompactSpace_space`: if `X` is locally of finite type, then `X(ℂ)` is locally compact.
* `isProperMap_spaceMap`: a proper morphism `X ⟶ Y` induces a proper map `X(ℂ) → Y(ℂ)`.
* `isEmbedding_spaceMap`, `range_spaceMap`: a preimmersion `X ⟶ Y`, such as an immersion, induces
  an embedding `X(ℂ) → Y(ℂ)`, whose range consists of the complex points of `Y` over the image
  of `X`.

The topology on complex points is defined in `MathlibExt.AlgebraicGeometry.ComplexAnalytification`,
which lists references.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set Filter
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal

namespace MathlibExt.AlgebraicGeometry.ComplexPointsTopology

section

variable {X Y : ComplexScheme}

private theorem exists_affine_mem (p : ComplexPoints X.hom) :
    ∃ U : X.left.Opens, IsAffineOpen U ∧ p.Mem U := by
  obtain ⟨U, hU, hpU, -⟩ := exists_isAffineOpen_mem_and_subset (x := p.schemePoint) (U := ⊤) trivial
  exact ⟨U, hU, (p.schemePoint_mem_iff U).mp hpU⟩

/-- `ComplexPoints.t2Space` for `space`: a separated `ℂ`-scheme has Hausdorff complex points. -/
public theorem t2Space_space (X : ComplexScheme) [IsSeparated X.hom] : T2Space (space X) :=
  ComplexPoints.t2Space X.hom

/-- `ComplexPoints.isProperMap_map` for `spaceMap`: proper morphisms induce proper maps. -/
public theorem isProperMap_spaceMap (f : X ⟶ Y) [IsProper f.left] : IsProperMap (spaceMap f) :=
  ComplexPoints.isProperMap_map f.left f.w

end

section LocallyCompact

open MvPolynomial in
/-- The complex points of a polynomial ring are an affine space. -/
private def mvPolynomialPts (n : ℕ) : ComplexPts (MvPolynomial (Fin n) ℂ) ≃ₜ (Fin n → ℂ) where
  toFun x i := x.ev (X i)
  invFun z := ⟨aeval z⟩
  left_inv x := ComplexPts.ext' fun F ↦ by
    change aeval (fun i ↦ x.ev (X i)) F = x.ev F
    exact (AlgHom.congr_fun (aeval_unique x.ev) F).symm
  right_inv z := funext fun i ↦ aeval_X z i
  continuous_toFun := continuous_pi fun i ↦ ComplexPts.continuous_ev (X i)
  continuous_invFun := ComplexPts.continuous_iff.mpr fun F ↦ MvPolynomial.continuous_eval F

/-- The complex points of a finitely generated algebra form a locally compact space. -/
private theorem locallyCompactSpace_complexPts (A : Type) [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] : LocallyCompactSpace (ComplexPts A) := by
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType ℂ A)
  have : LocallyCompactSpace (ComplexPts (MvPolynomial (Fin n) ℂ)) :=
    (mvPolynomialPts n).isClosedEmbedding.locallyCompactSpace
  have hrange : range (ComplexPts.comap φ) =
      ⋂ F ∈ RingHom.ker φ, {x : ComplexPts (MvPolynomial (Fin n) ℂ) | x.ev F = 0} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨y, rfl⟩ F hF
      rw [ComplexPts.comap_ev, show φ F = 0 from hF, map_zero]
    · intro hx
      let ψ₀ := Ideal.Quotient.liftₐ (RingHom.ker φ) x.ev fun F hF ↦ hx F hF
      refine ⟨⟨ψ₀.comp (Ideal.quotientKerAlgEquivOfSurjective hφ).symm.toAlgHom⟩,
        ComplexPts.ext' fun F ↦ ?_⟩
      change ψ₀ ((Ideal.quotientKerAlgEquivOfSurjective hφ).symm (φ F)) = x.ev F
      have : (Ideal.quotientKerAlgEquivOfSurjective hφ).symm (φ F) =
          Ideal.Quotient.mk (RingHom.ker φ) F := by
        rw [AlgEquiv.symm_apply_eq]
        rfl
      rw [this]
      rfl
  have hcl : IsClosedEmbedding (ComplexPts.comap φ) := ⟨ComplexPts.isEmbedding_comap hφ, by
    rw [hrange]
    exact isClosed_biInter fun F _ ↦ isClosed_eq (ComplexPts.continuous_ev F) continuous_const⟩
  exact hcl.locallyCompactSpace

attribute [local instance] sectionAlgebra

/-- If a scheme `X` is locally of finite type over `ℂ`, then its space of complex points `X(ℂ)`,
with the analytic topology, is locally compact: every neighbourhood of a point contains a compact
neighbourhood of it. -/
public theorem locallyCompactSpace_space (X : ComplexScheme) [LocallyOfFiniteType X.hom] :
    LocallyCompactSpace (space X) := by
  refine ⟨fun x n hn ↦ ?_⟩
  obtain ⟨U, hU, hxU⟩ := exists_affine_mem (X := X) x
  have := finiteType_sections X hU
  have := locallyCompactSpace_complexPts Γ(X.left, U)
  have : LocallyCompactSpace (opensPts U) := (affineChart hU).isClosedEmbedding.locallyCompactSpace
  obtain ⟨K, hK, hKn, hKc⟩ := local_compact_nhds (x := (⟨x, hxU⟩ : opensPts U))
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hn)
  exact ⟨Subtype.val '' K, (isOpen_opensPts U).isOpenEmbedding_subtypeVal.image_mem_nhds.mpr hK,
    image_subset_iff.mpr hKn, hKc.image continuous_subtype_val⟩

end LocallyCompact

section Immersion

variable {S X : ComplexScheme} (g : S ⟶ X)

/-- Let `g : S ⟶ X` be a preimmersion of schemes over `ℂ`: a topological embedding with surjective
maps on stalks, for example an immersion. The induced map `S(ℂ) → X(ℂ)` between the spaces of
complex points, with the analytic topology, is an embedding. -/
public theorem isEmbedding_spaceMap [IsPreimmersion g.left] : IsEmbedding (spaceMap g) := by
  refine ⟨isInducing_iff_nhds.mpr fun p ↦ le_antisymm
    ((spaceMap g).hom.continuous.continuousAt.tendsto.le_comap) ?_, fun p q h ↦ ?_⟩
  · refine tendsto_id'.mp ?_
    let p₀ : ComplexPoints S.hom := p
    refine TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr ?_
    rintro _ ⟨W, h, V, hV, rfl⟩ ⟨hpW, hpV⟩
    let s : S.left := p₀.schemePoint
    have hsW : s ∈ W := (p₀.schemePoint_mem_iff W).mpr hpW
    -- the germ of `h` comes from a germ on `X`
    obtain ⟨u, hu⟩ := g.left.stalkMap_surjective s (S.left.presheaf.germ W s hsW h)
    obtain ⟨U, hsU, h', rfl⟩ := X.left.presheaf.exists_germ_eq u
    rw [Scheme.Hom.germ_stalkMap_apply] at hu
    obtain ⟨W', hsW', a, b, e⟩ := S.left.presheaf.germ_eq s _ _ _ _ hu
    obtain ⟨O, hO, hOW'⟩ := g.left.isEmbedding.isInducing.isOpen_iff.mp W'.isOpen
    let O : X.left.Opens := ⟨O, hO⟩
    have hgp : (ComplexPoints.map g.left g.w p₀).Mem (U ⊓ O) :=
      (ComplexPoints.schemePoint_mem_iff _ _).mp ⟨hsU, hOW'.ge hsW'⟩
    let h'' : Γ(X.left, U ⊓ O) := X.left.presheaf.map (homOfLE inf_le_left).op h'
    -- the function `h''` pulls back to `h`
    have key (q : ComplexPoints S.hom) (hq : (ComplexPoints.map g.left g.w q).Mem (U ⊓ O)) :
        ∃ hqW : q.Mem W, ComplexPoints.eval h q hqW =
          ComplexPoints.eval h'' (ComplexPoints.map g.left g.w q) hq := by
      have hq' := (ComplexPoints.schemePoint_mem_iff _ _).mpr hq
      have hqW' : q.schemePoint ∈ W' := hOW'.le hq'.2
      have hqW'' : q.Mem W' := (q.schemePoint_mem_iff W').mp hqW'
      refine ⟨hqW''.mono b.le, ?_⟩
      rw [← ComplexPoints.eval_map b.le h q hqW'', ComplexPoints.eval_map inf_le_left h' _ hq,
        ComplexPoints.eval_map_point g.left g.w h' q (hq.mono inf_le_left),
        ← ComplexPoints.eval_map a.le _ q hqW'']
      exact congrArg (fun x ↦ ComplexPoints.eval x q hqW'') e.symm
    refine mem_comap.mpr ⟨ComplexPoints.basicSet (U ⊓ O) h'' V,
      (ComplexPoints.isOpen_basicSet _ _ hV).mem_nhds ⟨hgp, ?_⟩, ?_⟩
    · obtain ⟨h1, h2⟩ := key p₀ hgp
      exact h2 ▸ hpV
    · rintro q ⟨hq, hqV⟩
      obtain ⟨h1, h2⟩ := key q hq
      exact ⟨h1, h2.symm ▸ hqV⟩
  · exact ComplexPoints.ext ((cancel_mono g.left).mp (congrArg ComplexPoints.hom h))

/-- Let `g : S ⟶ X` be a preimmersion of schemes over `ℂ`: a topological embedding with surjective
maps on stalks, for example an immersion. The range of the induced map `S(ℂ) → X(ℂ)` consists of
the complex points of `X` whose underlying scheme point lies in the image of `g`. -/
public theorem range_spaceMap [IsPreimmersion g.left] :
    range (spaceMap g) = {p : ComplexPoints X.hom | p.schemePoint ∈ range g.left} := by
  refine subset_antisymm ?_ fun q hq ↦ ?_
  · rintro _ ⟨p, rfl⟩
    exact ⟨ComplexPoints.schemePoint (y := S.hom) p, rfl⟩
  let q : ComplexPoints X.hom := q
  have hsub : Subsingleton (Spec (.of ℂ)) := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  let π := pullback.snd g.left q.hom
  have hπ : range π = univ := by
    rw [Scheme.Pullback.range_snd]
    refine eq_univ_of_forall fun z ↦ ?_
    obtain ⟨s, hs⟩ := hq
    exact ⟨s, hs.trans (congrArg q.hom (Subsingleton.elim _ z))⟩
  have : Surjective π := ⟨range_eq_univ.mp hπ⟩
  have : IsClosedImmersion π := .of_isPreimmersion π (by rw [hπ]; exact isClosed_univ)
  have : IsIso π := isIso_of_isClosedImmersion_of_surjective π
  let r : Spec (.of ℂ) ⟶ S.left := inv π ≫ pullback.fst g.left q.hom
  have hr : r ≫ g.left = q.hom := by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
  refine ⟨⟨r, ?_⟩, ComplexPoints.ext hr⟩
  rw [← Over.w g, ← Category.assoc, hr]
  exact q.hom_comp

end Immersion

end MathlibExt.AlgebraicGeometry.ComplexPointsTopology
