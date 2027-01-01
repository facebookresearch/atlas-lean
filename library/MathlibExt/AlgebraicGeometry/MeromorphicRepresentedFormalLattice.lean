/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MeromorphicPeriodPositionMaps
public import MathlibExt.AlgebraicGeometry.AnalyticProObjectSites
public import MathlibExt.AlgebraicGeometry.ReductiveGroupSchemeModels
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Localization.Integer
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The formal lattice of a represented modification

On a strongly Noetherian pole chart the regular Cartier parameter remains regular after
completion. Thus the represented columns freely generate their image. Inverting the parameter
recovers the framed change of basis, and clearing denominators in it and its inverse bounds the
image on both sides. Reductivity is retained in the statement; the matrix argument works for any
invertible matrix.

Sources: Fargues–Scholze, *Geometrization of the local Langlands correspondence*,
arXiv:2102.13459v4, §§III.3, VI.1–2 (geometric setting).
-/

public noncomputable section

namespace WantedExt.AlgebraicGeometry.MeromorphicPeriodPositions

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open AnalyticTateAdicModels AnalyticProObjectSites AnalyticGroupTorsorSites
open AnalyticBundlePrestackModels AnalyticBundleModifications AnalyticMeromorphicCoordinates
open MeromorphicHeckeModels AffinoidTorsorAlgebraizationModels CompletedTorsorSourceFrames
open MeromorphicTorsorCompletion MeromorphicPeriodPositionMaps AlgebraicGroupPointRepresentations
open MathlibExt.LinearAlgebra.LocalizedLattices
open scoped TensorProduct

private theorem chartNoetherian (p : ℕ) (P : TatePair p)
    (hP : IsStronglyNoetherian p P) : IsNoetherianRing P.ring := by
  obtain ⟨S, hS, hN⟩ := hP 0
  let := hN
  apply isNoetherianRing_of_surjective S P.ring (MvPowerSeries.constantCoeff.comp S.subtype)
  intro a
  refine ⟨⟨MvPowerSeries.C a, (hS _).2 ?_⟩, ?_⟩
  · simp [Filter.cofinite_eq_bot]
  · exact MvPowerSeries.constantCoeff_C (σ := Fin 0) a

private theorem formalInclusion_injective (p : ℕ) (E : Type) [Field E]
    {X D : ESpace p E} (d : D ⟶ X) (U : Puncture p E d) (Q : PoleChart p E d U)
    (hQ : IsStronglyNoetherian p (wholePoleChart p E d U Q).pair) :
    Function.Injective (algebraMap (FormalRing p E d U Q) (GenericRing p E d U Q)) := by
  let : IsNoetherianRing Q.pair.ring := chartNoetherian p Q.pair hQ
  let : IsNoetherianRing (SectionRing p E Q.space) := by
    change IsNoetherianRing (Q.space.left.obj.space.presheaf.obj (.op ⊤))
    rw [Q.model_same]
    exact isNoetherianRing_of_surjective _ _ Q.model.globalRing.toRingHom
      Q.model.globalRing.surjective
  have ht : IsLeftRegular Q.parameter := by
    intro a b hab
    apply TopCat.Presheaf.section_ext Q.space.left.obj.space.toSheafedSpace.sheaf ⊤ a b
    intro x hx
    apply (Q.regular x).left
    let f := (Q.space.left.obj.space.presheaf.germ ⊤ x hx).hom
    exact (f.map_mul _ _).symm.trans ((congrArg f hab).trans (f.map_mul _ _))
  have ht' : IsLeftRegular (formalParameter p E d U Q) :=
    IsSMulRegular.of_flat (S := FormalRing p E d U Q) ht.isSMulRegular
  intro a b hab
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (formalParameter p E d U Q) hab
  exact ht'.pow m hm

-- If the scaled entries are integral, the scaled matrix preserves the standard module.
private theorem scaledImage_mem {R : Type} [CommRing R] {r : R} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (FractionRing R r)) (k : ℕ)
    (hA : ∀ i j, IsLocalization.IsInteger R ((r ^ k) • A i j))
    {v : Ambient R r n} (hv : v ∈ standard R r n) :
    (algebraMap R (FractionRing R r) r ^ k) • A.mulVec v ∈ standard R r n := by
  classical
  obtain ⟨x, rfl⟩ := hv
  choose B hB using hA
  refine ⟨Matrix.mulVec B x, ?_⟩
  funext i
  change algebraMap R _ (∑ j, B i j * x j) =
    algebraMap R _ r ^ k * ∑ j, A i j * algebraMap R _ (x j)
  simp only [map_sum, map_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hij : algebraMap R _ (B i j) = algebraMap R _ r ^ k * A i j := by
    simpa only [Algebra.smul_def, map_pow] using hB i j
  rw [hij, mul_assoc]

private theorem matrixImage_bounded {R : Type} [CommRing R] {r : R} {n : ℕ}
    (g : GL (Fin n) (FractionRing R r)) :
    ∃ k, lower R r n k ≤ (standard R r n).map (g.val.mulVecLin.restrictScalars R) ∧
      (standard R r n).map (g.val.mulVecLin.restrictScalars R) ≤ upper R r n k := by
  let entry (s : Bool × Fin n × Fin n) := (if s.1 then g.val else g.inv) s.2.1 s.2.2
  obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers r) entry
  let e := (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv
  let t := algebraMap R (FractionRing R r) r ^ k
  refine ⟨k, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨e.symm (t • v), ?_, e.apply_symm_apply _⟩
    rw [map_smul]
    exact scaledImage_mem g.inv k (fun i j ↦ hk (false, i, j)) hv
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨t • e v, scaledImage_mem g.val k (fun i j ↦ hk (true, i, j)) hv, ?_⟩
    change (IsLocalization.Away.invSelf r ^ k : FractionRing R r) • (t • e v) = e v
    rw [smul_smul, show IsLocalization.Away.invSelf r ^ k * t = 1 by
      rw [show t = algebraMap R (FractionRing R r) r ^ k from rfl, ← mul_pow, mul_comm,
        IsLocalization.Away.mul_invSelf, one_pow], one_smul]

private def matrixImageLattice {R : Type} [CommRing R] {r : R} {n : ℕ}
    (hinj : Function.Injective (algebraMap R (FractionRing R r)))
    (g : GL (Fin n) (FractionRing R r)) : Lattice R r n := by
  let S := FractionRing R r
  let e := (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv
  let f := e.toLinearMap.restrictScalars R
  let L := (standard R r n).map f
  have hi : Function.Injective (standardMap R r n) := fun _ _ h ↦ funext fun i ↦ hinj (congrFun h i)
  let q : (Fin n → R) ≃ₗ[R] L := (LinearEquiv.ofInjective (standardMap R r n) hi).trans
    (Submodule.equivMapOfInjective f e.injective (standard R r n))
  refine { module := L, finite := Module.Finite.of_surjective q.toLinearMap q.surjective,
           projective := Module.Projective.of_equiv' q, rank := ?_, full := ?_,
           bounded := matrixImage_bounded g }
  · intro x
    let A := Localization.AtPrime x.asIdeal
    let u := (q.baseChange R A).symm.trans (TensorProduct.piScalarRight R A A (Fin n))
    exact ⟨Module.Free.of_equiv u.symm, u.finrank_eq.trans (Module.finrank_fin_fun A)⟩
  · let u := TensorProduct.piScalarRight R S S (Fin n)
    have square : (localizationMap R r n L).comp (q.baseChange R S).toLinearMap =
        e.toLinearMap.comp u.toLinearMap := by
      apply TensorProduct.AlgebraTensorModule.ext
      intro a v
      change a • e (standardMap R r n v) = e (u (a ⊗ₜ[R] v))
      rw [← map_smul]
      apply congrArg e
      funext i
      simp [u, S, standardMap, Algebra.smul_def, mul_comm]
    have hb : Function.Bijective (e.toLinearMap.comp u.toLinearMap) := e.bijective.comp u.bijective
    rw [← square] at hb
    exact (Function.Bijective.of_comp_iff _ (q.baseChange R S).bijective).mp hb

/-- The lattice of a represented framed modification: for a prime $p$, a reductive group scheme $G$
over a field $E$ with torsor descent `H` and pullback preservation `P` on $E$-spaces, a map
$d : D \to X$ of $E$-spaces with a puncture `U`, a pole chart `Q` at `U` whose whole chart is
strongly Noetherian, with algebraization `Aq`, fpqc torsor condition `Bq` along its completion,
source frames `F`, the condition `h` that its parameter is a unit on the puncture and a completion
comparison `C`, a meromorphic Hecke modification `M` with integral frames `left` and `right` of its
two bundles on `Q`, and an $n$-dimensional representation $\rho$ of $G$: the image of the standard
lattice $\widehat{\mathcal{O}}^n$ under the matrix of $\rho$ at the framed element of `M` is a
lattice (finite projective, of full rank $n$ and bounded) in $\widehat{\mathcal{O}}[1/t]^n$, where
$\widehat{\mathcal{O}}$ is the completion of the chart's coefficient ring along the divisor and $t$
its formal parameter. -/
public def representedFormalLattice (p : ℕ) [Fact p.Prime]
    (E : Type) [Field E] (G : Over (Spec (.of E))) [GrpObj G]
    [ReductiveGroupSchemeModels.IsReductive (Spec (.of E)) G]
    (H : ∀ W : ESpace p E, GroupDescent p E G W)
    (P : PullbackPreservation p E G H)
    {X D : ESpace p E} (d : D ⟶ X) (U : Puncture p E d)
    (Q : PoleChart p E d U)
    (hQ : IsStronglyNoetherian p (wholePoleChart p E d U Q).pair)
    (Aq : Algebraization p E G H Q.space)
    (Bq : FpqcPreservesTorsors E G (completionBaseMap p E d U Q))
    (F : SourceFrames p E G H P d U Q Aq)
    (h : IsUnit (sectionMap p E Q.puncture.map Q.parameter))
    (C : MeromorphicTorsorCompletion.CompletionComparison p E G H P d U Q Aq Bq F h)
    (M : Hecke p E G H P d U)
    (left : IntegralFrame p E G H d U Q (originalModification p E G H P d U M).left)
    (right : IntegralFrame p E G H d U Q (originalModification p E G H P d U M).right)
    (n : ℕ) (ρ : Representation E G n) :
    RepresentedFormalLattice p E G H P d U Q Aq Bq F h C M left right n ρ where
  lattice := matrixImageLattice (formalInclusion_injective p E d U Q hQ)
    ((ρ.app (MeromorphicCoefficientCompletion.completedTest p E d U Q)).hom
      (framedElement p E G H P d U Q Aq Bq F h C M left right))
  normalized := rfl

-- The wanted signature retains the primality and reductivity assumptions.
attribute [nolint unusedArguments]
  WantedExt.AlgebraicGeometry.MeromorphicPeriodPositions.representedFormalLattice

end WantedExt.AlgebraicGeometry.MeromorphicPeriodPositions
