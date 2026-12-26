/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
-- AI-assisted original formalization; responsible human author: @toskua.
module

public import
  MathlibExt.RepresentationTheory.Continuous.ContinuousCocycleClassBoundary
public import
  MathlibExt.RepresentationTheory.Continuous.ContinuousCocycleRepresentative
public import
  MathlibExt.RepresentationTheory.Continuous.FiniteDiscreteHomogeneous
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Degree-one inflation from an open normal quotient

For an open normal subgroup `H` of a topological group `G` and a continuous
representation `X`, this file constructs the ordinary degree-one inflation

`H¹(G/H, Xʰ) → H¹_cont(G, X)`.

The source first passes through the canonical ordinary/continuous comparison
for the discrete quotient.  Continuous cohomology functoriality then uses the
quotient projection and the inclusion of `H`-invariants.  In degree one the
map is injective: if an inflated cocycle is a continuous coboundary, its
coefficient is fixed by `H` and therefore descends to a quotient coboundary.

The finite-discrete comparison currently lives in universe zero, so this
module has the same honest universe restriction.  It installs no global
topology or action instances.  It does not assert arbitrary-degree
injectivity.  Identity and composition for nested open-normal presentations
are deferred until those presentations, quotient-of-quotient equivalences,
and invariant-coefficient coherence are bundled canonically.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory Representation ContRepresentation

namespace ContinuousCohomology

variable {k G : Type} [CommRing k] [TopologicalSpace k]
  [DiscreteTopology k]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The ordinary quotient representation on the invariants under an open
normal subgroup.  The action is Mathlib's canonical
`Representation.quotientToInvariants`. -/
noncomputable def openNormalQuotientInvariantsRep
    (X : TopRep k G) (H : OpenNormalSubgroup G) :
    Rep k (G ⧸ H.toSubgroup) :=
  Rep.of (X.ρ.toRepresentation.quotientToInvariants H.toSubgroup)

/-- Discrete topological realization of the quotient-invariants
representation.  Discreteness of `G/H` is installed only while constructing
this object. -/
noncomputable abbrev openNormalQuotientInvariantsTopRep
    (X : TopRep k G) (H : OpenNormalSubgroup G) :
    TopRep k (G ⧸ H.toSubgroup) := by
  letI : DiscreteTopology (G ⧸ H.toSubgroup) :=
    QuotientGroup.discreteTopology H.toOpenSubgroup.isOpen
  exact (openNormalQuotientInvariantsRep X H).discreteTopRep

/-- Continuous quotient projection attached to an open normal subgroup. -/
def openNormalQuotientProj (H : OpenNormalSubgroup G) :
    G →ₜ* (G ⧸ H.toSubgroup) :=
  ContinuousMonoidHom.mk (QuotientGroup.mk' H.toSubgroup)
    QuotientGroup.continuous_mk

/-- Continuous equivariant inclusion of the discretely topologized
quotient-invariants coefficient into the original coefficient. -/
noncomputable def openNormalQuotientInvariantsIncl
    (X : TopRep k G) (H : OpenNormalSubgroup G) :
    TopRep.res (openNormalQuotientProj H :
        G →* (G ⧸ H.toSubgroup))
        (openNormalQuotientInvariantsTopRep X H) ⟶ X := by
  let A := openNormalQuotientInvariantsRep X H
  let Y := openNormalQuotientInvariantsTopRep X H
  letI : TopologicalSpace Y := Y.hV3
  have hY : Y.hV3 = ⊥ := by
    dsimp only [Y]
    unfold openNormalQuotientInvariantsTopRep
    rfl
  letI : DiscreteTopology Y := ⟨hY⟩
  let f : Y →L[k] X :=
    { toLinearMap := Submodule.subtype
        (Representation.invariants
          (X.ρ.toRepresentation.comp H.toSubgroup.subtype))
      cont := continuous_of_discreteTopology }
  exact TopRep.ofHom
    { toContinuousLinearMap := f
      isIntertwining' := fun _ => by
        apply ContinuousLinearMap.ext
        intro x
        rfl }

/-- Degree-one inflation from ordinary cohomology of the discrete
open-normal quotient to continuous cohomology of the original group. -/
noncomputable def openNormalH1Inflation
    (X : TopRep k G) (H : OpenNormalSubgroup G) :
    groupCohomology (openNormalQuotientInvariantsRep X H) 1 →ₗ[k]
      continuousCohomology 1 X := by
  letI : DiscreteTopology (G ⧸ H.toSubgroup) :=
    QuotientGroup.discreteTopology H.toOpenSubgroup.isOpen
  exact (ContinuousCohomology.map
      (openNormalQuotientProj H)
      (openNormalQuotientInvariantsIncl X H) 1).hom.toLinearMap.comp
    (groupCohomology.finiteDiscreteCohomologyLinearEquiv
      (openNormalQuotientInvariantsRep X H) 1).toLinearMap

/-- Inflation computes on a degree-one inhomogeneous representative by
homogenizing it, pulling it back along `G → G/H`, and applying the
invariants inclusion. -/
@[simp]
theorem openNormalH1Inflation_π
    (X : TopRep k G) (H : OpenNormalSubgroup G)
    (z : groupCohomology.cocycles₁
      (openNormalQuotientInvariantsRep X H)) :
    openNormalH1Inflation X H
        (groupCohomology.H1π
          (openNormalQuotientInvariantsRep X H) z) =
      ContinuousCohomology.π X 1
        (ContinuousCohomology.cocyclesMap
          (openNormalQuotientProj H)
          (openNormalQuotientInvariantsIncl X H) 1
          (groupCohomology.homogenizeCycles
            (openNormalQuotientInvariantsRep X H) 1
            ((groupCohomology.isoCocycles₁
              (openNormalQuotientInvariantsRep X H)).inv z))) := by
  let _ : DiscreteTopology (G ⧸ H.toSubgroup) :=
    QuotientGroup.discreteTopology H.toOpenSubgroup.isOpen
  change openNormalH1Inflation X H
      (groupCohomology.π (openNormalQuotientInvariantsRep X H) 1
        ((groupCohomology.isoCocycles₁
          (openNormalQuotientInvariantsRep X H)).inv z)) = _
  unfold openNormalH1Inflation
  change (ContinuousCohomology.map
      (openNormalQuotientProj H)
      (openNormalQuotientInvariantsIncl X H) 1).hom
        (groupCohomology.finiteDiscreteCohomologyLinearEquiv
          (openNormalQuotientInvariantsRep X H) 1
          (groupCohomology.π
            (openNormalQuotientInvariantsRep X H) 1
            ((groupCohomology.isoCocycles₁
              (openNormalQuotientInvariantsRep X H)).inv z))) = _
  rw [groupCohomology.finiteDiscreteCohomologyLinearEquiv_π]
  exact ConcreteCategory.congr_hom
    (ContinuousCohomology.π_map
      (openNormalQuotientProj H)
      (openNormalQuotientInvariantsIncl X H) 1) _

private def openNormalInflatedOneCocycle
    (X : TopRep k G) (H : OpenNormalSubgroup G)
    (z : groupCohomology.cocycles₁
      (openNormalQuotientInvariantsRep X H)) (g : G) : X :=
  (openNormalQuotientInvariantsIncl X H).hom
    (z (openNormalQuotientProj H g))

omit [IsTopologicalGroup G] in
private theorem openNormalInflatedOneCocycle_cocycle
    (X : TopRep k G) (H : OpenNormalSubgroup G)
    (z : groupCohomology.cocycles₁
      (openNormalQuotientInvariantsRep X H)) (g h : G) :
    openNormalInflatedOneCocycle X H z (g * h) =
      X.ρ g (openNormalInflatedOneCocycle X H z h) +
        openNormalInflatedOneCocycle X H z g := by
  let A := openNormalQuotientInvariantsRep X H
  let q := openNormalQuotientProj H
  change (z (q (g * h))).1 = X.ρ g (z (q h)).1 + (z (q g)).1
  rw [map_mul]
  have hz := (groupCohomology.mem_cocycles₁_iff z).1 z.2 (q g) (q h)
  exact congrArg Subtype.val hz

private theorem openNormalInflatedOneCocycle_continuous
    (X : TopRep k G) (H : OpenNormalSubgroup G)
    (z : groupCohomology.cocycles₁
      (openNormalQuotientInvariantsRep X H)) :
    Continuous (fun p : G × G =>
      X.ρ p.1
        (openNormalInflatedOneCocycle X H z (p.1⁻¹ * p.2))) := by
  let Q := G ⧸ H.toSubgroup
  let A := openNormalQuotientInvariantsTopRep X H
  let i := openNormalQuotientInvariantsIncl X H
  let q := openNormalQuotientProj H
  let _ : DiscreteTopology Q :=
    QuotientGroup.discreteTopology H.toOpenSubgroup.isOpen
  have hfinite : Continuous (fun p : Q × Q =>
      i.hom (A.ρ p.1 (z (p.1⁻¹ * p.2)))) := by
    exact i.hom.continuous.comp continuous_of_discreteTopology
  have hquot : Continuous (fun p : G × G => (q p.1, q p.2)) :=
    (q.continuous_toFun.comp continuous_fst).prodMk
      (q.continuous_toFun.comp continuous_snd)
  have heq : (fun p : G × G =>
      X.ρ p.1
        (openNormalInflatedOneCocycle X H z (p.1⁻¹ * p.2))) =
      (fun p : Q × Q => i.hom (A.ρ p.1 (z (p.1⁻¹ * p.2)))) ∘
        (fun p : G × G => (q p.1, q p.2)) := by
    funext p
    change X.ρ p.1 (i.hom (z (q (p.1⁻¹ * p.2)))) =
      i.hom (A.ρ (q p.1) (z ((q p.1)⁻¹ * q p.2)))
    rw [map_mul, map_inv]
    exact (TopRep.hom_comm_apply i p.1
      (z ((q p.1)⁻¹ * q p.2))).symm
  rw [heq]
  exact hfinite.comp hquot

set_option backward.isDefEq.respectTransparency false in
private theorem openNormalMappedCycle_inhomogeneous
    (X : TopRep k G) (H : OpenNormalSubgroup G)
    (z : groupCohomology.cocycles₁
      (openNormalQuotientInvariantsRep X H)) (g : G) :
    ContinuousCohomology.inhomogeneousOneCocycle X
        (ContinuousCohomology.cocyclesMap
          (openNormalQuotientProj H)
          (openNormalQuotientInvariantsIncl X H) 1
          (groupCohomology.homogenizeCycles
            (openNormalQuotientInvariantsRep X H) 1
            ((groupCohomology.isoCocycles₁
              (openNormalQuotientInvariantsRep X H)).inv z))) g =
      openNormalInflatedOneCocycle X H z g := by
  let A := openNormalQuotientInvariantsRep X H
  let AQ := openNormalQuotientInvariantsTopRep X H
  let q := openNormalQuotientProj H
  let i := openNormalQuotientInvariantsIncl X H
  let KQ := TopRep.homogeneousCochains AQ
  let KG := TopRep.homogeneousCochains X
  let sourceCycle := groupCohomology.homogenizeCycles A 1
    ((groupCohomology.isoCocycles₁ A).inv z)
  let targetCycle := ContinuousCohomology.cocyclesMap q i 1 sourceCycle
  have hmap : (KG.iCycles 1).hom targetCycle =
      ((ContinuousCohomology.cochainsMap q i).f 1).hom
        ((KQ.iCycles 1).hom sourceCycle) := by
    exact ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i
        (ContinuousCohomology.cochainsMap q i) 1) sourceCycle
  change ((KG.iCycles 1).hom targetCycle).val 1 g =
    openNormalInflatedOneCocycle X H z g
  have hsource : (KQ.iCycles 1).hom sourceCycle =
      groupCohomology.homogenize A 1
        (((groupCohomology.inhomogeneousCochains A).iCycles 1).hom
          ((groupCohomology.isoCocycles₁ A).inv z)) :=
    groupCohomology.iCycles_homogenizeCycles A 1 ((groupCohomology.isoCocycles₁ A).inv z)
  rw [hmap, hsource]
  have hord := groupCohomology.isoCocycles₁_inv_comp_iCocycles_apply A z
  change i.hom
      ((groupCohomology.homogenize A 1
        (((groupCohomology.inhomogeneousCochains A).iCycles 1).hom
          ((groupCohomology.isoCocycles₁ A).inv z))).val (q 1) (q g)) =
    openNormalInflatedOneCocycle X H z g
  rw [hord]
  simp [groupCohomology.homogenize,
    groupCohomology.finiteDiscreteResolutionCurry,
    groupCohomology.cochainsIso₁,
    openNormalInflatedOneCocycle]
  have hv : groupCohomology.homogeneousDifferences
      (Fin.cons 1 (Fin.cons (q g) Fin.elim0)) =
      (fun _ : Fin 1 => q g) := by
    funext j
    fin_cases j
    simp [groupCohomology.homogeneousDifferences]
  rw [hv]
  rfl

private theorem openNormalMappedCycle_eq_oneCocycleMor
    (X : TopRep k G) (H : OpenNormalSubgroup G)
    (z : groupCohomology.cocycles₁
      (openNormalQuotientInvariantsRep X H)) :
    ContinuousCohomology.cocyclesMap
        (openNormalQuotientProj H)
        (openNormalQuotientInvariantsIncl X H) 1
        (groupCohomology.homogenizeCycles
          (openNormalQuotientInvariantsRep X H) 1
          ((groupCohomology.isoCocycles₁
            (openNormalQuotientInvariantsRep X H)).inv z)) =
      ContinuousCohomology.oneCocycleMor X
        (openNormalInflatedOneCocycle X H z)
        (openNormalInflatedOneCocycle_cocycle X H z)
        (openNormalInflatedOneCocycle_continuous X H z)
        (ULift.up (1 : k)) := by
  let targetCycle := ContinuousCohomology.cocyclesMap
    (openNormalQuotientProj H)
    (openNormalQuotientInvariantsIncl X H) 1
    (groupCohomology.homogenizeCycles
      (openNormalQuotientInvariantsRep X H) 1
      ((groupCohomology.isoCocycles₁
        (openNormalQuotientInvariantsRep X H)).inv z))
  exact (ContinuousCohomology.oneCocycleMor_apply_one_eq_of_eq_inhomogeneousOneCocycle
    X targetCycle (openNormalInflatedOneCocycle X H z)
    (openNormalInflatedOneCocycle_cocycle X H z)
    (openNormalInflatedOneCocycle_continuous X H z)
    (fun g => (openNormalMappedCycle_inhomogeneous X H z g).symm)).symm

/-- Degree-one inflation from an open normal quotient is injective.

The proof is genuinely degree one.  A zero inflated class yields an explicit
rank-one continuous coboundary coefficient.  Vanishing on `H` forces that
coefficient to be `H`-invariant, and quotient surjectivity then descends the
boundary to the source cocycle. -/
theorem openNormalH1Inflation_injective
    (X : TopRep k G) (H : OpenNormalSubgroup G) :
    Function.Injective (openNormalH1Inflation X H) := by
  have hkernel : ∀ x,
      openNormalH1Inflation X H x = 0 → x = 0 := by
    intro x hx
    induction x using groupCohomology.H1_induction_on with
    | h z =>
        let c := openNormalInflatedOneCocycle X H z
        let hc := openNormalInflatedOneCocycle_cocycle X H z
        let hcont := openNormalInflatedOneCocycle_continuous X H z
        have hclass : ContinuousCohomology.oneCohomClassMor X c hc hcont
            (ULift.up (1 : k)) = 0 := by
          change ContinuousCohomology.π X 1
              (ContinuousCohomology.oneCocycleMor X c hc hcont
                (ULift.up (1 : k))) = 0
          rw [← openNormalMappedCycle_eq_oneCocycleMor X H z]
          rw [← openNormalH1Inflation_π X H z]
          exact hx
        obtain ⟨a, ha⟩ :=
          ContinuousCohomology.exists_coefficient_of_oneCohomClassMor_apply_one_eq_zero
            X c hc hcont hclass
        have ha_fixed : ∀ h : H.toSubgroup, X.ρ h a = a := by
          intro h
          apply sub_eq_zero.mp
          rw [← ha h]
          change (openNormalQuotientInvariantsIncl X H).hom
              (z (openNormalQuotientProj H h)) = 0
          have qh : openNormalQuotientProj H h = 1 := by
            exact (QuotientGroup.eq_one_iff h.1).2 h.2
          rw [qh, groupCohomology.cocycles₁_map_one]
          change (0 : X) = 0
          rfl
        let aH : (openNormalQuotientInvariantsRep X H).V := ⟨a, ha_fixed⟩
        apply (groupCohomology.H1π_eq_zero_iff z).2
        refine ⟨aH, ?_⟩
        apply funext
        intro qg
        obtain ⟨g, rfl⟩ :=
          QuotientGroup.mk'_surjective H.toSubgroup qg
        apply Subtype.ext
        exact (ha g).symm
  intro x y hxy
  apply sub_eq_zero.mp
  apply hkernel (x - y)
  rw [map_sub, hxy, sub_self]

end ContinuousCohomology

end
