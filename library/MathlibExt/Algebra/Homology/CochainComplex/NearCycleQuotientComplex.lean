/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.NearCyclePullbackKernel
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
meta import Lean.Elab.Tactic.Omega

/-!
# Finite near-cycles and the actual quotient complex

The kernel of the differential modulo a later piece is the pullback of
cycles of the actual cochain cokernel along its degreewise projection.
That projection is epi, so near-cycles map epimorphically to the cycles
and homology of the quotient complex. The witnessed pullback model has
the same homology projection when the later inclusion is mono.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace CochainComplex.DecreasingDiagram.QuotientModel

variable {C : Type u} [Category.{v} C] [Abelian C]
    (F : ℤᵒᵖ ⥤ CochainComplex C ℤ)

/-- The actual cochain cokernel of the original later-piece inclusion. -/
abbrev complex (p : ℤ) (r : ℕ) : CochainComplex C ℤ :=
  cokernel (inclusion F p (p + (r : ℤ)) (by omega))

/-- The projection is the cokernel map in the category of cochain complexes. -/
abbrev projection (p : ℤ) (r : ℕ) : F.obj (op p) ⟶ complex F p r :=
  cokernel.π (inclusion F p (p + (r : ℤ)) (by omega))

/-- Native evaluation of the cochain cokernel gives the original degreewise quotient. -/
def complexXIso (p : ℤ) (r : ℕ) (n : ℤ) :
    (complex F p r).X n ≅ quotient F p r n :=
  PreservesCokernel.iso (HomologicalComplex.eval C (.up ℤ) n)
    (inclusion F p (p + (r : ℤ)) (by omega))

/-- The evaluation comparison retains the actual original quotient projection. -/
@[reassoc]
theorem projection_XIso (p : ℤ) (r : ℕ) (n : ℤ) :
    (projection F p r).f n ≫ (complexXIso F p r n).hom =
      cokernel.π ((inclusion F p (p + (r : ℤ)) (by omega)).f n) :=
  PreservesCokernel.π_iso_hom (HomologicalComplex.eval C (.up ℤ) n)
    (inclusion F p (p + (r : ℤ)) (by omega))

/-- The actual cochain projection is the degreewise projection followed by the inverse chart. -/
theorem projection_f (p : ℤ) (r : ℕ) (n : ℤ) :
    (projection F p r).f n =
      cokernel.π ((inclusion F p (p + (r : ℤ)) (by omega)).f n) ≫
        (complexXIso F p r n).inv := by
  rw [← projection_XIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Original near-cycles map to cycles of the actual cochain quotient. -/
def cyclesMap (p : ℤ) (r : ℕ) (n : ℤ) :
    nearCycles F p r n ⟶ (complex F p r).cycles n := by
  let Q := complex F p r
  let π := projection F p r
  refine Q.liftCycles (CochainComplex.DecreasingDiagram.ι F p r n ≫ π.f n)
    (n + 1) ((ComplexShape.up ℤ).next_eq' (by rfl)) ?_
  calc
    (CochainComplex.DecreasingDiagram.ι F p r n ≫ π.f n) ≫ Q.d n (n + 1) =
        (CochainComplex.DecreasingDiagram.ι F p r n ≫
          (F.obj (op p)).d n (n + 1)) ≫ π.f (n + 1) := by
      rw [Category.assoc, π.comm, ← Category.assoc]
    _ = (CochainComplex.DecreasingDiagram.ι F p r n ≫
        (F.obj (op p)).d n (n + 1) ≫
        cokernel.π ((inclusion F p (p + (r : ℤ)) (by omega)).f (n + 1))) ≫
          (complexXIso F p r (n + 1)).inv := by
      let j := CochainComplex.DecreasingDiagram.ι F p r n
      let differential := (F.obj (op p)).d n (n + 1)
      let quotientProjection := cokernel.π ((inclusion F p (p + (r : ℤ)) (by omega)).f (n + 1))
      let inverseChart := (complexXIso F p r (n + 1)).inv
      have component : π.f (n + 1) = quotientProjection ≫ inverseChart :=
        projection_f F p r (n + 1)
      change (j ≫ differential) ≫ π.f (n + 1) =
        (j ≫ differential ≫ quotientProjection) ≫ inverseChart
      exact (congrArg (fun f => (j ≫ differential) ≫ f) component).trans
        ((Category.assoc (j ≫ differential) quotientProjection inverseChart).symm.trans
          (congrArg (fun f => f ≫ inverseChart) (Category.assoc j differential quotientProjection)))
    _ = 0 := by rw [ι_d_π, zero_comp]

/-- The cycles map retains the original near-cycle inclusion and cochain quotient projection. -/
@[reassoc]
theorem cyclesMap_i (p : ℤ) (r : ℕ) (n : ℤ) :
    cyclesMap F p r n ≫ (complex F p r).iCycles n =
      CochainComplex.DecreasingDiagram.ι F p r n ≫ (projection F p r).f n := by
  simp only [cyclesMap, HomologicalComplex.liftCycles_i]

/-- The native pullback of quotient cycles along the actual quotient projection. -/
abbrev cyclesPullback (p : ℤ) (r : ℕ) (n : ℤ) : C :=
  pullback ((projection F p r).f n) ((complex F p r).iCycles n)

/-- The original kernel and its cycle map give the actual pullback lift. -/
def toPullback (p : ℤ) (r : ℕ) (n : ℤ) :
    nearCycles F p r n ⟶ cyclesPullback F p r n :=
  pullback.lift (CochainComplex.DecreasingDiagram.ι F p r n) (cyclesMap F p r n)
    (cyclesMap_i F p r n).symm

/-- The first pullback projection is the original inclusion into the filtration piece. -/
@[reassoc]
theorem toPullback_fst (p : ℤ) (r : ℕ) (n : ℤ) :
    toPullback F p r n ≫ pullback.fst _ _ = CochainComplex.DecreasingDiagram.ι F p r n :=
  pullback.lift_fst _ _ _

/-- The second pullback projection is the computed map into actual quotient cycles. -/
@[reassoc]
theorem toPullback_snd (p : ℤ) (r : ℕ) (n : ℤ) :
    toPullback F p r n ≫ pullback.snd _ _ = cyclesMap F p r n :=
  pullback.lift_snd _ _ _

/-- A pullback cycle satisfies the original differential-modulo-later-piece kernel test. -/
def fromPullback (p : ℤ) (r : ℕ) (n : ℤ) :
    cyclesPullback F p r n ⟶ nearCycles F p r n := by
  let Q := complex F p r
  let π := projection F p r
  let x := pullback.fst (π.f n) (Q.iCycles n)
  let z := pullback.snd (π.f n) (Q.iCycles n)
  refine CochainComplex.DecreasingDiagram.lift F p r n x ?_
  calc
    x ≫ nearCycleTest F p r n =
        (x ≫ (F.obj (op p)).d n (n + 1) ≫ π.f (n + 1)) ≫
          (complexXIso F p r (n + 1)).hom := by
      let differential := (F.obj (op p)).d n (n + 1)
      let quotientProjection := cokernel.π ((inclusion F p (p + (r : ℤ)) (by omega)).f (n + 1))
      let chart := (complexXIso F p r (n + 1)).hom
      have component : π.f (n + 1) ≫ chart = quotientProjection :=
        projection_XIso F p r (n + 1)
      change x ≫ differential ≫ quotientProjection = (x ≫ differential ≫ π.f (n + 1)) ≫ chart
      exact (Category.assoc x differential quotientProjection).symm.trans
        ((congrArg (fun f => (x ≫ differential) ≫ f) component.symm).trans
          ((Category.assoc (x ≫ differential) (π.f (n + 1)) chart).symm.trans
            (congrArg (fun f => f ≫ chart) (Category.assoc x differential (π.f (n + 1))))))
    _ = ((x ≫ π.f n) ≫ Q.d n (n + 1)) ≫ (complexXIso F p r (n + 1)).hom := by
      have comm : π.f n ≫ Q.d n (n + 1) = (F.obj (op p)).d n (n + 1) ≫ π.f (n + 1) :=
        π.comm n (n + 1)
      have component : x ≫ (F.obj (op p)).d n (n + 1) ≫ π.f (n + 1) =
          (x ≫ π.f n) ≫ Q.d n (n + 1) :=
        (congrArg (fun f => x ≫ f) comm.symm).trans (Category.assoc x (π.f n) (Q.d n (n + 1))).symm
      exact congrArg (fun f => f ≫ (complexXIso F p r (n + 1)).hom) component
    _ = ((z ≫ Q.iCycles n) ≫ Q.d n (n + 1)) ≫ (complexXIso F p r (n + 1)).hom := by
      rw [pullback.condition]
    _ = 0 := by
      simp only [Category.assoc, HomologicalComplex.iCycles_d, comp_zero, zero_comp]

/-- The inverse comparison also retains the original inclusion into the filtration piece. -/
@[reassoc]
theorem fromPullback_ι (p : ℤ) (r : ℕ) (n : ℤ) :
    fromPullback F p r n ≫ CochainComplex.DecreasingDiagram.ι F p r n =
      pullback.fst ((projection F p r).f n) ((complex F p r).iCycles n) := by
  simp only [fromPullback, CochainComplex.DecreasingDiagram.lift_ι]

/-- The actual near-cycle kernel is the pullback of actual quotient cycles. -/
def cyclesPullbackIso (p : ℤ) (r : ℕ) (n : ℤ) :
    nearCycles F p r n ≅ cyclesPullback F p r n where
  hom := toPullback F p r n
  inv := fromPullback F p r n
  hom_inv_id := by
    apply (cancel_mono (CochainComplex.DecreasingDiagram.ι F p r n)).1
    rw [Category.assoc, fromPullback_ι, toPullback_fst, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (pullback.fst ((projection F p r).f n)
      ((complex F p r).iCycles n))).1
    rw [Category.assoc, toPullback_fst, fromPullback_ι, Category.id_comp]

/-- The cycle projection is epi by pullback stability of the actual quotient epimorphism. -/
instance cyclesMap_epi (p : ℤ) (r : ℕ) (n : ℤ) : Epi (cyclesMap F p r n) := by
  haveI : IsIso (toPullback F p r n) := (cyclesPullbackIso F p r n).isIso_hom
  haveI : Epi ((projection F p r).f n) := by infer_instance
  rw [← toPullback_snd]
  infer_instance

/-- Near-cycles project to homology of the actual original finite quotient complex. -/
abbrev homologyProjection (p : ℤ) (r : ℕ) (n : ℤ) :
    nearCycles F p r n ⟶ (complex F p r).homology n :=
  cyclesMap F p r n ≫ (complex F p r).homologyπ n

/-- This finite homology projection is epi, without choices of infinite cycles. -/
instance homologyProjection_epi (p : ℤ) (r : ℕ) (n : ℤ) :
    Epi (homologyProjection F p r n) := by
  dsimp only [homologyProjection]
  infer_instance

/-- The witnessed model has the same actual quotient-cycle pullback after its earned kernel Iso. -/
def witnessedCyclesPullbackIso (p : ℤ) (r : ℕ) (n : ℤ)
    [Mono (PullbackModel.laterInclusion F p r n)] :
    PullbackModel.obj F p r n ≅ cyclesPullback F p r n :=
  PullbackModel.kernelIso F p r n ≪≫ cyclesPullbackIso F p r n

/-- The witnessed projection to actual quotient homology uses the original kernel comparison. -/
abbrev witnessedHomologyProjection (p : ℤ) (r : ℕ) (n : ℤ)
    [Mono (PullbackModel.laterInclusion F p r n)] :
    PullbackModel.obj F p r n ⟶ (complex F p r).homology n :=
  (PullbackModel.kernelIso F p r n).hom ≫ homologyProjection F p r n

/-- The witnessed finite homology projection is epi when the actual later inclusion is mono. -/
instance witnessedHomologyProjection_epi (p : ℤ) (r : ℕ) (n : ℤ)
    [Mono (PullbackModel.laterInclusion F p r n)] :
    Epi (witnessedHomologyProjection F p r n) := by
  dsimp only [witnessedHomologyProjection]
  infer_instance

end CochainComplex.DecreasingDiagram.QuotientModel
