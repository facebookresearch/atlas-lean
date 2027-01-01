/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.JointHomologyKernel
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# The obstruction to jointly closed representatives

The cokernel of the map from joint cycles to B-closed chain homology is
functorial. Its projection vanishes precisely on classes represented by joint
cycles. The resulting row is the cokernel sequence of that map, and
is exact at its middle object without requiring the first map to be injective.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace MixedComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A mixed-complex map acts on the obstruction to jointly closed representatives. -/
def closedRepresentativeDefectMap {M N : MixedComplex C} (f : M ⟶ N) (n : ℕ) :
    closedRepresentativeDefect M n ⟶ closedRepresentativeDefect N n :=
  cokernel.map (jointToHomologyBKernel M n) (jointToHomologyBKernel N n)
    (jointCyclesMap f n) (homologyBKernelMap f n)
    (jointToHomologyBKernel_naturality f n).symm

/-- The obstruction map agrees with the induced map on B-closed homology. -/
@[reassoc (attr := simp)]
lemma closedRepresentativeDefectMap_π {M N : MixedComplex C}
    (f : M ⟶ N) (n : ℕ) :
    cokernel.π (jointToHomologyBKernel M n) ≫ closedRepresentativeDefectMap f n =
      homologyBKernelMap f n ≫ cokernel.π (jointToHomologyBKernel N n) := by
  simp only [closedRepresentativeDefectMap, cokernel.map, cokernel.π_desc]

/-- The identity mixed-complex map acts trivially on the representative obstruction. -/
@[simp]
lemma closedRepresentativeDefectMap_id (M : MixedComplex C) (n : ℕ) :
    closedRepresentativeDefectMap (𝟙 M) n = 𝟙 (closedRepresentativeDefect M n) := by
  apply (cancel_epi (cokernel.π (jointToHomologyBKernel M n))).1
  simp only [closedRepresentativeDefectMap_π, homologyBKernelMap_id,
    Category.id_comp, Category.comp_id]

/-- Representative-obstruction maps preserve composition. -/
@[simp]
lemma closedRepresentativeDefectMap_comp {M N P : MixedComplex C}
    (f : M ⟶ N) (g : N ⟶ P) (n : ℕ) :
    closedRepresentativeDefectMap (f ≫ g) n =
      closedRepresentativeDefectMap f n ≫ closedRepresentativeDefectMap g n := by
  apply (cancel_epi (cokernel.π (jointToHomologyBKernel M n))).1
  calc
    cokernel.π (jointToHomologyBKernel M n) ≫
        closedRepresentativeDefectMap (f ≫ g) n =
      homologyBKernelMap (f ≫ g) n ≫
        cokernel.π (jointToHomologyBKernel P n) :=
      closedRepresentativeDefectMap_π (f ≫ g) n
    _ = (homologyBKernelMap f n ≫ homologyBKernelMap g n) ≫
        cokernel.π (jointToHomologyBKernel P n) := by
      rw [homologyBKernelMap_comp]
    _ = homologyBKernelMap f n ≫
        (cokernel.π (jointToHomologyBKernel N n) ≫
          closedRepresentativeDefectMap g n) := by
      rw [Category.assoc, closedRepresentativeDefectMap_π]
    _ = (cokernel.π (jointToHomologyBKernel M n) ≫
        closedRepresentativeDefectMap f n) ≫
        closedRepresentativeDefectMap g n := by
      rw [← Category.assoc, closedRepresentativeDefectMap_π]
    _ = cokernel.π (jointToHomologyBKernel M n) ≫
        (closedRepresentativeDefectMap f n ≫ closedRepresentativeDefectMap g n) :=
      Category.assoc _ _ _

/-- The representative obstruction forms a functor. -/
def closedRepresentativeDefectFunctor (C : Type u)
    [Category.{v} C] [Abelian C] (n : ℕ) : MixedComplex C ⥤ C where
  obj M := closedRepresentativeDefect M n
  map f := closedRepresentativeDefectMap f n
  map_id M := closedRepresentativeDefectMap_id M n
  map_comp f g := closedRepresentativeDefectMap_comp f g n

/-- The projection to the representative obstruction is natural. -/
def closedRepresentativeProjection (n : ℕ) :
    homologyBKernelFunctor C n ⟶ closedRepresentativeDefectFunctor C n where
  app M := cokernel.π (jointToHomologyBKernel M n)
  naturality M N f := (closedRepresentativeDefectMap_π f n).symm

/-- The exact row of jointly closed representatives and their obstruction. -/
def closedRepresentativeSequence (M : MixedComplex C) (n : ℕ) : ShortComplex C :=
  ShortComplex.cokernelSequence (jointToHomologyBKernel M n)

/-- The representative row is exact at the B-closed homology object. -/
lemma closedRepresentativeSequence_exact (M : MixedComplex C) (n : ℕ) :
    (closedRepresentativeSequence M n).Exact :=
  ShortComplex.cokernelSequence_exact (jointToHomologyBKernel M n)

/-- The final map of the representative row is an epimorphism. -/
instance closedRepresentativeSequence_epi (M : MixedComplex C) (n : ℕ) :
    Epi (closedRepresentativeSequence M n).g := by
  change Epi (cokernel.π (jointToHomologyBKernel M n))
  infer_instance

/-- A mixed-complex map gives a morphism of the exact representative rows. -/
def closedRepresentativeSequenceMap {M N : MixedComplex C}
    (f : M ⟶ N) (n : ℕ) :
    closedRepresentativeSequence M n ⟶ closedRepresentativeSequence N n where
  τ₁ := jointCyclesMap f n
  τ₂ := homologyBKernelMap f n
  τ₃ := closedRepresentativeDefectMap f n
  comm₁₂ := by
    change jointCyclesMap f n ≫ jointToHomologyBKernel N n =
      jointToHomologyBKernel M n ≫ homologyBKernelMap f n
    exact jointToHomologyBKernel_naturality f n
  comm₂₃ := by
    change homologyBKernelMap f n ≫ cokernel.π (jointToHomologyBKernel N n) =
      cokernel.π (jointToHomologyBKernel M n) ≫ closedRepresentativeDefectMap f n
    exact (closedRepresentativeDefectMap_π f n).symm

/-- The representative row can be formed in the functor category. -/
def closedRepresentativeFunctorSequence (n : ℕ) :
    ShortComplex (MixedComplex C ⥤ C) :=
  ShortComplex.mk (jointToHomologyBKernelNatTrans n)
    (closedRepresentativeProjection n) (by
      apply NatTrans.ext
      funext M
      change jointToHomologyBKernel M n ≫
        cokernel.π (jointToHomologyBKernel M n) = 0
      exact cokernel.condition (jointToHomologyBKernel M n))

/-- Evaluation gives the representative row in each mixed complex. -/
lemma closedRepresentativeFunctorSequence_app (M : MixedComplex C) (n : ℕ) :
    (closedRepresentativeFunctorSequence (C := C) n).map
        ((CategoryTheory.evaluation (MixedComplex C) C).obj M) =
      closedRepresentativeSequence M n :=
  rfl

end MixedComplex
