/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.JointCycles

/-!
# Jointly closed representatives of B-closed homology classes

The mixed operator acts on chain homology. Every cycle killed by both b and B
defines a class in the kernel of this induced operator. This construction is
natural in mixed-complex maps. Its cokernel records the obstruction to choosing
a representative that is already killed by B.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace MixedComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The kernel of B acting on chain homology. -/
abbrev homologyBKernel (M : MixedComplex C) (n : ℕ) : C :=
  kernel (M.homologyB n)

/-- A mixed-complex map induces a map between the B kernels on homology. -/
def homologyBKernelMap {M N : MixedComplex C} (f : M ⟶ N) (n : ℕ) :
    homologyBKernel M n ⟶ homologyBKernel N n :=
  kernel.map (M.homologyB n) (N.homologyB n)
    (HomologicalComplex.homologyMap f.underlying n)
    (HomologicalComplex.homologyMap f.underlying (n + 1))
    (M.homologyB_naturality n f).symm

/-- The homology-kernel map agrees with the induced homology map. -/
@[reassoc (attr := simp)]
lemma homologyBKernelMap_ι {M N : MixedComplex C} (f : M ⟶ N) (n : ℕ) :
    homologyBKernelMap f n ≫ kernel.ι (N.homologyB n) =
      kernel.ι (M.homologyB n) ≫
        HomologicalComplex.homologyMap f.underlying n := by
  simp only [homologyBKernelMap, kernel.map, kernel.lift_ι]

/-- Identity maps induce identities on the B kernels. -/
@[simp]
lemma homologyBKernelMap_id (M : MixedComplex C) (n : ℕ) :
    homologyBKernelMap (𝟙 M) n = 𝟙 (homologyBKernel M n) := by
  apply (cancel_mono (kernel.ι (M.homologyB n))).1
  simp only [homologyBKernelMap_ι, id_underlying,
    HomologicalComplex.homologyMap_id, Category.comp_id, Category.id_comp]

/-- B-kernel maps preserve composition of mixed-complex morphisms. -/
@[simp]
lemma homologyBKernelMap_comp {M N P : MixedComplex C}
    (f : M ⟶ N) (g : N ⟶ P) (n : ℕ) :
    homologyBKernelMap (f ≫ g) n =
      homologyBKernelMap f n ≫ homologyBKernelMap g n := by
  apply (cancel_mono (kernel.ι (P.homologyB n))).1
  simp only [Category.assoc, homologyBKernelMap_ι, homologyBKernelMap_ι_assoc,
    comp_underlying, HomologicalComplex.homologyMap_comp]

/-- The B kernels on homology form a functor of mixed complexes. -/
def homologyBKernelFunctor (C : Type u) [Category.{v} C] [Abelian C] (n : ℕ) :
    MixedComplex C ⥤ C where
  obj M := homologyBKernel M n
  map f := homologyBKernelMap f n
  map_id M := homologyBKernelMap_id M n
  map_comp f g := homologyBKernelMap_comp f g n

/-- A jointly closed cycle defines a B-closed homology class. -/
def jointToHomologyBKernel (M : MixedComplex C) (n : ℕ) :
    jointCycles M n ⟶ homologyBKernel M n :=
  kernel.lift (M.homologyB n)
    (jointToCycles M n ≫ M.underlying.homologyπ n) (by
      rw [Category.assoc, M.homologyπ_homologyB, ← Category.assoc,
        jointToCycles_cyclesB, zero_comp])

/-- The class represented by a jointly closed cycle has the expected projection. -/
@[reassoc (attr := simp)]
lemma jointToHomologyBKernel_ι (M : MixedComplex C) (n : ℕ) :
    jointToHomologyBKernel M n ≫ kernel.ι (M.homologyB n) =
      jointToCycles M n ≫ M.underlying.homologyπ n := by
  simp only [jointToHomologyBKernel, kernel.lift_ι]

/-- Passage from representatives to B-closed homology classes is natural. -/
lemma jointToHomologyBKernel_naturality {M N : MixedComplex C}
    (f : M ⟶ N) (n : ℕ) :
    jointCyclesMap f n ≫ jointToHomologyBKernel N n =
      jointToHomologyBKernel M n ≫ homologyBKernelMap f n := by
  apply (cancel_mono (kernel.ι (N.homologyB n))).1
  calc
    (jointCyclesMap f n ≫ jointToHomologyBKernel N n) ≫
        kernel.ι (N.homologyB n) =
      (jointCyclesMap f n ≫ jointToCycles N n) ≫
        N.underlying.homologyπ n := by
      rw [Category.assoc, jointToHomologyBKernel_ι, ← Category.assoc]
    _ = (jointToCycles M n ≫
        HomologicalComplex.cyclesMap f.underlying n) ≫
        N.underlying.homologyπ n := by
      rw [jointToCycles_naturality]
    _ = (jointToCycles M n ≫ M.underlying.homologyπ n) ≫
        HomologicalComplex.homologyMap f.underlying n := by
      rw [Category.assoc, ← HomologicalComplex.homologyπ_naturality,
        ← Category.assoc]
    _ = (jointToHomologyBKernel M n ≫ kernel.ι (M.homologyB n)) ≫
        HomologicalComplex.homologyMap f.underlying n := by
      rw [jointToHomologyBKernel_ι]
    _ = (jointToHomologyBKernel M n ≫ homologyBKernelMap f n) ≫
        kernel.ι (N.homologyB n) := by
      rw [Category.assoc, homologyBKernelMap_ι, ← Category.assoc]

/-- The natural map from jointly closed cycles to B-closed homology. -/
def jointToHomologyBKernelNatTrans (n : ℕ) :
    jointCyclesFunctor C n ⟶ homologyBKernelFunctor C n where
  app M := jointToHomologyBKernel M n
  naturality M N f := jointToHomologyBKernel_naturality f n

/-- The obstruction to representing a B-closed homology class by a jointly closed cycle. -/
abbrev closedRepresentativeDefect (M : MixedComplex C) (n : ℕ) : C :=
  cokernel (jointToHomologyBKernel M n)

end MixedComplex
