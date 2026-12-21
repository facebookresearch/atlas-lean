/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Algebra.FiniteGroupTopology.Labels
import MathlibExt.Topology.Algebra.FiniteGroupTopology.Marking
import Mathlib.Tactic

/-!
# Marked tests for topology, normal kernel, quotient and maps
-/

noncomputable section
open Filter Function Set Topology TopologicalSpace Topology.FiniteGroupTopology
namespace FiniteGroupTopologyTest

variable {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]

example (T : GroupTopology G) : (kernel T).val.Normal := (kernel T).property
example (N : Normals G) : kernel (partition N) = N := kernel_partition N
example (T : GroupTopology G) : partition (kernel T) = T := recover T
example (N M : Normals G) (h : N ≤ M) : partition N ≤ partition M := (part_le N M).mpr h
example (T : GroupTopology G) (g : G) : @nhds G T.1 g = 𝓟 (cell (kernel T).val g) :=
  finite_filter T g
example (T : GroupTopology G) : DiscreteLabels T := finite_labels T
example (T : GroupTopology G) : IsOpen[T.1] (kernel T).val := (boundary_iff T).mp (recover T)
example (T S : GroupTopology G) (h : kernel T = kernel S) : T = S :=
  (recover T).symm.trans ((congrArg partition h).trans (recover S))
example : Nat.card (GroupTopology G) = Nat.card (Normals G) := count_topologies
example (T : GroupTopology G) (S : GroupTopology H) (f : G →* H)
    (h : (kernel T).val ≤ (kernel S).val.comap f) : Continuous[T.1,S.1] f := (hom_iff T S f).mpr h
example [TopologicalSpace G] [IsTopologicalGroup G] (g : G) :
    hausdorff_chart (QuotientGroup.mk g) = SeparationQuotient.mk g := hausdorff_read g
example (N : Normals G) (M : Normals H) (q : (G ⧸ N.val) ≃ (H ⧸ M.val))
    (k : N.val ≃ M.val) (x : G) : QuotientGroup.mk (relabel N M q k x) = q (QuotientGroup.mk x) :=
  relabel_read ..
example : Nat.card squareKernel.val = 2 ∧ Nat.card shortKernel.val = 2 := class_sizes
example : shuffle (point 2 0) = point 0 1 := shuffle_point.2
example : shuffle ((point 1 0)^2) ≠ (shuffle (point 1 0))^2 := marked_shuffle.2.2
example : ¬ partition squareKernel ≤ partition shortKernel := incomparable.1
example : ¬ partition shortKernel ≤ partition squareKernel := incomparable.2
example : Nonempty (@Homeomorph _ _ (partition squareKernel).1 (partition shortKernel).1) :=
  eight_distinction.1
example : IsEmpty
    (@ContinuousMulEquiv _ (partition squareKernel).1 _ (partition shortKernel).1 _ _) :=
  eight_distinction.2

example {A B : Type*} [Group A] [Group B] (T : GroupTopology A) (S : GroupTopology B)
    (f : A →* B) (h : Continuous[T.1, S.1] f) : (kernel T).val ≤ (kernel S).val.comap f :=
  kernel_le_comap T S f h
example {A B : Type*} [Group A] [Group B] (T : GroupTopology A) (S : GroupTopology B)
    (d : DiscreteLabels T) (f : A →* B) (h : (kernel T).val ≤ (kernel S).val.comap f) :
    Continuous[T.1, S.1] f := (label_hom_iff T d S f).mpr h
example {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] (x : A) :
    hausdorff_chart (QuotientGroup.mk x) = SeparationQuotient.mk x := hausdorff_read x

end FiniteGroupTopologyTest
