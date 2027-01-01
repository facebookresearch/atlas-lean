/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnTails
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Actual extensions between finite negative-column stages

Every finite bonding projection is an epimorphism of complexes. We
call its native kernel the finite interval; the kernel/bonding sequence
is short exact. The original full-model tails
map to these finite interval kernels. Normalized coefficient maps earn
the actual interval and short-sequence maps and native connecting
naturality.

No identification of homology with an assumed graded outcome is supplied.
These are the actual finite-column extension sequences, rather than a
Milnor or periodic comparison.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FiniteColumns

universe u

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FiniteExtensions

variable {R : Type u} [CommRing R] {G : GradedMixed R} {p : ℤ}
    (M : NegativeCyclicModel G p) {k l : ℕ} (h : k ≤ l)

/-- The actual cochain kernel of the finite bonding projection. -/
def interval : CochainComplex (ModuleCat.{u} R) ℤ := kernel (bonding M h)

/-- The original finite interval inclusion is the native kernel map. -/
def inclusion : interval M h ⟶ complex M l := kernel.ι (bonding M h)

local instance : Mono (inclusion M h) :=
  inferInstanceAs (Mono (kernel.ι (bonding M h)))

/-- The finite interval lies in the kernel of the original bonding map. -/
@[reassoc (attr := simp)]
theorem inclusion_bonding : inclusion M h ≫ bonding M h = 0 := kernel.condition _

/-- The actual new-column interval and its original finite bonding short complex. -/
def sequence : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ) :=
  ShortComplex.mk (inclusion M h) (bonding M h) (inclusion_bonding M h)

/-- The actual finite column extension is short exact, with no degreewise chain-section assumption. -/
theorem sequence_shortExact : (sequence M h).ShortExact where
  exact := ShortComplex.exact_kernel (bonding M h)
  mono_f := inferInstanceAs (Mono (inclusion M h))
  epi_g := FiniteColumns.bonding_epi M h

/-- The original full tail maps through its actual finite interval kernel. -/
def fullTailMap : ColumnTails.tail M k ⟶ interval M h :=
  kernel.lift (bonding M h) (ColumnTails.inclusion M k ≫ projection M l) (by
    rw [Category.assoc, projection_bonding, ColumnTails.inclusion_projection])

/-- The full-tail comparison has its original finite projection on the nose. -/
@[reassoc (attr := simp)]
theorem fullTailMap_inclusion :
    fullTailMap M h ≫ inclusion M h = ColumnTails.inclusion M k ≫ projection M l :=
  kernel.lift_ι _ _ _

/-- The deeper full tail is killed by the actual finite interval comparison. -/
@[reassoc]
theorem deeperTail_comp_fullTailMap : ColumnTails.tailBonding M h ≫ fullTailMap M h = 0 := by
  exact (cancel_mono (inclusion M h)).1 (by
    rw [Category.assoc, fullTailMap_inclusion, ColumnTails.tailBonding_inclusion_assoc,
      ColumnTails.inclusion_projection, zero_comp])

variable {H : GradedMixed R} (N : NegativeCyclicModel H p)
    (f : MixedMap G H) (g : M.complex ⟶ N.complex)
    (hg : IsNegativeCyclicMap f p M N g)

/-- Original coefficient maps induce their actual native map of finite column interval kernels. -/
def coefficientMap : interval M h ⟶ interval N h :=
  kernel.lift (bonding N h) (inclusion M h ≫ ColumnMaps.map f M N g hg l) (by
    rw [Category.assoc, ColumnMaps.map_bonding, ← Category.assoc, inclusion_bonding, zero_comp])

/-- The interval coefficient map retains the original finite-stage coefficient map. -/
@[reassoc (attr := simp)]
theorem coefficientMap_inclusion :
    coefficientMap M h N f g hg ≫ inclusion N h =
      inclusion M h ≫ ColumnMaps.map f M N g hg l := kernel.lift_ι _ _ _

/-- The actual interval, large stage and small stage coefficient maps form a map of extensions. -/
def sequenceMap : sequence M h ⟶ sequence N h where
  τ₁ := coefficientMap M h N f g hg
  τ₂ := ColumnMaps.map f M N g hg l
  τ₃ := ColumnMaps.map f M N g hg k
  comm₁₂ := coefficientMap_inclusion M h N f g hg
  comm₂₃ := ColumnMaps.map_bonding f M N g hg h

/-- Full-model coefficient maps commute with the actual full-tail-to-finite-interval comparison. -/
theorem coefficientMap_fullTailMap :
    ColumnTails.coefficientMap M N f g hg k ≫ fullTailMap N h =
      fullTailMap M h ≫ coefficientMap M h N f g hg := by
  exact (cancel_mono (inclusion N h)).1 (by
    simp only [Category.assoc, fullTailMap_inclusion,
      ColumnTails.coefficientMap_inclusion_assoc, coefficientMap_inclusion,
      fullTailMap_inclusion_assoc, ← ColumnMaps.projection_map f M N g hg l])

/-- The actual finite column extension has its native cohomological connecting map. -/
def connecting (n : ℤ) : (complex M k).homology n ⟶ (interval M h).homology (n + 1) :=
  (sequence_shortExact M h).δ n (n + 1) (by rfl)

/-- The original coefficient maps intertwine the finite-extension connecting homomorphisms. -/
@[reassoc]
theorem connecting_naturality (n : ℤ) :
    connecting M h n ≫ homologyMap (coefficientMap M h N f g hg) (n + 1) =
      homologyMap (ColumnMaps.map f M N g hg k) n ≫ connecting N h n :=
  HomologicalComplex.HomologySequence.δ_naturality (sequenceMap M h N f g hg)
    (sequence_shortExact M h) (sequence_shortExact N h) n (n + 1) (by rfl)

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FiniteExtensions
