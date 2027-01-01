/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnTower
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Actual tail kernels of finite negative-column quotients

The finite projection is an epimorphism of actual cochain complexes.
We call its native kernel the tail; the kernel sequence is short exact. Bonding maps induce genuine inclusions
of deeper tails. Normalized coefficient maps induce the actual tail and
quotient sequence maps, compatible with these inclusions.

These are cochain-level column filtration statements. No coefficient
Milnor, homology-limit or periodic outcome is asserted.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FiniteColumns

universe u

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnTails

variable {R : Type u} [CommRing R] {G : GradedMixed R} {p : ℤ}
    (M : NegativeCyclicModel G p)

/-- The actual native cochain kernel of the width-k column projection. -/
def tail (k : ℕ) : CochainComplex (ModuleCat.{u} R) ℤ := kernel (projection M k)

/-- The original tail inclusion is the native kernel map of complexes. -/
def inclusion (k : ℕ) : tail M k ⟶ M.complex := kernel.ι (projection M k)

local instance (k : ℕ) : Mono (inclusion M k) :=
  inferInstanceAs (Mono (kernel.ι (projection M k)))

/-- A tail is annihilated by its actual finite-column quotient map. -/
@[reassoc (attr := simp)]
theorem inclusion_projection (k : ℕ) : inclusion M k ≫ projection M k = 0 :=
  kernel.condition _

/-- The original negative complex has its actual tail/finite-column quotient short complex. -/
def quotientSequence (k : ℕ) : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ) :=
  ShortComplex.mk (inclusion M k) (projection M k) (inclusion_projection M k)

/-- Native kernels and the earned finite projection epimorphism give the actual tail quotient SES. -/
theorem quotientSequence_shortExact (k : ℕ) : (quotientSequence M k).ShortExact where
  exact := ShortComplex.exact_kernel (projection M k)
  mono_f := inferInstanceAs (Mono (inclusion M k))
  epi_g := FiniteColumns.projection_epi M k

/-- Forgetting higher columns induces the actual map from a deeper kernel tail to an earlier one. -/
def tailBonding {k l : ℕ} (h : k ≤ l) : tail M l ⟶ tail M k :=
  kernel.lift (projection M k) (inclusion M l) (by
    rw [← projection_bonding M h, ← Category.assoc, inclusion_projection, zero_comp])

/-- The tail bonding retains its original inclusion into the full negative complex. -/
@[reassoc (attr := simp)]
theorem tailBonding_inclusion {k l : ℕ} (h : k ≤ l) :
    tailBonding M h ≫ inclusion M k = inclusion M l := kernel.lift_ι _ _ _

/-- Actual tail bonding is the identity at equal widths. -/
@[simp]
theorem tailBonding_refl (k : ℕ) : tailBonding M (le_refl k) = 𝟙 (tail M k) := by
  exact (cancel_mono (inclusion M k)).1
    (Eq.trans (tailBonding_inclusion M (le_refl k)) (Category.id_comp (inclusion M k)).symm)

/-- Actual tail inclusions compose in the original order. -/
theorem tailBonding_comp {k l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) :
    tailBonding M hlm ≫ tailBonding M hkl = tailBonding M (hkl.trans hlm) := by
  exact (cancel_mono (inclusion M k)).1 (by
    simp only [Category.assoc, tailBonding_inclusion])

variable {H : GradedMixed R} (N : NegativeCyclicModel H p)
    (f : MixedMap G H) (g : M.complex ⟶ N.complex)
    (hg : IsNegativeCyclicMap f p M N g)

/-- An original normalized coefficient map induces the actual native map of each kernel tail. -/
def coefficientMap (k : ℕ) : tail M k ⟶ tail N k :=
  kernel.lift (projection N k) (inclusion M k ≫ g) (by
    rw [Category.assoc, ← ColumnMaps.projection_map f M N g hg k,
      ← Category.assoc, inclusion_projection, zero_comp])

/-- The tail coefficient map retains the original full-model coefficient map. -/
@[reassoc (attr := simp)]
theorem coefficientMap_inclusion (k : ℕ) :
    coefficientMap M N f g hg k ≫ inclusion N k = inclusion M k ≫ g :=
  kernel.lift_ι _ _ _

/-- Original coefficient maps commute with the actual deeper-tail inclusions. -/
theorem coefficientMap_tailBonding {k l : ℕ} (h : k ≤ l) :
    coefficientMap M N f g hg l ≫ tailBonding N h =
      tailBonding M h ≫ coefficientMap M N f g hg k := by
  exact (cancel_mono (inclusion N k)).1 (by
    simp only [Category.assoc, tailBonding_inclusion, coefficientMap_inclusion,
      tailBonding_inclusion_assoc])

/-- The tail, full-model and finite coefficient maps form the quotient-sequence map. -/
def quotientSequenceMap (k : ℕ) : quotientSequence M k ⟶ quotientSequence N k where
  τ₁ := coefficientMap M N f g hg k
  τ₂ := g
  τ₃ := ColumnMaps.map f M N g hg k
  comm₁₂ := coefficientMap_inclusion M N f g hg k
  comm₂₃ := (ColumnMaps.projection_map f M N g hg k).symm

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnTails
