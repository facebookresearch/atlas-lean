/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Exact cycle sequences in an acyclic cochain tail

The cycles in adjacent degrees form the canonical sequence from cycles to
the intervening term and then to the next cycles. It is always exact at
the intervening term. Vanishing cohomology in the next degree makes the
last map epic, so an acyclic tail supplies genuine short exact sequences.
These are object and map statements, with no derived-vanishing premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Category Limits HomologicalComplex

universe u v

namespace CochainComplex.OrdinaryRightDerivedAmplitude

variable {C : Type u} [Category.{v} C] [Abelian C]
  (I : CochainComplex C ℤ) (i : ℤ)

/-- The canonical sequence from cycles in degree `i` through the term
in degree `i` to cycles in degree `i + 1`. -/
def cycleShortComplex : ShortComplex C where
  X₁ := I.cycles i
  X₂ := I.X i
  X₃ := I.cycles (i + 1)
  f := I.iCycles i
  g := I.toCycles i (i + 1)
  zero := by
    apply (cancel_mono (I.iCycles (i + 1))).1
    simp only [Category.assoc, HomologicalComplex.toCycles_i,
      HomologicalComplex.iCycles_d, zero_comp]

/-- The first map of the canonical cycle sequence is the native kernel inclusion. -/
instance cycleShortComplex_mono_f : Mono (cycleShortComplex I i).f := by
  change Mono (I.iCycles i)
  infer_instance

/-- The cycle sequence is exact at its middle term before any tail
acyclicity assumption is made. -/
lemma cycleShortComplex_exact : (cycleShortComplex I i).Exact := by
  let S : ShortComplex C := ShortComplex.mk (I.iCycles i) (I.d i (i + 1))
    (I.iCycles_d i (i + 1))
  have hS : S.Exact := ShortComplex.exact_of_f_is_kernel (S := S)
    (I.cyclesIsKernel (i := i) (j := i + 1) (by simp))
  let φ : cycleShortComplex I i ⟶ S :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := I.iCycles (i + 1)
      comm₁₂ := by simp [cycleShortComplex, S]
      comm₂₃ := by simp [cycleShortComplex, S, HomologicalComplex.toCycles_i] }
  letI : Epi φ.τ₁ :=
    inferInstanceAs (Epi (𝟙 (I.cycles i) : I.cycles i ⟶ I.cycles i))
  letI : IsIso φ.τ₂ :=
    inferInstanceAs (IsIso (𝟙 (I.X i) : I.X i ⟶ I.X i))
  letI : Mono φ.τ₃ :=
    inferInstanceAs (Mono (I.iCycles (i + 1) : I.cycles (i + 1) ⟶ I.X (i + 1)))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hS

/-- Actual vanishing in the next cohomology degree makes the cycle
sequence surjective onto the next cycles. -/
lemma cycleShortComplex_epi_g (h : IsZero (I.homology (i + 1))) :
    Epi (cycleShortComplex I i).g := by
  let S := I.sc' i (i + 1) (i + 2)
  have hi : (ComplexShape.up ℤ).prev (i + 1) = i := by simp
  have hk : (ComplexShape.up ℤ).next (i + 1) = i + 2 := by simp; omega
  have hS : S.Exact := (HomologicalComplex.exactAt_iff' (K := I) (i := i)
    (j := i + 1) (k := i + 2) hi hk).1
    ((I.exactAt_iff_isZero_homology (i + 1)).2 h)
  letI : Epi S.toCycles := hS.epi_toCycles
  let e := I.cyclesIsoSc' i (i + 1) (i + 2) hi hk
  have hg : I.toCycles i (i + 1) = S.toCycles ≫ e.inv := by
    have h' := congrArg (fun f : I.X i ⟶ S.cycles => f ≫ e.inv)
      (I.toCycles_cyclesIsoSc'_hom i (i + 1) (i + 2) hi hk)
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h'
  change Epi (I.toCycles i (i + 1))
  rw [hg]
  infer_instance

/-- Vanishing of the next cohomology object yields the actual cycle
short exact sequence used for ordinary dimension shifting. -/
lemma cycleShortComplex_shortExact (h : IsZero (I.homology (i + 1))) :
    (cycleShortComplex I i).ShortExact where
  exact := cycleShortComplex_exact I i
  mono_f := inferInstance
  epi_g := cycleShortComplex_epi_g I i h

end CochainComplex.OrdinaryRightDerivedAmplitude
