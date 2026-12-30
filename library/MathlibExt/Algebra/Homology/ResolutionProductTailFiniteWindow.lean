/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.ResolutionProductTailFiniteQuotients

/-!
# Shifted physical product-tail quotient sequences

The actual window [p+1,p+1+r) maps to [p,p+r). Its upper boundary map is
the original later-tail inclusion at p+r, and its lower boundary map is
the original inclusion at p. The connecting maps retain both through the
native homology-sequence naturality equation.
-/

@[expose] public section

open CategoryTheory Limits

universe u v

namespace HomologicalComplex₂

noncomputable section

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)]

/-- The original tail inclusion and its actual physical finite quotient. -/
def dualResolutionFiniteWindowShortComplex (p r : ℤ) (hr : 0 ≤ r) :
    ShortComplex (CochainComplex D ℤ) :=
  ShortComplex.cokernelSequence (K.dualResolutionTailMap p (p + r) (by omega))

/-- The physical finite window sequence is short exact by the actual
monomorphism of the chosen product tails. -/
theorem dualResolutionFiniteWindowShortComplex_shortExact
    (p r : ℤ) (hr : 0 ≤ r) :
    (K.dualResolutionFiniteWindowShortComplex p r hr).ShortExact :=
  { exact := ShortComplex.cokernelSequence_exact _
    mono_f := K.dualResolutionTailMap_mono p (p + r) (by omega)
    epi_g := by
      change Epi (cokernel.π (K.dualResolutionTailMap p (p + r) (by omega)))
      infer_instance }

/-- The actual shifted-window map of tail sequences, retaining its upper
and lower cut maps and the original adjacent quotient map. -/
def dualResolutionFiniteWindowShortComplexShiftMap
    (p r : ℤ) (hr : 0 ≤ r) :
    K.dualResolutionFiniteWindowShortComplex (p + 1) r hr ⟶
      K.dualResolutionFiniteWindowShortComplex p r hr where
  τ₁ := K.dualResolutionTailMap (p + r) (p + 1 + r) (by omega)
  τ₂ := K.dualResolutionTailMap p (p + 1) (by omega)
  τ₃ := K.dualResolutionFiniteQuotientAdjacentTailMap p r hr
  comm₁₂ := by
    dsimp only [dualResolutionFiniteWindowShortComplex, ShortComplex.cokernelSequence]
    rw [K.dualResolutionTailMap_comp p (p + r) (p + 1 + r) (by omega) (by omega),
      K.dualResolutionTailMap_comp p (p + 1) (p + 1 + r) (by omega) (by omega)]
  comm₂₃ := by
    dsimp only [dualResolutionFiniteWindowShortComplex, ShortComplex.cokernelSequence]
    exact (K.dualResolutionFiniteQuotientAdjacentTailMap_π p r hr).symm

/-- Shifted-window connecting maps commute with the actual quotient map
and the upper boundary inclusion. The equality is native delta naturality
for the map retaining both physical cuts. -/
@[reassoc]
theorem dualResolutionFiniteWindowConnecting_shift_naturality
    (p r n : ℤ) (hr : 0 ≤ r) :
    (K.dualResolutionFiniteWindowShortComplex_shortExact (p + 1) r hr).δ
        n (n + 1) rfl ≫
      HomologicalComplex.homologyMap
        (K.dualResolutionTailMap (p + r) (p + 1 + r) (by omega)) (n + 1) =
    HomologicalComplex.homologyMap
        (K.dualResolutionFiniteQuotientAdjacentTailMap p r hr) n ≫
      (K.dualResolutionFiniteWindowShortComplex_shortExact p r hr).δ n (n + 1) rfl := by
  let φ : K.dualResolutionFiniteWindowShortComplex (p + 1) r hr ⟶
      K.dualResolutionFiniteWindowShortComplex p r hr :=
    K.dualResolutionFiniteWindowShortComplexShiftMap p r hr
  change (K.dualResolutionFiniteWindowShortComplex_shortExact (p + 1) r hr).δ
      n (n + 1) rfl ≫ HomologicalComplex.homologyMap φ.τ₁ (n + 1) =
    HomologicalComplex.homologyMap φ.τ₃ n ≫
      (K.dualResolutionFiniteWindowShortComplex_shortExact p r hr).δ n (n + 1) rfl
  exact HomologicalComplex.HomologySequence.δ_naturality φ
    (K.dualResolutionFiniteWindowShortComplex_shortExact (p + 1) r hr)
    (K.dualResolutionFiniteWindowShortComplex_shortExact p r hr) n (n + 1) rfl

end

end HomologicalComplex₂
