/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.CoherentEuler.TwistPolynomial
import MathlibExt.AlgebraicGeometry.CoherentEuler.Components

/-!
# Tests of the support and twist formulas

Compare the two component sums on the structure sheaf in pure dimension, and test the
polynomial at support dimension zero and at a non-sharp dimension bound.
-/

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

open CoherentCurveLinearSeries SchemeComponentIntersectionModels RelativeDeterminantPairings

universe u

-- The sum indexed by given reduced components agrees with the intrinsic sum over points.
example {X : Scheme.{0}} {K : Type} [Field K] (f : X ⟶ Spec (.of K)) [IsProper f] {d : ℕ}
    (hd : IsPureRelativeDimension f d) (hx : topologicalKrullDim X ≤ d)
    (L : Fin d → X.Modules) (hL : ∀ j, IsLineBundle (L j)) (S : ComponentSources X) :
    letI := S.finite
    let P := {x : X | x ∈ Set.univ ∧ topologicalKrullDim (closure {x}) = d}
    (∑ C : Component X,
      ((componentLength (S.frame C)).toNat : ℤ) * mix f d L (compSheaf (S.frame C))) =
      ∑ᶠ x : P, ((Module.length (X.presheaf.stalk x.val)
        ((structureModule X).presheaf.stalk x.val)).toNat : ℤ) *
          mix (ptClosureι x.val ≫ f) d
            (fun j ↦ (Scheme.Modules.pullback (ptClosureι x.val)).obj (L j))
            (structureModule (ptClosure x.val)) := by
  have hu := (topologicalKrullDim_subspace_le X Set.univ).trans hx
  exact (mix_structureModule f d hd L hL S).symm.trans
    (mix_support_components f L hL isCoh_structureModule isClosed_univ (suppIn_univ _) hu).2.2

variable {X : Scheme.{u}} {K : Type u} [Field K] (f : X ⟶ Spec (.of K)) [IsProper f]
    {L F : X.Modules} (hL : IsLineBundle L) (hF : IsCoh F) {T : Set X}
    (ht : IsClosed T) (hs : SuppIn F T)

include hL hF ht hs

-- Tensoring by any number of copies of the line bundle preserves χ on a finite support.
example (hd : topologicalKrullDim T ≤ 0) (n : ℕ) :
    chi f ((fun E ↦ L ⊗ E)^[n] F) = chi f F := by
  obtain ⟨P, _, he, hΔ, _⟩ := exists_polynomial_chi_twists f hL hF ht hs (d := 0) (by simpa)
  exact_mod_cast (he n).symm.trans (hΔ n)

-- A bound above the support dimension gives a zero coefficient in that degree.
example {d : ℕ} (hd : topologicalKrullDim T < d) :
    ∃ P : Polynomial ℚ, (∀ n : ℕ, P.eval (n : ℚ) = (chi f ((fun E ↦ L ⊗ E)^[n] F) : ℚ)) ∧
      P.coeff d = 0 := by
  obtain ⟨P, _, he, _, hc, _⟩ := exists_polynomial_chi_twists f hL hF ht hs hd.le
  refine ⟨P, he, ?_⟩
  rw [hc, mix_eq_zero f _ _ (fun _ ↦ hL) hF ht hs hd, Int.cast_zero, zero_div]

end MathlibExt.AlgebraicGeometry.ModulesCohomology
