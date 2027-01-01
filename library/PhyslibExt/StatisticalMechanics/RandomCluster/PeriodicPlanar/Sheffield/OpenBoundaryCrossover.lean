/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.OpenBoundaryCorridor

/-!
# Crossover between lower and upper boundary exits

Vertical translates of one source set exit through the lower and the upper boundary ray with
comparable probabilities.

## i. Overview

As the source `S` is shifted vertically, the probability of exiting through the lower ray below
`s` goes from (almost) the full exit probability to (almost) `0`, and the upper ray does the
opposite. A crossover argument with the square-root trick gives a shift `z` with both the lower
exit of `S + z` and the upper exit of `S + z + 1` (resp. `S + z + 1 + t` through the ray above
`s + t`) of probability at least `1 - √(1 - P(exit)) - ε`. Both results are unconditional
given FKG and translation invariance.

## ii. Key results

- `PeriodicPlaneEmbedding.exists_separated_infiniteOpenBoundaryRays_measureReal_ge`.

## iii. Table of contents

- A. Adjacent and separated crossovers

## iv. References

- S. Sheffield, *Random Surfaces*, Astérisque 304 (2005), Ch. 9.
-/

@[expose] public section

open Filter MeasureTheory Set

namespace StatMech.FK.PeriodicPlanar

open StatMech.Lattice

variable {V : Type*} [DecidableEq V] [Countable V]
  {P : PeriodicGraph V}

/-! ## A. Adjacent and separated crossovers -/

/-- A vertical shift `z` with the lower exit of `S + z` and the upper exit of `S + z + 1` both of
probability `≥ 1 - √(1 - P(exit)) - ε`. Special case `t = 0` of
`exists_separated_infiniteOpenBoundaryRays_measureReal_ge`. Assumes positive association (FKG) and
translation invariance for `mu`. -/
lemma PeriodicPlaneEmbedding.exists_adjacent_infiniteOpenBoundaryRays_measureReal_ge
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (hFKG : Universality.PositivelyAssociated mu) (hTI : P.IsTranslationInvariant mu)
    (r s : Real) (S : Set V) {epsilon : Real} (hepsilon : 0 < epsilon) :
    ∃ z : Int,
      1 - Real.sqrt (1 - mu.real
          (E.infiniteOpenBoundaryConnection r S)) - epsilon ≤
        mu.real (E.infiniteOpenBoundaryConnectionTo r
          (P.shift (verticalShift z) '' S)
          (E.lowerBoundaryRayVertices r s)) ∧
      1 - Real.sqrt (1 - mu.real
          (E.infiniteOpenBoundaryConnection r S)) - epsilon ≤
        mu.real (E.infiniteOpenBoundaryConnectionTo r
          (P.shift (verticalShift (z + 1)) '' S)
          (E.upperBoundaryRayVertices r s)) := by
  let F := mu.real (E.infiniteOpenBoundaryConnection r S)
  let source (t : Int) := P.shift (verticalShift t) '' S
  let lower (t : Int) := mu.real
    (E.infiniteOpenBoundaryConnectionTo r (source t) (E.lowerBoundaryRayVertices r s))
  let upper (t : Int) := mu.real
    (E.infiniteOpenBoundaryConnectionTo r (source t) (E.upperBoundaryRayVertices r s))
  have hfull (t : Int) : mu.real (E.infiniteOpenBoundaryConnection r (source t)) = F :=
    E.infiniteOpenBoundaryConnection_measureReal_vertical mu hTI t r S
  have hle (t : Int) (T : Set V) :
      mu.real (E.infiniteOpenBoundaryConnectionTo r (source t) T) ≤ F := by
    rw [← hfull t]
    exact measureReal_mono (E.infiniteOpenBoundaryConnectionTo_subset r _ _)
  have hmax (t : Int) : 1 - Real.sqrt (1 - F) ≤ max (lower t) (upper t) := by
    rw [← hfull t, ← E.infiniteOpenBoundaryConnectionTo_lower_union_upper r s]
    exact Universality.rsw_sqrt_trick mu hFKG
      (E.infiniteOpenBoundaryConnectionTo_isIncreasing r _ _)
      (E.infiniteOpenBoundaryConnectionTo_isIncreasing r _ _)
      (E.infiniteOpenBoundaryConnectionTo_measurableSet r _ _)
      (E.infiniteOpenBoundaryConnectionTo_measurableSet r _ _)
  -- Choose endpoints where the respective ray accounts for almost all exits.
  have hlowerEv : ∀ᶠ n : Nat in atTop, F - epsilon < lower (-(n : Int)) :=
    (tendsto_order.1 (E.shift_down_infiniteOpenLowerBoundary_tendsto_at mu hTI r s S)).1
      _ (sub_lt_self F hepsilon)
  have hupperEv : ∀ᶠ n : Nat in atTop, F - epsilon < upper (n : Int) :=
    (tendsto_order.1 (E.shift_up_infiniteOpenUpperBoundary_tendsto_at mu hTI r s S)).1
      _ (sub_lt_self F hepsilon)
  obtain ⟨N, hN, hNlower, hNupper⟩ :=
    ((eventually_ge_atTop 1).and (hlowerEv.and hupperEv)).exists
  have hstart : upper (-(N : Int)) ≤ lower (-(N : Int)) + epsilon :=
    (hle (-(N : Int)) (E.upperBoundaryRayVertices r s)).trans (sub_le_iff_le_add.mp hNlower.le)
  have hend : lower N ≤ upper N + epsilon :=
    (hle N (E.lowerBoundaryRayVertices r s)).trans (sub_le_iff_le_add.mp hNupper.le)
  -- Reindex the shifts from -N to N for the discrete crossover.
  let row (n : Nat) := (n : Int) - (N : Int)
  let k := 2 * N - 1
  have hlast : row (0 + k + 1) = N := by
    dsimp only [row, k]
    omega
  obtain ⟨t, _, _, htLower, htUpper⟩ :=
    exists_adjacent_approximate_preference_crossover (lower ∘ row) (upper ∘ row)
      epsilon 0 k hepsilon.le (by simpa [row] using hstart)
      (by simpa only [Function.comp_apply, hlast] using hend)
  refine ⟨row t, ?_, ?_⟩
  · exact sub_le_iff_le_add.mpr ((hmax (row t)).trans
      (max_le (le_add_of_nonneg_right hepsilon.le) htLower))
  · have hnext : row (t + 1) = row t + 1 := by
      dsimp only [row]
      omega
    rw [← hnext]
    exact sub_le_iff_le_add.mpr ((hmax (row (t + 1))).trans
      (max_le htUpper (le_add_of_nonneg_right hepsilon.le)))

/-- A vertical shift `z` with the lower exit of `S + z` below `s` and the upper exit of
`S + z + 1 + t` above `s + t` both of probability `≥ 1 - √(1 - P(exit)) - ε`. Assumes positive
association (FKG) and translation invariance for `mu`. -/
lemma PeriodicPlaneEmbedding.exists_separated_infiniteOpenBoundaryRays_measureReal_ge
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (hFKG : Universality.PositivelyAssociated mu) (hTI : P.IsTranslationInvariant mu)
    (r s : Real) (t : Int) (S : Set V)
    {epsilon : Real} (hepsilon : 0 < epsilon) :
    ∃ z : Int,
      1 - Real.sqrt (1 - mu.real
          (E.infiniteOpenBoundaryConnection r S)) - epsilon ≤
        mu.real (E.infiniteOpenBoundaryConnectionTo r
          (P.shift (verticalShift z) '' S)
          (E.lowerBoundaryRayVertices r s)) ∧
      1 - Real.sqrt (1 - mu.real
          (E.infiniteOpenBoundaryConnection r S)) - epsilon ≤
        mu.real (E.infiniteOpenBoundaryConnectionTo r
          (P.shift (verticalShift (z + 1 + t)) '' S)
          (E.upperBoundaryRayVertices r (s + t))) := by
  obtain ⟨z, hlower, hupper⟩ :=
    E.exists_adjacent_infiniteOpenBoundaryRays_measureReal_ge
      mu hFKG hTI r s S hepsilon
  refine ⟨z, hlower, ?_⟩
  have hmove := E.infiniteOpenUpperBoundaryConnection_measureReal_vertical
    mu hTI t r s (P.shift (verticalShift (z + 1)) '' S)
  have himage :
      P.shift (verticalShift t) ''
          (P.shift (verticalShift (z + 1)) '' S) =
        P.shift (verticalShift (z + 1 + t)) '' S :=
    P.shift_image_vertical_add (z + 1) t S
  rw [himage] at hmove
  rwa [hmove]

end StatMech.FK.PeriodicPlanar
