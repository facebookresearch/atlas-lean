/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.PNat.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Admissible spectra for spinless modular crossing

The reduced partition function of a spinless spectrum, with its vacuum contribution separated,
and the admissibility predicate of the spectral relaxation of spinless modular crossing.

## i. Overview

`WantedExt.Physics.spinlessReducedPartition` is the reduced partition function, and
`WantedExt.Physics.admissibleSpinlessSpectrum` the admissibility predicate together with its
defining equivalence, as the subtype the planned page was stated with; both keep their names so
that their pages stay linked.

## ii. Key results

- `WantedExt.Physics.spinlessReducedPartition`: the reduced partition function `Ẑ(β)`.
- `WantedExt.Physics.admissibleSpinlessSpectrum`: admissibility of a spinless spectrum.

## iii. Table of contents

- A. The reduced partition function and admissibility

## iv. References

- *The spinless modular bootstrap at large central charge*, version 1 (November 2026), §2.1 and
  Definition 2.1, p. 8, https://hexagonmath.org/pdf/2611.00174v1#page=8.

## A. The reduced partition function and admissibility
-/

namespace WantedExt.Physics

/-- The reduced partition function, with the vacuum contribution separated from the primaries. -/
public noncomputable def spinlessReducedPartition (c : ℝ) (t d : ℕ+ → ℝ) (β : ℝ) : ℝ :=
  let a := (c - 1) / 12
  Real.exp (2 * Real.pi * β * a) * (1 - Real.exp (-2 * Real.pi * β)) ^ 2 +
    ∑' n : ℕ+, d n * Real.exp (-2 * Real.pi * β * t n)

/-- Specify admissibility for the spectral relaxation of spinless modular crossing.
For a common left and right central charge `c > 1`, put `c' = c - 1` and `a = c' / 12`.
The functions `t` and `d` index shifted dimensions `t n = Δ n - a` and positive real weights
by the positive natural numbers. Admissibility means that all nonvacuum dimensions exceed
`-a`, all weights are positive, and each bounded interval contains only finitely many indexed
levels. At every real `β > 0`, the spectral series converges and the reduced partition function
satisfies `Ẑ(β) = β⁻¹ Ẑ(1 / β)`.

The vacuum is at `t = -a`; its null descendants give the square factor in
`spinlessReducedPartition`. The shifted threshold is `t = 0`, and a primary is light when
`t n < 0`. The gap is `a + min_n t n`, with no ordering of the indices assumed.
Spinless crossing refers to zero angular potential and does not require zero primary spin.
The weights need not be integers, and admissibility asserts no realization by a conformal field
theory. The physical assumptions motivating this relaxation are unitarity, compactness, a unique
normalizable vacuum, positive left and right nonvacuum primary weights, and no extra currents or
nonvacuum null descendants. The standing assumption `c ≥ 40` belongs to later results.

Source: *The spinless modular bootstrap at large central charge*, version 1 (November 2026),
§2.1 and Definition 2.1, p. 8, https://hexagonmath.org/pdf/2611.00174v1#page=8;
standing charge assumption, p. 13, https://hexagonmath.org/pdf/2611.00174v1#page=13. -/
public def admissibleSpinlessSpectrum :
    { admissible : ℝ → (ℕ+ → ℝ) → (ℕ+ → ℝ) → Prop //
      ∀ (c : ℝ) (t d : ℕ+ → ℝ),
        admissible c t d ↔
          let a := (c - 1) / 12
          1 < c ∧
          (∀ n : ℕ+, -a < t n) ∧
          (∀ n : ℕ+, 0 < d n) ∧
          (∀ L U : ℝ, {n : ℕ+ | L ≤ t n ∧ t n ≤ U}.Finite) ∧
          (∀ β : ℝ, 0 < β → Summable (fun n : ℕ+ =>
            d n * Real.exp (-2 * Real.pi * β * t n))) ∧
          (∀ β : ℝ, 0 < β → spinlessReducedPartition c t d β =
            β⁻¹ * spinlessReducedPartition c t d (1 / β)) } :=
  ⟨fun c t d =>
    let a := (c - 1) / 12
    1 < c ∧
    (∀ n : ℕ+, -a < t n) ∧
    (∀ n : ℕ+, 0 < d n) ∧
    (∀ L U : ℝ, {n : ℕ+ | L ≤ t n ∧ t n ≤ U}.Finite) ∧
    (∀ β : ℝ, 0 < β → Summable (fun n : ℕ+ =>
      d n * Real.exp (-2 * Real.pi * β * t n))) ∧
    (∀ β : ℝ, 0 < β → spinlessReducedPartition c t d β =
      β⁻¹ * spinlessReducedPartition c t d (1 / β)),
    fun _ _ _ => Iff.rfl⟩

end WantedExt.Physics
