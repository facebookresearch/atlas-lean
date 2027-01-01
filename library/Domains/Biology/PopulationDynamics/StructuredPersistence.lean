/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Structured populations in a stationary random environment

The state of the environment is a two-sided path. At each step we read coordinate zero,
update all species with the same community state, and shift the path. This keeps the dependence
between population and environment in the invariant laws, without imposing independent noise.

## References

* [G. Roth and S. J. Schreiber, *Persistence in fluctuating environments for interacting
  structured populations* (§§2, 3, 5.1 and 8.1)][roth2013persistence].
-/

@[expose] public section

noncomputable section

namespace Domains.Biology.PopulationDynamics.StructuredPersistence

open Filter MeasureTheory SymbolicDynamics.FullShift
open scoped ENNReal Matrix Matrix.Norms.Operator NNReal

variable {m : ℕ} {n : Fin m → ℕ} {E : Type*}

/-- A community of `m` species, with a row of `n i` nonnegative stage densities for species `i`.

Source: [G. Roth and S. J. Schreiber, *Persistence in fluctuating environments for interacting
structured populations* (§2, p. 3)][roth2013persistence]. -/
abbrev State (n : Fin m → ℕ) := (i : Fin m) → Fin (n i) → ℝ≥0

/-- Projection matrices indexed by the environment, the whole community and the species.
Entry `(j,k)` gives the contribution from stage `j` to stage `k`.

Source: [G. Roth and S. J. Schreiber, *Persistence in fluctuating environments for interacting
structured populations* (§2, pp. 3–4)][roth2013persistence]. -/
abbrev Projection (E : Type*) (n : Fin m → ℕ) :=
  E → State n → (i : Fin m) → Matrix (Fin (n i)) (Fin (n i)) ℝ≥0

/-- One step of the skew product. Coordinate zero supplies the first environment, and each
species multiplies its projection matrix on the left as a row vector. Thus `(ω,x)` goes to
`(t ↦ ω (t + 1), i ↦ x i ᵥ* A (ω 0) x i)`.

Source: [G. Roth and S. J. Schreiber, *Persistence in fluctuating environments for interacting
structured populations* (§8.1, (24) and the skew product, p. 23)][roth2013persistence]. -/
def skew (A : Projection E n) (z : (ℤ → E) × State n) : (ℤ → E) × State n :=
  (shift (1 : ℤ) z.1, fun i => z.2 i ᵥ* A (z.1 0) z.2 i)

/-- The first `t` matrices of species `i` multiplied in chronological order along the orbit
from `z`, with the identity at time zero.

Source: [G. Roth and S. J. Schreiber, *Persistence in fluctuating environments for interacting
structured populations* (§8.1, (25))][roth2013persistence]. -/
def projectionProduct (A : Projection E n) (z : (ℤ → E) × State n) (i : Fin m) :
    ℕ → Matrix (Fin (n i)) (Fin (n i)) ℝ≥0
  | 0 => 1
  | t + 1 =>
    let y := (skew A)^[t] z
    projectionProduct A z i t * A (y.1 0) y.2 i

/-- At time `t` the row of species `i` is its initial row times its `t`-step projection product.

Source: [G. Roth and S. J. Schreiber, *Persistence in fluctuating environments for interacting
structured populations* (§3.1, display before (3))][roth2013persistence]. -/
theorem iterate_snd_eq_vecMul (A : Projection E n) (z : (ℤ → E) × State n) (i : Fin m) (t : ℕ) :
    ((skew A)^[t] z).2 i = z.2 i ᵥ* projectionProduct A z i t := by
  induction t with
  | zero => simp [projectionProduct]
  | succ t ih =>
    rw [Function.iterate_succ_apply', projectionProduct, ← Matrix.vecMul_vecMul, ← ih]
    rfl

/-- The limsup of the logarithm of the maximum row sum of the `t`-step product divided by `t`.
The time-zero quotient and the logarithm of zero use Lean's value zero; the primitive sign
pattern with positive stage counts precludes a zero product.

Source: [G. Roth and S. J. Schreiber, *Persistence in fluctuating environments for interacting
structured populations* (§3.1, (4); §8.1, p. 25)][roth2013persistence]. -/
def growthRate (A : Projection E n) (z : (ℤ → E) × State n) (i : Fin m) : ℝ :=
  limsup (fun t : ℕ => Real.log ‖(projectionProduct A z i t).map NNReal.toReal‖ / t) atTop

/-- The states where the sum of stage densities of at least one species is at most `η`.
At zero this detects absence of a species, not just an empty stage.

Source: [G. Roth and S. J. Schreiber, *Persistence in fluctuating environments for interacting
structured populations* (§2, p. 4; §8.1, p. 26)][roth2013persistence]. -/
def nearExtinction (η : ℝ≥0) : Set (State n) := {x | ∃ i, ∑ j, x i j ≤ η}

/-- Positive numbers of species and stages and assumptions H2–H4: continuous nonnegative
entries, a fixed zero pattern per species matching a nonnegative matrix with a strictly positive
power of positive order, and a compact set `S` in which every trajectory eventually remains.

Source: [G. Roth and S. J. Schreiber, *Persistence in fluctuating environments for interacting
structured populations* (§2, H2–H4)][roth2013persistence]. -/
def IsAdmissible [TopologicalSpace E] (A : Projection E n) (S : Set (State n)) : Prop :=
  0 < m ∧ (∀ i, 0 < n i) ∧
    (∀ i j k, Continuous (fun z : E × State n => A z.1 z.2 i j k)) ∧
    (∀ i, ∃ P : Matrix (Fin (n i)) (Fin (n i)) ℝ, P.IsPrimitive ∧
      ∀ e x j k, A e x i j k = 0 ↔ P j k = 0) ∧
    IsCompact S ∧ ∀ z, ∀ᶠ t : ℕ in atTop, ((skew A)^[t] z).2 ∈ S

/-- A probability law of the environmental path and population, invariant under the skew product,
with environmental marginal `Q` and population almost surely in `S` with some species absent.

Source: [G. Roth and S. J. Schreiber, *Persistence in fluctuating environments for interacting
structured populations* (§8.1, Definition 8.2 and Theorem 8.5(i))][roth2013persistence]. -/
def IsBoundaryLaw [MeasurableSpace E] (A : Projection E n) (S : Set (State n))
    (Q : Measure (ℤ → E)) (μ : Measure ((ℤ → E) × State n)) : Prop :=
  IsProbabilityMeasure μ ∧ MeasurePreserving (skew A) μ μ ∧ μ.map Prod.fst = Q ∧
    μ (Prod.snd ⁻¹' (S ∩ nearExtinction 0)) = 1

/-- For every positive error there is a positive density threshold such that, almost surely,
from every state of `S` with all species present, the fraction of times from 1 through `t + 1`
with some species at or below threshold is eventually at most the error. The cutoff may depend
on both path and initial state. `empiricalMeasure` uses `t + 1` observations starting at its
argument, so we start it at the first update.

Source: [G. Roth and S. J. Schreiber, *Persistence in fluctuating environments for interacting
structured populations* (§2, (2) and Definition 2.1; §8.1, p. 26;
§8.5, p. 35)][roth2013persistence]. -/
def IsPersistent [MeasurableSpace E] (A : Projection E n) (S : Set (State n))
    (Q : Measure (ℤ → E)) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∃ η : ℝ≥0, 0 < η ∧ ∀ᵐ ω ∂Q, ∀ x ∈ S \ nearExtinction 0,
    ∀ᶠ t : ℕ in atTop,
      empiricalMeasure (skew A) (skew A (ω, x)) t (Prod.snd ⁻¹' nearExtinction η) ≤ (ε : ℝ≥0∞)

/-- One-species projection for larvae, pupae and adults, in that order. The environment is
`(ξ, log V)` with stage log shocks `ξ` at the current time and volume `V` at the next time.
For larval and adult densities `l` and `a`, the larva-to-pupa factor is `(1-μl) exp(ξ₁)`,
the pupa-to-adult factor is `exp(-κpa a/V + ξ₂)`, and the adult-to-larva and adult-to-adult
factors are `b exp(-(κel l + κea a)/V + ξ₀)` and `(1-μa) exp(ξ₂)`. All other entries vanish;
negative factors are replaced by zero.

Source: [G. Roth and S. J. Schreiber, *Persistence in fluctuating environments for interacting
structured populations* (§5.1, (14))][roth2013persistence]. -/
def lpaProjection (κel κea κpa μl μa b : ℝ) :
    Projection ((Fin 3 → ℝ) × ℝ) (fun _ : Fin 1 => 3) := fun e x _ =>
  let l : ℝ := x 0 0
  let a : ℝ := x 0 2
  let V := Real.exp e.2
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    !![0, (1 - μl) * Real.exp (e.1 1), 0;
       0, 0, Real.exp (-(κpa * a) / V + e.1 2);
       b * Real.exp (-(κel * l + κea * a) / V + e.1 0), 0, (1 - μa) * Real.exp (e.1 2)]
  B.map Real.toNNReal

end Domains.Biology.PopulationDynamics.StructuredPersistence
