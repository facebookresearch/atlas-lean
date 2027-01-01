/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Time-dependent fossilized birth–death tree densities

A tree starts with one lineage of age `T` and runs towards age zero. Record events in order
of decreasing age. Each split replaces one lineage by two, a tip ends one and a mark leaves
its lineage alive. In a complete tree a tip is a death and every fossil is a mark. In the
reconstructed tree a tip is a fossil with no later sample on its lineage or descendants;
a mark is a sampled ancestor. Sampling itself never kills the lineage.

The densities are per ranked planar tree, not summed over trees with the same event list.
The choice of which living lineage undergoes each event does not enter the factors. An event
list is realizable exactly when there is a lineage to choose at every step, so comparison of
these densities needs no topology index in addition to the event list.

## References

* [K. Truman et al., *The Fossilized Birth-Death Model Is Identifiable*
  (Eqs. (1)–(4) and (10), Proposition 1, Definition 1)][truman2025fossilized]
  (not read; unverified).
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FossilizedBirthDeath

open MeasureTheory Set

/-- Speciation, extinction and non-removing fossil sampling rates as functions of age. -/
structure Rates where
  birth : ℝ → ℝ
  death : ℝ → ℝ
  fossil : ℝ → ℝ

/-- All three rates are nonnegative and Lebesgue integrable from the present to the origin. -/
def Rates.Valid (p : Rates) (T : ℝ) : Prop :=
  ∀ r ∈ ({p.birth, p.death, p.fossil} : Set (ℝ → ℝ)),
    (∀ t ∈ Icc 0 T, 0 ≤ r t) ∧ IntegrableOn r (Icc 0 T)

/-- Agreement of the three rates up to Lebesgue null sets on the observation interval. -/
def Rates.AgreeAE (p q : Rates) (T : ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 T),
    p.birth t = q.birth t ∧ p.death t = q.death t ∧ p.fossil t = q.fossil t

/-- Conditions for the no-sample equation in addition to `Valid`: a finite weighted birth
integral, and a present sampling probability `ρ` that is positive or, if zero, accompanied by
a positive fossil rate and continuity of all rates at the present from within the interval. -/
def Rates.SamplingConditions (p : Rates) (T ρ : ℝ) : Prop :=
  ρ ∈ Icc 0 1 ∧
  IntegrableOn (fun s => p.birth s * Real.exp (-(∫ u in (0 : ℝ)..s,
    p.birth u - p.death u - p.fossil u))) (Icc 0 T) ∧
  (0 < ρ ∨ (0 < p.fossil 0 ∧ ContinuousWithinAt p.birth (Icc 0 T) 0 ∧
    ContinuousWithinAt p.death (Icc 0 T) 0 ∧ ContinuousWithinAt p.fossil (Icc 0 T) 0))

/-- Extended solution of the no-sampled-descendant equation with initial value `1 - ρ`.
The integral identity enforces absolute continuity, not just a derivative a.e. -/
def Rates.IsNoSampleSolution (p : Rates) (T ρ : ℝ) (E : ℝ → ℝ) : Prop :=
  let rhs := fun u => -(p.birth u + p.death u + p.fossil u) * E u +
    p.birth u * E u ^ 2 + p.death u
  IntegrableOn rhs (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, E t = 1 - ρ + ∫ u in (0 : ℝ)..t, rhs u

/-- Single-lineage no-event factor `Ψ` between age `t ≥ 0` and the present for valid rates. -/
noncomputable def Rates.noEvent (p : Rates) (t : ℝ) : ℝ :=
  Real.exp (-(∫ u in (0 : ℝ)..t, p.birth u + p.death u + p.fossil u))

/-- Reconstructed branch factor `Φ` relative to the present, including hidden splits with
one unsampled daughter. -/
noncomputable def Rates.branchFactor (p : Rates) (E : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ u in (0 : ℝ)..t, 2 * p.birth u * E u - p.birth u - p.death u - p.fossil u)

/-- Non-present vertices in a ranked tree: a binary split, a terminal tip or a unary mark. -/
inductive Event where
  | split
  | tip
  | mark
  deriving DecidableEq

variable {n : ℕ}

/-- Number of lineages after the first `k` events of a feasible history. On arbitrary lists
this counts one plus splits minus tips in the prefix, with subtraction truncated at zero. -/
def lineages (e : Fin n → Event) (k : ℕ) : ℕ :=
  1 + (Finset.univ.filter fun i => i.val < k ∧ e i = .split).card -
    (Finset.univ.filter fun i => i.val < k ∧ e i = .tip).card

/-- Equality a.e. in event ages for every realizable ranked history. This includes the mass
of the no-event history (`n = 0`), and permits extinction at the final event. -/
def SameDensities (T : ℝ) (f g : ∀ {n : ℕ}, (Fin n → Event) → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (n : ℕ) (e : Fin n → Event), (∀ i : Fin n, 0 < lineages e i.val) →
    ∀ᵐ t : Fin n → ℝ, StrictAnti t → (∀ i, t i ∈ Ioo 0 T) → f e t = g e t

/-- Complete-tree density on a feasible history with decreasing event ages in `(0,T)`.
Extant lineages are counted regardless of present-day sampling. -/
noncomputable def Rates.completeDensity (p : Rates) (T : ℝ) (e : Fin n → Event)
    (t : Fin n → ℝ) : ℝ :=
  p.noEvent T * ∏ i, match e i with
    | .split => p.birth (t i) * p.noEvent (t i)
    | .tip => p.death (t i) / p.noEvent (t i)
    | .mark => p.fossil (t i)

/-- Reconstructed-tree density conditioned on at least one sample, for a feasible history
with decreasing event ages in `(0,T)` and no-sample probability `E` with `E T < 1`.
Each observed present tip contributes `ρ`. A fossil tip, unlike a sampled ancestor, requires
no subsequent sample. The formula divides by zero as zero outside the conditioning domain. -/
noncomputable def Rates.reconstructedDensity (p : Rates) (T ρ : ℝ) (E : ℝ → ℝ)
    (e : Fin n → Event) (t : Fin n → ℝ) : ℝ :=
  p.branchFactor E T / (1 - E T) * ρ ^ lineages e n * ∏ i, match e i with
    | .split => p.birth (t i) * p.branchFactor E (t i)
    | .tip => p.fossil (t i) * E (t i) / p.branchFactor E (t i)
    | .mark => p.fossil (t i)

end Domains.Biology.Phylogenetics.FossilizedBirthDeath
