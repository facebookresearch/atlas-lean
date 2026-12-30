/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.TimeDependentFossilizedBirthDeath
import Mathlib.Data.Fin.VecNotation

/-! # Boundary cases of fossilized birth–death tree densities -/

open Domains.Biology.Phylogenetics.FossilizedBirthDeath
open Event

-- An ancestor keeps the lineage alive, while a tip ends it even if a later split is listed.
example : lineages ![mark, tip] 1 = 1 ∧ lineages ![mark, tip] 2 = 0 ∧
    lineages ![tip, split] 1 = 0 := by decide

variable (p : Rates) (T ρ s : ℝ) (E : ℝ → ℝ)

-- The no-event history has a single extant lineage, not zero lineages.
example : p.completeDensity T ![] ![] = p.noEvent T := by
  simp [Rates.completeDensity]

example : p.reconstructedDensity T ρ E ![] ![] = p.branchFactor E T / (1 - E T) * ρ := by
  simp [Rates.reconstructedDensity, lineages]

-- The zero-dimensional a.e. comparison really tests the no-event mass.
example (q : Rates) (h : SameDensities T (p.completeDensity T) (q.completeDensity T)) :
    p.noEvent T = q.noEvent T := by
  obtain ⟨t, ht⟩ := (h 0 ![] (fun i => Fin.elim0 i)).exists
  simpa [Rates.completeDensity] using ht (fun {i} => Fin.elim0 i) (fun i => Fin.elim0 i)

-- Fossil-only sampling is admissible at ρ = 0 even though E starts at one.
example : (Rates.mk (fun _ => 0) (fun _ => 0) (fun _ => 1)).SamplingConditions T 0 := by
  simp [Rates.SamplingConditions, Set.mem_Icc, continuousWithinAt_const]

-- With no deaths and full present sampling, no lineage can escape observation.
example : (Rates.mk p.birth (fun _ => 0) p.fossil).IsNoSampleSolution T 1 (fun _ => 0) := by
  simp [Rates.IsNoSampleSolution]

-- One split entails two independent present samples.
example : p.reconstructedDensity T ρ E ![split] ![s] =
    p.branchFactor E T / (1 - E T) * ρ ^ 2 * (p.birth s * p.branchFactor E s) := by
  have h : lineages ![split] 1 = 2 := by decide
  simp [Rates.reconstructedDensity, h]

-- A terminal fossil can be observed even at zero present sampling probability.
example : p.reconstructedDensity T 0 E ![tip] ![s] =
    p.branchFactor E T / (1 - E T) * (p.fossil s * E s / p.branchFactor E s) := by
  have h : lineages ![tip] 1 = 0 := by decide
  simp [Rates.reconstructedDensity, h]

-- A lone mark, unlike a terminal fossil, needs a sample at the present.
example : p.reconstructedDensity T 0 E ![mark] ![s] = 0 := by
  have h : lineages ![mark] 1 = 1 := by decide
  simp [Rates.reconstructedDensity, h]

example : p.completeDensity T ![tip] ![s] = p.noEvent T * (p.death s / p.noEvent s) := by
  simp [Rates.completeDensity]
