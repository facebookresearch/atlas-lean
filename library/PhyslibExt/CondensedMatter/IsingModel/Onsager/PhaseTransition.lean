/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Analysis/IsingPhaseTransition.lean` (leanprover/lean-eval), at commit
38361be884302c7edce1908c4aef8296eb2cb27e, for the statement of
`ising_2d_phase_transition` (manifest `manifests/problems/ising_2d_phase_transition.toml`, rev 1,
submitter Kim Morrison).
Copyright 2026 Lean FRO, LLC.
Authors: Kim Morrison
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

lean-eval ships no `NOTICE` file. ATLAS converted the benchmark theorem into a wanted declaration
and restated its docstring. The statement moved from
`WantedExt/Analysis/IsingPhaseTransitionWanted.lean`, in the `StatMech.Onsager.SquareLattice`
namespace, when ATLAS added the proof.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.PeriodicSquareLattice
public import Mathlib.Analysis.Analytic.Basic
import PhyslibExt.CondensedMatter.IsingModel.Onsager.PeriodicSquareLatticeLimit
import PhyslibExt.CondensedMatter.IsingModel.Onsager.CriticalNonAnalytic

/-!

# Onsager's phase transition for the two-dimensional Ising model

The free energy density of the zero-field square-lattice Ising model has a thermodynamic limit for
every real inverse temperature, and the limit is not real analytic at a positive critical point.

## i. Overview

For the periodic `L × L` square lattice, `log Z_L(β) / L²` converges, for every real `β`, to
Onsager's pressure at `|β|` (`tendsto_finiteIsingFreeEnergySeq`): for `β ≥ 0` this is Onsager's
formula, and a negative `β` changes `log Z_L` by at most `4 |β| L`. Onsager's pressure is not real
analytic at `β_c = ½ log (1 + √2)` (`ons_pressure_not_analyticAt`), and it agrees with the limit
near `β_c`. So the proof takes `F β = ons_pressure |β|` and `β_c = ons_betaC`.

## ii. Key results

- `ising_2d_phase_transition` : the limit exists for every `β` and is not analytic at `β_c > 0`

## iii. Table of contents

- A. The phase transition

## iv. References

- L. Onsager, *Crystal statistics. I. A two-dimensional model with an order-disorder transition*,
  Phys. Rev. 65 (1944) 117-149
- O. Knill, *Some fundamental theorems in mathematics*, arXiv:1807.08416, §158

-/

@[expose] public section

open Filter
open scoped Topology

namespace StatMech.Onsager.SquareLattice

/-! ## A. The phase transition -/

/-- **Onsager's phase transition for the two-dimensional Ising model.** For a positive integer $L$
and real $\beta$, let $Z_L(\beta)$ be the partition function of the zero-field ferromagnetic Ising
model on the periodic $L \times L$ square lattice at inverse temperature $\beta$. There exist a
function $F : \mathbb{R} \to \mathbb{R}$ and a real number $\beta_c > 0$ such that, for every real
$\beta$, $\log Z_{n+1}(\beta) / (n+1)^2$ converges to $F(\beta)$ as $n \to \infty$, and $F$ is not
real analytic at $\beta_c$.

Source: L. Onsager, *Crystal statistics I*, Phys. Rev. 65 (1944). Knill, §158. Via
leanprover/lean-eval@38361be, problem `ising_2d_phase_transition`. -/
theorem ising_2d_phase_transition :
    ∃ (F : ℝ → ℝ) (βc : ℝ),
      0 < βc ∧
        (∀ β : ℝ,
          Tendsto (fun n : ℕ => finiteIsingFreeEnergySeq n β) atTop (𝓝 (F β))) ∧
        ¬ AnalyticAt ℝ F βc := by
  refine ⟨fun β => ons_pressure |β|, ons_betaC, ons_betaC_pos,
    tendsto_finiteIsingFreeEnergySeq, fun h => ons_pressure_not_analyticAt (h.congr ?_)⟩
  filter_upwards [lt_mem_nhds ons_betaC_pos] with β hβ
  rw [abs_of_pos hβ]

end StatMech.Onsager.SquareLattice
