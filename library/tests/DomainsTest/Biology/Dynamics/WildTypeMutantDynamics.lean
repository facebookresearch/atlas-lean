/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.WildTypeMutantDynamics

/-! # Tests for wild-type and mutant dynamics under mutagenesis

Concrete-instance checks of `wildType_mutant_dynamics` with clearance `1`, replication `3`,
mutation rate `1 / 4`, and `m = 2`, `n = 5` marked positions: the initial values, the three
differential equations, the three closed forms, and positivity of the wild type. Checks of
`mutation_rate_threshold`: the closed form of the total virus at time `2`, growth at mutation
rate `1 / 4` (strictly increasing and unbounded), decline at `1 / 2`, the error threshold `1 / 2`
for replication `4`, clearance `1` and `m = 2`, and the sufficient, exact and necessary
logarithmic criteria.
-/

open Filter Topology

namespace DomainsTest.Biology.WildTypeMutantDynamics

open WantedExt.Biology.WildTypeMutantDynamicsWanted

/-- Initial wild-type abundance on the concrete instance. -/
example : (mutagenesisTrajectory 1 3 (1 / 4) 2 5 0).1 = 1 :=
  (wildType_mutant_dynamics 1 3 (1 / 4) 2 5).1

/-- Initial mutant abundance on the concrete instance. -/
example : (mutagenesisTrajectory 1 3 (1 / 4) 2 5 0).2 = 0 :=
  (wildType_mutant_dynamics 1 3 (1 / 4) 2 5).2.1

/-- Wild-type equation on the concrete instance. -/
example (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun t => (mutagenesisTrajectory 1 3 (1 / 4) 2 5 t).1)
      ((mutagenesisTrajectory 1 3 (1 / 4) 2 5 t).1 * (3 * (1 - 1 / 4) ^ (2 + 5) - 1)) t :=
  ((wildType_mutant_dynamics 1 3 (1 / 4) 2 5).2.2.1 t ht).1

/-- Mutant equation on the concrete instance. -/
example (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun t => (mutagenesisTrajectory 1 3 (1 / 4) 2 5 t).2)
      ((mutagenesisTrajectory 1 3 (1 / 4) 2 5 t).1 * 3 * (1 - 1 / 4) ^ 2 *
          (1 - (1 - 1 / 4) ^ 5) +
        (mutagenesisTrajectory 1 3 (1 / 4) 2 5 t).2 * (3 * (1 - 1 / 4) ^ 2 - 1)) t :=
  ((wildType_mutant_dynamics 1 3 (1 / 4) 2 5).2.2.1 t ht).2.1

/-- Total-virus equation on the concrete instance. -/
example (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt
      (fun t =>
        (mutagenesisTrajectory 1 3 (1 / 4) 2 5 t).1 + (mutagenesisTrajectory 1 3 (1 / 4) 2 5 t).2)
      (((mutagenesisTrajectory 1 3 (1 / 4) 2 5 t).1 + (mutagenesisTrajectory 1 3 (1 / 4) 2 5 t).2) *
        (3 * (1 - 1 / 4) ^ 2 - 1)) t :=
  ((wildType_mutant_dynamics 1 3 (1 / 4) 2 5).2.2.1 t ht).2.2

/-- Total-virus closed form on the concrete instance. -/
example (T : ℝ) (hT : 0 ≤ T) :
    (mutagenesisTrajectory 1 3 (1 / 4) 2 5 T).1 + (mutagenesisTrajectory 1 3 (1 / 4) 2 5 T).2 =
      Real.exp ((3 * (1 - 1 / 4) ^ 2 - 1) * T) :=
  ((wildType_mutant_dynamics 1 3 (1 / 4) 2 5).2.2.2 T hT).1

/-- Wild-type closed form on the concrete instance. -/
example (T : ℝ) (hT : 0 ≤ T) :
    (mutagenesisTrajectory 1 3 (1 / 4) 2 5 T).1 =
      Real.exp ((3 * (1 - 1 / 4) ^ (2 + 5) - 1) * T) :=
  ((wildType_mutant_dynamics 1 3 (1 / 4) 2 5).2.2.2 T hT).2.1

/-- Mutant closed form on the concrete instance. -/
example (T : ℝ) (hT : 0 ≤ T) :
    (mutagenesisTrajectory 1 3 (1 / 4) 2 5 T).2 =
      Real.exp ((3 * (1 - 1 / 4) ^ 2 - 1) * T) - Real.exp ((3 * (1 - 1 / 4) ^ (2 + 5) - 1) * T) :=
  ((wildType_mutant_dynamics 1 3 (1 / 4) 2 5).2.2.2 T hT).2.2

/-- The wild-type population stays positive on the concrete instance. -/
example (T : ℝ) (hT : 0 ≤ T) : 0 < (mutagenesisTrajectory 1 3 (1 / 4) 2 5 T).1 := by
  have h : (mutagenesisTrajectory 1 3 (1 / 4) 2 5 T).1 =
      Real.exp ((3 * (1 - 1 / 4) ^ (2 + 5) - 1) * T) :=
    ((wildType_mutant_dynamics 1 3 (1 / 4) 2 5).2.2.2 T hT).2.1
  rw [h]
  exact Real.exp_pos _

/-- Below the error threshold the total virus grows without bound: `3 (3 / 4)^2 > 1`. -/
example : Tendsto (fun t => (mutagenesisTrajectory 1 3 (1 / 4) 2 5 t).1 +
    (mutagenesisTrajectory 1 3 (1 / 4) 2 5 t).2) atTop atTop :=
  ((mutation_rate_threshold.1 1 3 (1 / 4) 2 5).2.1 (by norm_num)).2

/-- Above it the total virus declines to `0`: `3 (1 / 2)^2 < 1`. -/
example : Tendsto (fun t => (mutagenesisTrajectory 1 3 (1 / 2) 2 5 t).1 +
    (mutagenesisTrajectory 1 3 (1 / 2) 2 5 t).2) atTop (𝓝 0) :=
  ((mutation_rate_threshold.1 1 3 (1 / 2) 2 5).2.2 (by norm_num)).2

/-- The error threshold for replication `4`, clearance `1` and `m = 2` is `1 / 2`, and rates
above it suppress replication. -/
example : (1 - (1 / 4 : ℝ) ^ ((2 : ℝ)⁻¹) = 1 / 2) ∧
    ∀ u : ℝ, u < 1 → (4 * (1 - u) ^ 2 < 1 ↔ 1 / 2 < u) := by
  obtain ⟨-, -, -, huniq, hsep⟩ :=
    mutation_rate_threshold.2.2 1 4 2 one_pos (by norm_num) (by norm_num)
  have h : (1 / 2 : ℝ) = 1 - (1 / 4 : ℝ) ^ ((2 : ℝ)⁻¹) := by
    simpa using huniq (1 / 2) (by norm_num) (by norm_num)
  refine ⟨h.symm, fun u hu1 => ?_⟩
  rw [h]
  simpa using hsep u hu1

/-- The total virus is the exponential with rate `3 (3 / 4)^2 - 1 = 11 / 16` at time `2`. -/
example : (mutagenesisTrajectory 1 3 (1 / 4) 2 5 2).1 +
    (mutagenesisTrajectory 1 3 (1 / 4) 2 5 2).2 = Real.exp (11 / 8) := by
  have h := (mutation_rate_threshold.1 1 3 (1 / 4) 2 5).1 2 (by norm_num)
  simp only at h
  rw [h]
  norm_num

/-- The sufficient logarithmic criterion: `log 3 < 2 < 3 · (9 / 10)`, so mutation rate `9 / 10`
with `m = 3` suppresses replication at `b = 3`, `a = 1`. -/
example : 3 * (1 - 9 / 10 : ℝ) ^ 3 < 1 := by
  have hlog : Real.log (3 / 1) < (3 : ℕ) * (9 / 10 : ℝ) := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 1) (by norm_num)
    push_cast
    linarith
  exact (mutation_rate_threshold.2.1 1 3 (9 / 10) 3 one_pos (by norm_num)
    (by norm_num)).2.1 hlog

/-- The exact logarithmic criterion: mutation rate `1 / 2` with `m = 2` suppresses replication
at `b = 3`, `a = 1`, since `3 (1 / 2)^2 < 1`, so `log 3 < 2 log 2`. -/
example : Real.log (3 / 1) < (2 : ℕ) * Real.log (1 / (1 - 1 / 2)) :=
  (mutation_rate_threshold.2.1 1 3 (1 / 2) 2 one_pos (by norm_num) (by norm_num)).1.mp
    (by norm_num)

/-- The necessary logarithmic bound: since mutation rate `1 / 2` with `m = 2` suppresses
replication at `b = 3`, `a = 1`, `log 3 < 2 · ((1 / 2) / (1 - 1 / 2)) = 2`. -/
example : Real.log (3 / 1) < (2 : ℕ) * ((1 / 2 : ℝ) / (1 - 1 / 2)) :=
  (mutation_rate_threshold.2.1 1 3 (1 / 2) 2 one_pos (by norm_num) (by norm_num)).2.2
    (by norm_num)

/-- Below the error threshold the total virus is strictly increasing: its value at time `1` exceeds
its value at time `0`. -/
example :
    (mutagenesisTrajectory 1 3 (1 / 4) 2 5 0).1 + (mutagenesisTrajectory 1 3 (1 / 4) 2 5 0).2 <
      (mutagenesisTrajectory 1 3 (1 / 4) 2 5 1).1 + (mutagenesisTrajectory 1 3 (1 / 4) 2 5 1).2 :=
  ((mutation_rate_threshold.1 1 3 (1 / 4) 2 5).2.1 (by norm_num)).1 (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr zero_le_one) zero_lt_one

end DomainsTest.Biology.WildTypeMutantDynamics
