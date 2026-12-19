/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.InteractingTrajectories.System
public import MathlibExt.Probability.Process.PoissonProcess

/-!
# Poissonian interacting trajectories

This module defines the quantities of Proposition 3.5 and Corollary 3.7 of Friedl, Nemkin and Tóbiás
for the system of Poissonian interacting trajectories: births at the arrival times
`T_i = G_0 + ⋯ + G_{i-1}` of interarrival times `G` (`PoissonProcess.arrivalTime`), initial slopes
`A_i`, the number `N_t` of births up to `t` (`PoissonProcess.count`), the number `K_t` of kinks up
to `t` (`pitKinks`), the renewal extinction times `E_i` (`pitRenewalTime`) and the renewal cycles
(`pitCycle`).

The source works with the infinite system. Its restriction to `[0, t]` depends only on the births up
to `t`, so `K_t` and the renewal condition at `t` are taken here in the finite system of the births
`1, …, N_t`. The statements about these quantities, that `E K_t = O(t)` and that `K_t / t` converges
almost surely to `E K_{E_1} / E E_1 ∈ (0, ∞)`, are wanted
(`WantedExt.Biology.PoissonianInteractingTrajectoriesWanted`).

## References

* K. Friedl, V. Nemkin and A. Tóbiás, *Resident fitness computation in linear time and other
  algorithmic aspects of interacting trajectories*, Random Structures & Algorithms 69 (2026),
  e70087, https://doi.org/10.1002/rsa.70087; numbering of arXiv:2502.11561v4 (the version read).
-/

@[expose] public section

open Set Finset ProbabilityTheory

namespace Domains.Biology.PopulationGenetics.InteractingTrajectories

variable {Ω : Type*}

/-- **Birth times of Poissonian interacting trajectories.**
$T_i(\omega) = G_0(\omega) + \cdots + G_{i-1}(\omega)$, the $i$-th arrival time of the interarrival
times $G$, with $T_0(\omega) = 0$.

Source: introduced here, for the birth times of the system of Poissonian interacting trajectories of
Friedl, Nemkin and Tóbiás (Random Structures & Algorithms 69 (2026) e70087,
https://doi.org/10.1002/rsa.70087, Section 2; numbering of arXiv:2502.11561v4 (the version read)),
which are stated there as the arrival times of a Poisson process of intensity $\lambda > 0$, with
independent exponential gaps. -/
noncomputable def pitBirth (G : ℕ → Ω → ℝ) (ω : Ω) (i : ℕ) : ℝ :=
  PoissonProcess.arrivalTime G i ω

/-- **Number of births of Poissonian interacting trajectories.** $N_s(\omega)$: the number of
$i \ge 1$ with $T_i(\omega) \le \max(s, 0)$, and $0$ if there are infinitely many.

Source: Friedl, Nemkin and Tóbiás, Random Structures & Algorithms 69 (2026) e70087,
https://doi.org/10.1002/rsa.70087, Section 3 before Proposition 3.5,
$N_t = |\{i \ge 1 : T_i \le t\}|$; numbering of arXiv:2502.11561v4 (the version read). -/
noncomputable def pitCount (G : ℕ → Ω → ℝ) (s : ℝ) (ω : Ω) : ℕ :=
  PoissonProcess.count G s.toNNReal ω

-- The kinks up to the time `T` of the input `t, a` of size `n`: the sum, over the resident
-- change times `s ≤ T`, of the number of indices at a positive height at `s` whose slope changes.
noncomputable def kinksUpTo (n : ℕ) (t a : ℕ → ℝ) (T : ℝ) : ℕ :=
  ∑ᶠ (s : ℝ) (_ : IsResidentChangeTime n t a s ∧ s ≤ T),
    ((range (n + 1)).filter fun i =>
      0 < height n t a i s ∧ leftSlope n t a i s ≠ slope n t a i s).card

/-- **Kinks of Poissonian interacting trajectories up to a time.** $K_T(\omega)$: for the system of
the births $T_1(\omega), \ldots, T_{N_T(\omega)}(\omega)$ with the initial slopes
$A_1(\omega), \ldots, A_{N_T(\omega)}(\omega)$, the sum, over its resident change times $s \le T$,
of the number of its indices $i$ with $h_i(s) > 0$ and $v_i(s-) \ne v_i(s)$, and $0$ if there are
infinitely many such times.

Source: introduced here, for $K_t$ of Friedl, Nemkin and Tóbiás (Random Structures & Algorithms 69
(2026) e70087, https://doi.org/10.1002/rsa.70087, Equation (9); numbering of arXiv:2502.11561v4 (the
version read)), which is stated there for the infinite system and the resident change times
$0 < s \le t$. -/
noncomputable def pitKinks (G A : ℕ → Ω → ℝ) (T : ℝ) (ω : Ω) : ℕ :=
  kinksUpTo (pitCount G T ω) (pitBirth G ω) (fun i => A i ω) T

-- At `s` the resident type differs from `r` and is the only index at a positive height.
def IsRenewalAt (n : ℕ) (t a : ℕ → ℝ) (r : ℕ) (s : ℝ) : Prop :=
  residentType n t a s ≠ r ∧ ∀ i ≤ n, i ≠ residentType n t a s → height n t a i s = 0

/-- **Renewal extinction times of Poissonian interacting trajectories.** $E_0(\omega) = 0$, and
$E_{i+1}(\omega)$ is the infimum of the times $s > E_i(\omega)$ at which, for the system of the
births up to $s$ with their initial slopes, the resident type differs from the resident type at
$E_i(\omega)$ of the system of the births up to $E_i(\omega)$ and is the only index at a positive
height; and $0$ if there is no such time.

Source: introduced here, for the renewal extinction times of Friedl, Nemkin and Tóbiás (Random
Structures & Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087, Corollary 3.7, Equation
(10); numbering of arXiv:2502.11561v4 (the version read)), which are stated there for the infinite
system. -/
noncomputable def pitRenewalTime (G A : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | i + 1, ω => sInf {s : ℝ | pitRenewalTime G A i ω < s ∧
      IsRenewalAt (pitCount G s ω) (pitBirth G ω) (fun j => A j ω)
        (residentType (pitCount G (pitRenewalTime G A i ω) ω) (pitBirth G ω) (fun j => A j ω)
          (pitRenewalTime G A i ω)) s}

/-- **Renewal cycles of Poissonian interacting trajectories.** The length
$E_{i+1}(\omega) - E_i(\omega)$ of the $i$-th renewal cycle and its number of kinks
$K_{E_{i+1}(\omega)}(\omega) - K_{E_i(\omega)}(\omega)$.

Source: introduced here, for the renewal cycles of Friedl, Nemkin and Tóbiás (Random Structures &
Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087, Remark 3.6 and Equations (16) and
(17); numbering of arXiv:2502.11561v4 (the version read)), which are stated there for the infinite
system. -/
noncomputable def pitCycle (G A : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ × ℝ :=
  (pitRenewalTime G A (i + 1) ω - pitRenewalTime G A i ω,
    (pitKinks G A (pitRenewalTime G A (i + 1) ω) ω : ℝ) - pitKinks G A (pitRenewalTime G A i ω) ω)

end Domains.Biology.PopulationGenetics.InteractingTrajectories
