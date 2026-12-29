/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.Real.Lemmas
import MathlibExt.Analysis.Convex.ConstrainedOptimization
import Mathlib.Tactic.Ring

/-!
# Pointwise choice of vaccination rate in the SIRS model

The drift and cost convention are those of ATLAS article `af_a783c84b98a8dc8b05fcc89a`.
At a fixed state and susceptible costate, a continuous, strictly convex running cost on the
nonempty control interval selects a unique vaccination rate. This rate minimizes the
Hamiltonian for every value of the infected component of the costate.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Epidemiology.SIRSVaccination

open Set
open MathlibExt.Analysis.Convex.ConstrainedOptimization

/-- **Controlled SIRS drift.** At susceptible and infected fractions $x=(s,i)$ with
recovered fraction $1-s-i$, the rates of change are $-βsi-us+η(1-s-i)$ and $βsi-γi$.
Here $β,γ,η$ are the infection, recovery and immunity loss rates and $u$ is the
vaccination rate. The formula extends to arbitrary real inputs. -/
def drift (β γ η : ℝ) (x : ℝ × ℝ) (u : ℝ) : ℝ × ℝ :=
  (-β * x.1 * x.2 - u * x.1 + η * (1 - x.1 - x.2), β * x.1 * x.2 - γ * x.2)

/-- **SIRS Hamiltonian at a given control.** For real rates $β,γ,η$, state $x$ and costate
$p$ in $ℝ^2$, and vaccination rate $u$, this is the dot product of the drift with $p$
plus the real running cost $C(x,u)$. -/
def hamiltonianAt (β γ η : ℝ) (C : ℝ × ℝ → ℝ → ℝ) (x p : ℝ × ℝ) (u : ℝ) : ℝ :=
  (drift β γ η x u).1 * p.1 + (drift β γ η x u).2 * p.2 + C x u

/-- **Minimized SIRS Hamiltonian.** For real rates $β,γ,η$, running cost $C$, state $x$
and costate $p$, take the infimum of the control Hamiltonian over $[0,U]$. The real
infimum is zero for an empty interval or an objective unbounded below. -/
def hamiltonian (β γ η : ℝ) (C : ℝ × ℝ → ℝ → ℝ) (x p : ℝ × ℝ) (U : ℝ) : ℝ :=
  ⨅ u : Icc 0 U, hamiltonianAt β γ η C x p u

variable {C : ℝ × ℝ → ℝ → ℝ} {x : ℝ × ℝ} {U u : ℝ}

/-- **Reduction to the susceptible costate.** For any real rates, cost $C$, state $x=(s,i)$,
costate $p=(p_s,p_i)$ and real $U,u$, write $H(w)$ for the Hamiltonian at control $w$.
Then $H(u) ≤ H(w)$ for all $w ∈ [0,U]$ if and only if $C(x,u)-u s p_s ≤ C(x,w)-w s p_s$
for all $w ∈ [0,U]$. The rate $u$ need not belong to the interval. -/
theorem isMinOn_hamiltonianAt_iff (β γ η : ℝ) (p : ℝ × ℝ) :
    IsMinOn (hamiltonianAt β γ η C x p) (Icc 0 U) u ↔
      IsMinOn (fun w => C x w - w * x.1 * p.1) (Icc 0 U) u := by
  have split (w : ℝ) : hamiltonianAt β γ η C x p w =
      (drift β γ η x 0).1 * p.1 + (drift β γ η x 0).2 * p.2 + (C x w - w * x.1 * p.1) := by
    unfold hamiltonianAt drift
    dsimp
    ring
  simp only [isMinOn_iff, split, add_le_add_iff_left]

/-- **Unique pointwise vaccination rate.** At any fixed state $x=(s,i)$, suppose the cost
$C(x,·)$ is continuous and strictly convex on $[0,U]$, where $U ≥ 0$. For every real
susceptible costate $q$ there is exactly one rate in that interval minimizing
$w ↦ C(x,w)-w s q$. This includes the singleton interval when $U=0$. -/
theorem existsUnique_vaccinationRate (hU : 0 ≤ U) (hc : ContinuousOn (C x) (Icc 0 U))
    (hs : StrictConvexOn ℝ (Icc 0 U) (C x)) (q : ℝ) :
    ∃! u, u ∈ Icc 0 U ∧ IsMinOn (fun w => C x w - w * x.1 * q) (Icc 0 U) u := by
  have hlin : ConcaveOn ℝ (Icc 0 U) (fun w => w * x.1 * q) := by
    refine ⟨hs.1, fun _ _ _ _ _ _ _ _ _ => ?_⟩
    simp only [smul_eq_mul, add_mul, mul_assoc, le_refl]
  exact existsUnique_isMinOn_of_strictConvexOn isCompact_Icc (nonempty_Icc.mpr hU)
    (hc.sub ((continuousOn_id.mul continuousOn_const).mul continuousOn_const))
    (hs.sub_concaveOn hlin)

/-- **Attainment of the SIRS Hamiltonian.** At state $x=(s,i)$, let $u ∈ [0,U]$ minimize
$w ↦ C(x,w)-w s p_s$ on this interval. For any real rates and costate $p=(p_s,p_i)$,
the minimized Hamiltonian equals the control Hamiltonian evaluated at $u$. -/
theorem hamiltonian_eq_of_isMinOn (β γ η : ℝ) (p : ℝ × ℝ) (hu : u ∈ Icc 0 U)
    (hmin : IsMinOn (fun w => C x w - w * x.1 * p.1) (Icc 0 U) u) :
    hamiltonian β γ η C x p U = hamiltonianAt β γ η C x p u :=
  IsMinOn.iInf_eq hu ((isMinOn_hamiltonianAt_iff β γ η p).mpr hmin)

end Domains.Biology.Epidemiology.SIRSVaccination
