/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Jarzynski equality for isolated Hamiltonian systems

Let `H_λ(q, p)`, `0 ≤ λ ≤ 1`, be a family of Hamiltonians on the phase space `ℝ^d × ℝ^d`, with
partition functions `Z_λ = ∫ e^{-β H_λ}` and free energies `F_λ = -β⁻¹ ln Z_λ`. Switch `λ` from
`0` to `1` at the constant rate `1/t_s`, and let `φ_t` be the flow of the time-dependent
Hamiltonian vector field `X_t = (∂_p H_{t/t_s}, -∂_q H_{t/t_s})`. The work along the trajectory
from `z₀` is `W(z₀) = ∫_0^{t_s} (1/t_s) ∂_λ H_{t/t_s}(φ_t z₀) dt` (Jarzynski 1997, Eq. (3)).
Jarzynski's equality for the isolated system (no heat bath during switching) is
`⟨e^{-β W}⟩ = e^{-β ΔF} = Z_1 / Z_0`, the average being over initial conditions drawn from the
canonical density `Z_0⁻¹ e^{-β H_0}` (Eq. (2a)). Its proof combines Liouville's theorem (the
flow preserves phase-space volume) with the energy balance `W(z₀) = H_1(φ_{t_s} z₀) - H_0(z₀)`;
the source's density argument is replaced here by the equivalent change of variables
`z = φ_{t_s} z₀`. The prerequisite lemma `work_eq` is proved in
`Domains.Biology.Biophysics.JarzynskiEquality`, where `work` is defined; the other
prerequisite, `measurePreserving_flow`, is proved in
`Domains.Biology.Biophysics.JarzynskiEqualityMeasurePreservingFlow`, where `PhaseSpace`,
`hamiltonianField`, `IsFlow` and `Hypotheses` are defined. The Jarzynski equality itself is
tracked as a planned roadmap page depending on both prerequisites.

The flow is taken as data: for every `z₀` a solution on `[0, t_s]` starting at `z₀`, and every
point at every time `t ∈ [0, t_s]` lies on such a trajectory. The second condition (global
existence backwards in time) is needed for the flow maps to be onto: for `H(q, p) = -p q³`
every forward trajectory exists, but the time-`t` map is not onto. The reservoir and
Nosé–Hoover cases of the source are not stated (the stochastic case is the Crooks theorem).

Sources: C. Jarzynski, "Nonequilibrium equality for free energy differences", Phys. Rev. Lett.
78 (1997) 2690–2693, Eqs. (2a), (3) and the isolated-system argument (arXiv:cond-mat/9610209).
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Domains.Biology.Biophysics.JarzynskiEqualityMeasurePreservingFlow
public import Domains.Biology.Biophysics.JarzynskiEquality

@[expose] public section

namespace WantedExt.Biology.Biophysics.JarzynskiEqualityWanted

open MeasureTheory

variable {d : ℕ}

/-- The partition function `Z_λ = ∫ e^{-β H_λ(z)} dz`. -/
noncomputable def partitionFunction (H : ℝ → PhaseSpace d → ℝ) (β l : ℝ) : ℝ :=
  ∫ z, Real.exp (-β * H l z)

end WantedExt.Biology.Biophysics.JarzynskiEqualityWanted
