/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.RosenzweigMacArthurHopf
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Topology.Connected.Basic

/-!
# Periodic orbits below the Rosenzweig–MacArthur threshold

The `common_cycle_encircles` conclusion is exactly the geometric input to the proved
`Domains.Biology.PopulationDynamics.RosenzweigMacArthur.enrichment_axis_approach`: for fixed
`0 < r < 1` and `H → 0` from above, every positive encircling cycle visits prey densities
below `rH/(1-r)`, without any assumption that cycles are unique or nested.
-/

@[expose] public section

open Set Filter Bornology
open MathlibExt.Analysis.ODE
open Domains.Biology.PopulationDynamics.RosenzweigMacArthur

namespace WantedExt.Biology.PopulationDynamics.RosenzweigMacArthur

/-- For `0<r<1`, `k>0` and `0<H<(1-r)/(1+r)`, each strictly positive initial state other
than coexistence has a forward solution. For every such forward solution, its ω-limit set
is the range of a nonconstant, positive periodic solution. The orbit may depend on the state.

Hypotheses: `0 < r < 1`, `k > 0`, `0 < H < (1-r)/(1+r)`, and positive `q ≠ (u*,v*)`.
Sources: Feng and Li, arXiv:1104.4355v2, Theorem 6.1 and Remark 6.2. -/
public theorem_wanted periodic_omegaLimit {H r k : ℝ} (hH : 0 < H) (hr : 0 < r) (hr' : r < 1)
    (hk : 0 < k) (hc : H < hopfThreshold r) (q : Fin 2 → ℝ) (hq : ∀ i, 0 < q i)
    (hne : q ≠ coexistence H r) :
    (∃ x, x 0 = q ∧ IsForwardSolution (field H r k) x) ∧
      ∀ x, x 0 = q → IsForwardSolution (field H r k) x →
        ∃ c : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt c (field H r k (c t)) t) ∧
          (∀ t i, 0 < c t i) ∧ (∃ T > 0, Function.Periodic c T) ∧ (∃ t, c t ≠ c 0) ∧
          omegaLimit atTop (fun t (_ : Unit) => x t) univ = range c

/-- For `0<r<1`, `k>0` and `0<H<(1-r)/(1+r)`, suppose `c` is a positive, nonconstant
periodic solution whose orbit is Lyapunov stable and is the ω-limit set of every positive
nonequilibrium initial state. Then coexistence lies outside the orbit, in a bounded connected
component of its complement: the orbit encircles coexistence. Stability means that solutions
starting sufficiently close to the orbit stay arbitrarily close for all future time.

Hypotheses: `0 < r < 1`, `k > 0`, `0 < H < (1-r)/(1+r)`; `c` is a positive, nonconstant
periodic solution, its orbit is stable among positive solutions, and all positive initial states
other than coexistence have forward solutions, each with ω-limit set equal to its orbit.
Sources: Feng and Li, arXiv:1104.4355v2, Theorem 6.3; the common-cycle hypothesis is conditional. -/
public theorem_wanted common_cycle_encircles {H r k : ℝ} (hH : 0 < H) (hr : 0 < r) (hr' : r < 1)
    (hk : 0 < k) (hc : H < hopfThreshold r) (c : ℝ → Fin 2 → ℝ)
    (hcSol : ∀ t, HasDerivAt c (field H r k (c t)) t) (hcPos : ∀ t i, 0 < c t i)
    (hper : ∃ T > 0, Function.Periodic c T) (hnc : ∃ t, c t ≠ c 0)
    (hstable : ∀ ε > 0, ∃ δ > 0, ∀ x, IsForwardSolution (field H r k) x →
      (∀ i, 0 < x 0 i) → (∃ s, dist (x 0) (c s) < δ) → ∀ t ≥ 0, ∃ s, dist (x t) (c s) < ε)
    (hcommon : ∀ q : Fin 2 → ℝ, (∀ i, 0 < q i) → q ≠ coexistence H r →
      (∃ x, x 0 = q ∧ IsForwardSolution (field H r k) x) ∧ ∀ x, x 0 = q →
        IsForwardSolution (field H r k) x →
          omegaLimit atTop (fun t (_ : Unit) => x t) univ = range c) :
    coexistence H r ∉ range c ∧ IsBounded (connectedComponentIn (range c)ᶜ (coexistence H r))

/-- For fixed `0 < r < 1` and `k > 0`, periodic orbits bifurcate from coexistence on the side
`H < Hc`. For every `ε > 0` there is a left neighborhood `(Hc-η,Hc)` with `0 < η < Hc` such that
at each `H` in it a positive nonconstant periodic solution stays within `ε` of coexistence.
This is the small-amplitude orbit conclusion, not merely a pair of imaginary eigenvalues.

Hypotheses: `0 < r < 1` and `k > 0`.
Sources: Feng and Li, arXiv:1104.4355v2, §7.3, immediately after (7.6). -/
public theorem_wanted periodic_orbits_at_hopf {r k : ℝ} (hr : 0 < r) (hr' : r < 1) (hk : 0 < k) :
    ∀ ε > 0, ∃ η ∈ Ioo 0 (hopfThreshold r), ∀ H ∈ Ioo (hopfThreshold r - η) (hopfThreshold r),
      ∃ c : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt c (field H r k (c t)) t) ∧
        (∀ t i, 0 < c t i) ∧ (∃ T > 0, Function.Periodic c T) ∧ (∃ t, c t ≠ c 0) ∧
        ∀ t, dist (c t) (coexistence H r) < ε

end WantedExt.Biology.PopulationDynamics.RosenzweigMacArthur
