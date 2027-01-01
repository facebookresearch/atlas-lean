/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Equation of state of a cold ideal neutron gas -/

open Asymptotics Filter Set Topology
open scoped ContDiff

namespace WantedExt.Physics

open Real

/-- Let `m > 0`, `ħ > 0` and `c > 0`. Put `K = m ^ 4 * c ^ 5 / (32 * π ^ 2 * ħ ^ 3)`,
`ε t = K * (sinh t - t)`, `p t = K / 3 * (sinh t - 8 * sinh (t / 2) + 3 * t)`,
`n x = x ^ 3 * m ^ 3 * c ^ 3 / (3 * π ^ 2 * ħ ^ 3)` and
`x(N) = (3 * π ^ 2 * ħ ^ 3 * N) ^ (1 / 3) / (m * c)` (real power). Then
`K = π * m ^ 4 * c ^ 5 / (4 * h ^ 3)` with `h = 2 * π * ħ`, and for `x ≥ 0`, at `t = 4 * arsinh x`,
`ε = 4 * K * (x * (1 + 2 * x ^ 2) * √(1 + x ^ 2) - arsinh x)` and
`p = 4 * K / 3 * (x * (2 * x ^ 2 - 3) * √(1 + x ^ 2) + 3 * arsinh x)`. Moreover:

1. `ε` and `p` are smooth on `[0, ∞)`, vanish at `t = 0`, have derivatives
   `dε/dt = 2 * K * sinh (t / 2) ^ 2` and `dp/dt = 2 * K / 3 * (cosh (t / 2) - 1) ^ 2` for
   `t ≥ 0`, and both derivatives are positive for `t > 0`. Hence `p t = P (ε t)` for `t ≥ 0` for a
   continuous, strictly increasing `P` on `[0, ∞)` with `P 0 = 0`, unique on `[0, ∞)` among such
   functions;
2. the squared sound speed `c_s ^ 2 / c ^ 2 = dP/dε` equals `tanh (t / 4) ^ 2 / 3` at `ε t`, which
   is `x ^ 2 / (3 * (1 + x ^ 2))` for `x ≥ 0`, so `0 < dP/dε < 1 / 3` for `t > 0`; at the vacuum
   endpoint `t = 0` (where `ε = 0`) the right derivative of `P` on `[0, ∞)` is
   `tanh (0 / 4) ^ 2 / 3 = 0`; and `P e / e → 1 / 3` as `e → ∞`;
3. with `ε` and `p` taken at `t = 4 * arsinh (x(N))` for `N ≥ 0`,
   `ε` is differentiable in `N` on `[0, ∞)` (one-sided at the vacuum endpoint `N = 0`) and
   `p = N * dε/dN - ε`;
4. low density: as `x → 0` (with `x ≥ 0`), `ε = m * c ^ 2 * n * (1 + O(x ^ 2))` and
   `p = (3 * π ^ 2) ^ (2 / 3) * ħ ^ 2 / (5 * m) * n ^ (5 / 3) * (1 + O(x ^ 2))`, a polytrope of
   index `3 / 2`.

In the sources, `m` is the neutron mass and `x = p_F / (m * c)` for a Fermi momentum `p_F ≥ 0`;
`n`, `ε` and `p` are the number density, the energy density including rest-mass energy, and the
pressure of a zero-temperature gas of free neutrons (spin degeneracy `2`, all states with momentum
below `p_F` filled, no interactions, no protons or electrons).

Sources: J. R. Oppenheimer and G. M. Volkoff, *On Massive Neutron Cores*, Physical Review 55
(1939), 374–381, abstract; R. R. Silbar and S. Reddy, *Neutron stars for undergraduates*,
American Journal of Physics 72 (2004), 892–905, [arXiv:nucl-th/0309041v2][silbar-reddy],
Eqs. (7), (10), (13), (14) and (38), with Sections IV A and IV C for the neutron mass and
Section IV B for `p / ε → 1 / 3`. The sources do not prove the parametrization in `t`, parts 1
and 2 beyond `p / ε → 1 / 3`, or the `O(x ^ 2)` terms of part 4.

[silbar-reddy]: https://arxiv.org/abs/nucl-th/0309041v2 -/
public theorem_wanted idealNeutronGas_equationOfState {m ħ c : ℝ} (hm : 0 < m) (hħ : 0 < ħ)
    (hc : 0 < c) :
    let K : ℝ := m ^ 4 * c ^ 5 / (32 * π ^ 2 * ħ ^ 3)
    let ε : ℝ → ℝ := fun t => K * (sinh t - t)
    let p : ℝ → ℝ := fun t => K / 3 * (sinh t - 8 * sinh (t / 2) + 3 * t)
    let n : ℝ → ℝ := fun x => x ^ 3 * m ^ 3 * c ^ 3 / (3 * π ^ 2 * ħ ^ 3)
    let xOfN : ℝ → ℝ := fun N => (3 * π ^ 2 * ħ ^ 3 * N) ^ (1 / 3 : ℝ) / (m * c)
    let εN : ℝ → ℝ := fun N => ε (4 * arsinh (xOfN N))
    let pN : ℝ → ℝ := fun N => p (4 * arsinh (xOfN N))
    let A : ℝ := (3 * π ^ 2) ^ (2 / 3 : ℝ) * ħ ^ 2 / (5 * m)
    (K = π * m ^ 4 * c ^ 5 / (4 * (2 * π * ħ) ^ 3) ∧
      ∀ x, 0 ≤ x →
        ε (4 * arsinh x) = 4 * K * (x * (1 + 2 * x ^ 2) * √(1 + x ^ 2) - arsinh x) ∧
        p (4 * arsinh x) = 4 * K / 3 * (x * (2 * x ^ 2 - 3) * √(1 + x ^ 2) + 3 * arsinh x)) ∧
    (ContDiffOn ℝ ∞ ε (Ici 0) ∧ ContDiffOn ℝ ∞ p (Ici 0) ∧ ε 0 = 0 ∧ p 0 = 0 ∧
      (∀ t, 0 ≤ t →
        HasDerivAt ε (2 * K * sinh (t / 2) ^ 2) t ∧
        HasDerivAt p (2 * K / 3 * (cosh (t / 2) - 1) ^ 2) t) ∧
      (∀ t, 0 < t →
        0 < 2 * K * sinh (t / 2) ^ 2 ∧ 0 < 2 * K / 3 * (cosh (t / 2) - 1) ^ 2) ∧
      ∃ P : ℝ → ℝ,
        (ContinuousOn P (Ici 0) ∧ StrictMonoOn P (Ici 0) ∧ P 0 = 0 ∧
          ∀ t, 0 ≤ t → p t = P (ε t)) ∧
        (∀ Q : ℝ → ℝ, ContinuousOn Q (Ici 0) → StrictMonoOn Q (Ici 0) → Q 0 = 0 →
          (∀ t, 0 ≤ t → p t = Q (ε t)) → EqOn Q P (Ici 0)) ∧
        ((∀ t, 0 < t → HasDerivAt P (tanh (t / 4) ^ 2 / 3) (ε t) ∧
            0 < tanh (t / 4) ^ 2 / 3 ∧ tanh (t / 4) ^ 2 / 3 < 1 / 3) ∧
          HasDerivWithinAt P 0 (Ici 0) 0 ∧
          (∀ x, 0 ≤ x → tanh (4 * arsinh x / 4) ^ 2 / 3 = x ^ 2 / (3 * (1 + x ^ 2))) ∧
          Tendsto (fun e => P e / e) atTop (𝓝 (1 / 3)))) ∧
    (∀ N, 0 ≤ N →
      DifferentiableWithinAt ℝ εN (Ici 0) N ∧
        pN N = N * derivWithin εN (Ici 0) N - εN N) ∧
    ((fun x => ε (4 * arsinh x) - m * c ^ 2 * n x) =O[𝓝[≥] 0]
        (fun x => m * c ^ 2 * n x * x ^ 2) ∧
      (fun x => p (4 * arsinh x) - A * n x ^ (5 / 3 : ℝ)) =O[𝓝[≥] 0]
        (fun x => A * n x ^ (5 / 3 : ℝ) * x ^ 2))

end WantedExt.Physics
