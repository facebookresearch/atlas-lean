/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.FluidDynamics.PerfectGasPorts

/-!
# Cubic entropy rise across a weak normal shock

Across a steady normal shock of a calorically perfect gas whose upstream Mach number `M1` is
close to one, the specific entropy rises like the cube of `z = M1 ^ 2 - 1`:
`(s2 - s1) / R = 2 γ / (3 (γ + 1) ^ 2) z ^ 3 + O(z ^ 4)` as `z ↓ 0`.

## References

* Ames Research Staff, *Equations, Tables, and Charts for Compressible Flow*, NACA Report 1135
  (1953), (104), p. 619.
-/

@[expose] public section

namespace WantedExt.Physics.WeakShockEntropyWanted

open FluidDynamics.PerfectGasPorts

/-- **Cubic entropy rise across a weak normal shock.** Consider steady plane normal shocks in a
calorically perfect gas, with no heat supplied from outside. Fix the specific gas constant
$R>0$ and the heat-capacity ratio $\gamma>1$. Take distinct upstream and downstream states
$(\rho_1,u_1,p_1,T_1)$ and $(\rho_2,u_2,p_2,T_2)$ satisfying the normal-shock jump conditions
(`IsNormalShockJump`), with positive pressure, density and absolute temperature in each state,
the gas moving normally from state 1 to state 2 in the shock frame ($u_1>0$). Let $a_1>0$ be
the upstream sound speed of the ideal gas, $a_1^2=\gamma RT_1$, let $M_1=|u_1|/a_1$ be the
upstream Mach number, and write $z=M_1^2-1$. The entropy change per unit mass is
$s_2-s_1=c_v\log(T_2/T_1)+R\log(v_2/v_1)$ (`specificEntropyChange`) with
$c_v=R/(\gamma-1)$ and specific volumes $v=1/\rho$. Then as $z\downarrow0$,
$$\frac{s_2-s_1}{R}=\frac{2\gamma}{3(\gamma+1)^2}\,z^3+O(z^4):$$
there are a constant $C>0$ and a threshold $\delta>0$ such that the absolute remainder does not
exceed $Cz^4$ whenever $0<z<\delta$.

Source: Ames Research Staff, *Equations, Tables, and Charts for Compressible Flow*, NACA
Report 1135 (1953), <https://ntrs.nasa.gov/citations/19930091059>, (29b)–(30), p. 616, Fig. 1
and (84)–(87), pp. 618–619, and (101), (104), p. 619. The expansion retains the cubic term of
(104) and includes its quartic term in the remainder. -/
theorem_wanted weakShock_entropy_cubic (γ R : ℝ) (hγ : 1 < γ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (ρ1 u1 p1 T1 ρ2 u2 p2 T2 a1 M1 : ℝ),
        0 < ρ1 → 0 < p1 → 0 < T1 → 0 < ρ2 → 0 < p2 → 0 < T2 →
        IsNormalShockJump γ R ρ1 u1 p1 T1 ρ2 u2 p2 T2 →
        ¬(ρ2 = ρ1 ∧ u2 = u1 ∧ p2 = p1 ∧ T2 = T1) →
        0 < u1 → 0 < a1 → a1 ^ 2 = γ * R * T1 → M1 = |u1| / a1 →
        0 < M1 ^ 2 - 1 → M1 ^ 2 - 1 < δ →
          |specificEntropyChange (R / (γ - 1)) R T1 (1 / ρ1) T2 (1 / ρ2) / R -
              2 * γ / (3 * (γ + 1) ^ 2) * (M1 ^ 2 - 1) ^ 3| ≤ C * (M1 ^ 2 - 1) ^ 4

end WantedExt.Physics.WeakShockEntropyWanted
