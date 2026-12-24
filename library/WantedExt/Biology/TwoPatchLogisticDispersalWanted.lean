/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic

@[expose] public section

open Filter Set
open scoped Topology

namespace WantedExt.Biology.TwoPatchLogisticDispersal

/-- **Response of total population size to dispersal in the two-patch logistic model.**
Let $r_A,r_B>0$ and $0<K_A<K_B$. At symmetric dispersal rate $\delta\ge 0$, the two coordinates
of the vector field at $(a,b)$ are $r_Aa(1-a/K_A)-\delta(a-b)$ and
$r_Bb(1-b/K_B)-\delta(b-a)$. A solution is a forward trajectory on $[0,\infty)$, with the
right derivative at zero. For each nonnegative rate there is a unique equilibrium with both
coordinates positive, written $(N_A(\delta),N_B(\delta))$. At zero it is $(K_A,K_B)$, and for
$\delta>0$ its coordinates satisfy $K_A<N_A(\delta)<N_B(\delta)<K_B$.

At positive dispersal the equilibrium attracts every forward solution with nonnegative initial
coordinates other than $(0,0)$. At zero the two axes are invariant; among nonnegative initial
states, convergence to $(K_A,K_B)$ holds exactly when both coordinates are positive.

Write $H(\delta)=N_A(\delta)+N_B(\delta)-(K_A+K_B)$. Then $H(0)=0$ and $H$ tends to
$(K_B-K_A)(r_BK_A-r_AK_B)/(r_BK_A+r_AK_B)$ at infinity. Its right derivative at zero is
$(K_B-K_A)(r_B-r_A)/(r_Ar_B)$. The equilibrium family is specified only at nonnegative rates.
With $\kappa=(r_A+3r_B)/(r_B+3r_A)$, the regimes for positive rates are:

* If $r_A<r_B$ and $r_B/K_B\ge\kappa r_A/K_A$, then $H$ and its derivative are positive.
* If $r_A<r_B$ and $r_A/K_A\le r_B/K_B<\kappa r_A/K_A$, then $H$ is positive and has a positive
  peak rate: $H$ is strictly increasing up to that rate and strictly decreasing thereafter.
* If $r_A<r_B$ and $r_B/K_B<r_A/K_A$, the same rise and fall holds, the limit at infinity is
  negative, and a unique positive zero separates strictly positive values from strictly negative
  values.
* If $r_A>r_B$, then $H$ and its derivative are negative.
* If $r_A=r_B$, then $H$ is negative and strictly decreasing on the positive rates. The
  common right derivative formula gives zero at isolation.

Sources: C. Grumbach, F. N. Reurik, J. Segura, D. Franco, and F. M. Hilker,
*The effect of dispersal on asymptotic total population size in discrete- and continuous-time
 two-patch models*, J. Math. Biol. 87 (2023), article 60,
https://doi.org/10.1007/s00285-023-01984-8, journal edition pp. 5, 13–15 and 31–33,
Equations (3)–(4), §4.1 (isolated baseline, Theorem 2 and Remark 2), and Appendix C.
The equilibrium ordering is from R. Arditi, C. Lobry and T. Sari, Theor. Popul. Biol. 106
(2015), 45–59, https://doi.org/10.1016/j.tpb.2015.10.001, §2, Eq. (5), as also reported in §4.1.
The limits and continuous-time cases are from D. Gao and Y. Lou (2022), Theorems 2.4–2.5 as
reported in Appendix C, and their introduction, for model (1.1), states that the positive
equilibrium is unique and attracts all positive trajectories
(https://doi.org/10.1016/j.tpb.2022.05.003). The sources do not prove convergence from a nonzero
point of an axis at positive dispersal, the invariance of the axes at zero dispersal, or that at
zero dispersal a solution starting on an axis does not converge to $(K_A,K_B)$. -/
public theorem_wanted dispersalResponse (rA rB KA KB : ℝ)
    (hrA : 0 < rA) (hrB : 0 < rB) (hKA : 0 < KA) (hK : KA < KB) :
    let field (δ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
      (rA * z.1 * (1 - z.1 / KA) - δ * (z.1 - z.2),
        rB * z.2 * (1 - z.2 / KB) - δ * (z.2 - z.1))
    let positiveEquilibrium (δ : ℝ) (z : ℝ × ℝ) : Prop :=
      0 < z.1 ∧ 0 < z.2 ∧ field δ z = (0, 0)
    let isSolution (δ : ℝ) (z : ℝ → ℝ × ℝ) : Prop :=
      IsIntegralCurveOn z (fun _ => field δ) (Ici 0)
    let limitAtInfinity := (KB - KA) * (rB * KA - rA * KB) / (rB * KA + rA * KB)
    let κ := (rA + 3 * rB) / (rB + 3 * rA)
    ∃ e : ℝ → ℝ × ℝ,
      let H (δ : ℝ) := (e δ).1 + (e δ).2 - (KA + KB)
      let unimodal := ∃ δmax : ℝ, 0 < δmax ∧
        StrictMonoOn H (Ioc 0 δmax) ∧ StrictAntiOn H (Ici δmax)
      (∀ δ ≥ 0, positiveEquilibrium δ (e δ) ∧
        ∀ z, positiveEquilibrium δ z → z = e δ) ∧
      e 0 = (KA, KB) ∧
      (∀ δ > 0, KA < (e δ).1 ∧ (e δ).1 < (e δ).2 ∧ (e δ).2 < KB) ∧
      (∀ δ > 0, ∀ z, isSolution δ z →
        0 ≤ (z 0).1 → 0 ≤ (z 0).2 → z 0 ≠ (0, 0) → Tendsto z atTop (𝓝 (e δ))) ∧
      (∀ z, isSolution 0 z →
        ((z 0).1 = 0 → ∀ t ≥ 0, (z t).1 = 0) ∧
        ((z 0).2 = 0 → ∀ t ≥ 0, (z t).2 = 0) ∧
        (0 ≤ (z 0).1 → 0 ≤ (z 0).2 →
          (Tendsto z atTop (𝓝 (KA, KB)) ↔ 0 < (z 0).1 ∧ 0 < (z 0).2))) ∧
      H 0 = 0 ∧ Tendsto H atTop (𝓝 limitAtInfinity) ∧
      HasDerivWithinAt H ((KB - KA) * (rB - rA) / (rA * rB)) (Ici 0) 0 ∧
      (rA < rB → κ * (rA / KA) ≤ rB / KB →
        ∀ δ > 0, 0 < H δ ∧ ∃ d > 0, HasDerivAt H d δ) ∧
      (rA < rB → rA / KA ≤ rB / KB → rB / KB < κ * (rA / KA) →
        (∀ δ > 0, 0 < H δ) ∧ unimodal) ∧
      (rA < rB → rB / KB < rA / KA →
        unimodal ∧ limitAtInfinity < 0 ∧
        ∃! δzero : ℝ, 0 < δzero ∧ H δzero = 0 ∧
          (∀ δ ∈ Ioo 0 δzero, 0 < H δ) ∧ (∀ δ > δzero, H δ < 0)) ∧
      (rB < rA → ∀ δ > 0, H δ < 0 ∧ ∃ d < 0, HasDerivAt H d δ) ∧
      (rA = rB → (∀ δ > 0, H δ < 0) ∧ StrictAntiOn H (Ioi 0))

end WantedExt.Biology.TwoPatchLogisticDispersal
