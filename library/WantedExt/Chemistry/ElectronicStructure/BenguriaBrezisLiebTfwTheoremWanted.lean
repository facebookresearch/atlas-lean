/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.ElectronicStructure.ThomasFermi

/-! # Benguria–Brezis–Lieb theorem for Thomas–Fermi–von Weizsäcker theory -/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure

open MeasureTheory

/-- The weak Thomas–Fermi–von Weizsäcker equation
$-A\Delta u + \big(\frac53\gamma_q(u^2)^{2/3} - V + |\cdot|^{-1} * u^2\big)u = 0$ for a
function $u$ with weak gradient $g$: for every compactly supported, continuously
differentiable real $\varphi$,

$$A\int\sum_a g_a\,\partial_a\varphi + \int\Big(\frac53\gamma_q(u^2)^{2/3} - V +
\int\frac{u(y)^2}{|\cdot - y|}\,dy\Big)u\,\varphi = 0.$$

Source: R. D. Benguria and H. Siedentop, *Bound on the Excess Charge of Generalized
Thomas-Fermi-Weizsäcker Functionals* (2025), §1, Eq. (5) (the Euler equation for the minimizer,
weakly in $H^1$), with the classical power $p = 5/3$ and the constant $\gamma = \frac53\gamma_q$
of Eq. (1); numbers from arXiv:2502.15444v1; https://arxiv.org/abs/2502.15444. -/
def TFWEulerLagrange (q : ℕ) (A : ℝ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace)
    (u : PhysicalSpace → ℝ) (g : Fin 3 → PhysicalSpace → ℝ) : Prop :=
  ∀ φ : PhysicalSpace → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    A * (∫ x, ∑ a, g a x * fderiv ℝ φ x (coordinateDirection a)) +
      ∫ x, ((5 / 3) * thomasFermiConstant q * (u x ^ 2) ^ (2 / 3 : ℝ) - nuclearPotential Z R x +
        (∫ y, u y ^ 2 / dist x y)) * u x * φ x = 0

/-- The Benguria–Brezis–Lieb theorem. Let $q \ge 1$ be the number of spin states, $A > 0$ the
von Weizsäcker constant, and $K \ge 1$ nuclei have charges $Z_k > 0$ at distinct positions
$R_k$, with $Z = \sum_k Z_k$. Minimize the Thomas–Fermi–von Weizsäcker functional over all
admissible amplitudes, with no constraint on the electron number. Then:

1. there is a minimizer;
2. any two minimizers agree almost everywhere;
3. every minimizer $(u, g)$ is positive almost everywhere, solves the weak
   Thomas–Fermi–von Weizsäcker equation, and has more electrons than the total nuclear charge,
   $\int u^2 > Z$: the theory binds negative ions.

Here an integral of a function that is not integrable and a quotient by $0$ are $0$.

Source: R. D. Benguria and H. Siedentop, *Bound on the Excess Charge of Generalized
Thomas-Fermi-Weizsäcker Functionals* (2025), with the classical power $p = 5/3$: Appendix A,
§A.2 (part 1, and the positivity in part 3: a minimizer is strictly positive or strictly
negative), §A.1 and §A.3 (part 2: a minimizer does not change sign and is unique among the
nonnegative functions), §1, Eq. (5) (the equation in part 3), and §A.5 with Eq. (9) (the excess
charge $Q = \int\psi^2 - Z$ of the minimizer is positive for $p \ge 5/3$), which credits R.
Benguria, H. Brezis and E. H. Lieb, *The Thomas-Fermi-von Weizsäcker theory of atoms and
molecules*, Communications in Mathematical Physics 79 (1981), 167–180, Theorem 1 (not read;
unverified); numbers from arXiv:2502.15444v1; https://arxiv.org/abs/2502.15444. R. Benguria, H.
Brezis and E. H. Lieb, *The Thomas-Fermi-von Weizsäcker theory of atoms and molecules*,
Communications in Mathematical Physics 79 (1981), 167–180, abstract (existence and uniqueness of
solutions of the Thomas–Fermi–von Weizsäcker equation, which minimize the functional);
https://doi.org/10.1007/bf01942059. -/
public theorem_wanted benguria_brezis_lieb_tfw (q : ℕ) (hq : 1 ≤ q) (A : ℝ) (hA : 0 < A)
    (K : ℕ) (hK : 1 ≤ K) (Z : Fin K → ℝ) (hZ : ∀ k, 0 < Z k) (R : Fin K → PhysicalSpace)
    (hR : Function.Injective R) :
    (∃ u g, IsTFWMinimizer q A Z R u g) ∧
    (∀ u₁ g₁ u₂ g₂, IsTFWMinimizer q A Z R u₁ g₁ → IsTFWMinimizer q A Z R u₂ g₂ →
      u₁ =ᵐ[volume] u₂) ∧
    ∀ u g, IsTFWMinimizer q A Z R u g →
      (∀ᵐ x ∂volume, 0 < u x) ∧ TFWEulerLagrange q A Z R u g ∧ ∑ k, Z k < ∫ x, u x ^ 2

end WantedExt.Chemistry.ElectronicStructure
