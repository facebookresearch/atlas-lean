/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.HausdorffAbsoluteContinuityDefs
public import MathlibExt.Analysis.PDE.CylinderSobolev

/-!
# Multi-index Leibniz rule for a smooth compactly supported factor

On an open set, multiplying a `W^{k,p}` function (`k ≥ 1`, `1 ≤ p ≤ ∞`) by a smooth compactly
supported factor stays in `W^{k,p}`, and each weak derivative of order `1 ≤ |α| ≤ k` of the
product follows the multi-index Leibniz rule.
-/

public section

namespace WantedExt.Analysis.MultiIndexLeibnizWanted

open MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (MemSobolevOn IsWeakDerivOn multiIndices)
open MathlibExt.Analysis.HausdorffAbsoluteContinuityWanted.Analysis.HausdorffAbsoluteContinuity
  (multiChoose)

/-- **Multi-index Leibniz rule for a smooth compactly supported factor.** Let
$\Omega \subseteq \mathbb R^n$ be open (in `E n`, Euclidean space), let $k \ge 1$ be an integer and
let $1 \le p \le \infty$. Suppose $u \in W^{k,p}(\Omega)$ (`MemSobolevOn k p Ω u`) is real valued
and $\eta \in C_c^\infty(\Omega)$ (`IsTestFunctionOn Ω η`) is real, with compact support contained
in $\Omega$. Then $\eta u \in W^{k,p}(\Omega)$, and for every multi-index
$\alpha \in \mathbb N_0^n$ with $1 \le |\alpha| = \sum_j \alpha_j \le k$ (`multiIndices n k`),

$$
D^\alpha(\eta u) = \sum_{\beta \le \alpha} \binom{\alpha}{\beta} (D^\beta \eta) D^{\alpha - \beta} u
$$

Lebesgue-almost everywhere in $\Omega$. Here $\beta \le \alpha$ means $\beta_j \le \alpha_j$ for
every coordinate (`Finset.Iic α`), $\binom{\alpha}{\beta} = \prod_j \binom{\alpha_j}{\beta_j}$
(`multiChoose`), the derivatives of $\eta$ are classical (`mixedDeriv`) and those of $u$ and
$\eta u$ are weak (`IsWeakDerivOn`); order zero denotes the function itself. The identity is
stated for every choice $D$ of weak derivatives $D^\gamma u$, $\gamma \le \alpha$, and every weak
derivative $g = D^\alpha(\eta u)$: $g$ equals the Leibniz sum almost everywhere in $\Omega$
(`=ᵐ[volume.restrict Ω]`).

Source: as stated on the repository page `graph/roadmap/Analysis/distributions/`
`distributional-derivatives/higher-order-sobolev-differentiation/`
`multi-index-leibniz-rule-for-a-smooth-compactly-supported-factor.md`, which credits [Juha
Kinnunen, *Sobolev Spaces* (§1.3, Lemma 1.14(5), p. 9 and proof, pp. 10–11; §1.2, Definition 1.8
and exponent conventions, pp. 4–5)][kinnunen2026sobolev] (not read; unverified). -/
public theorem_wanted memSobolevOn_mul_and_isWeakDerivOn_leibniz {n k : ℕ} {p : ℝ≥0∞}
    {Ω : Set (E n)} (hΩ : IsOpen Ω) (hk : 1 ≤ k) (hp : 1 ≤ p) {u η : E n → ℝ}
    (hu : MemSobolevOn k p Ω u) (hη : IsTestFunctionOn Ω η) :
    MemSobolevOn k p Ω (fun x => η x * u x) ∧
      ∀ α ∈ multiIndices n k, 1 ≤ ∑ j, α j →
        ∀ D : (Fin n → ℕ) → E n → ℝ, (∀ γ ≤ α, IsWeakDerivOn Ω γ u (D γ)) →
          ∀ g : E n → ℝ, IsWeakDerivOn Ω α (fun x => η x * u x) g →
            g =ᵐ[volume.restrict Ω]
              fun x => ∑ β ∈ Finset.Iic α, (multiChoose α β : ℝ) * mixedDeriv β η x * D (α - β) x

end WantedExt.Analysis.MultiIndexLeibnizWanted
