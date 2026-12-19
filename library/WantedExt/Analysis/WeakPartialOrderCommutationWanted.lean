/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.CylinderSobolev
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Basic

/-!
# Order and commutation of iterated weak partials

For `u ∈ W^{k,p}(Ω)` on an open set `Ω ⊆ ℝⁿ`, each weak partial `D^α u` of order
`1 ≤ |α| ≤ k` lies in `W^{k-|α|,p}(Ω)`, and iterated weak partials commute almost everywhere.
-/

@[expose] public section

namespace WantedExt.Analysis.WeakPartialOrderCommutationWanted

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev (MemSobolevOn IsWeakDerivOn)

/-- **Order and commutation of iterated weak partials.** Let $\Omega \subseteq \mathbb{R}^n$ be
open, $k \ge 1$ an integer and $1 \le p \le \infty$, and let $u \in W^{k,p}(\Omega)$ be
real-valued. Write $D^\alpha$ for the weak derivative with multi-index
$\alpha \in \mathbb{N}_0^n$ of order $|\alpha| = \sum_j \alpha_j$, with $D^0 u = u$. For every
multi-index $\alpha$ with $1 \le |\alpha| \le k$, the weak derivative $D^\alpha u$ exists and
lies in $W^{k-|\alpha|,p}(\Omega)$, where $W^{0,p}(\Omega) = L^p(\Omega)$. For every multi-index
$\beta$ with $|\alpha| + |\beta| \le k$, both iterated weak derivatives exist and
$$D^\beta(D^\alpha u) = D^{\alpha+\beta} u = D^\alpha(D^\beta u)$$
holds Lebesgue-almost everywhere in $\Omega$.

This is Lemma 1.14(1)–(2) of §1.3 (pp. 9–10) of Juha Kinnunen, _Sobolev Spaces_ (Aalto
University, 2026, https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf), stated for the
Sobolev class of §1.2, Definition 1.8. -/
theorem_wanted weak_partial_order_commute {n k : ℕ} {p : ℝ≥0∞} {Ω : Set (E n)}
    {u : E n → ℝ} (hΩ : IsOpen Ω) (hk : 1 ≤ k) (hp : 1 ≤ p)
    (hu : MemSobolevOn k p Ω u) :
    ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ k →
      ∃ v : E n → ℝ, IsWeakDerivOn Ω α u v ∧ MemSobolevOn (k - ∑ i, α i) p Ω v ∧
        ∀ β : Fin n → ℕ, ∑ i, α i + ∑ i, β i ≤ k →
          ∃ vβ w w₁ w₂ : E n → ℝ, IsWeakDerivOn Ω β u vβ ∧
            IsWeakDerivOn Ω (α + β) u w ∧ IsWeakDerivOn Ω β v w₁ ∧
            IsWeakDerivOn Ω α vβ w₂ ∧
            w₁ =ᵐ[volume.restrict Ω] w ∧ w₂ =ᵐ[volume.restrict Ω] w

end WantedExt.Analysis.WeakPartialOrderCommutationWanted
