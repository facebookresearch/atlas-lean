/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import MathlibExt.Analysis.Normed.Series.NormalConvergence
public import MathlibExt.Analysis.SobolevMorrey

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open scoped CompactlySupported ENNReal

namespace WantedExt.MeasureTheory.VectorTestBoundsWanted

/-- **Compact-by-compact bounds on vector tests.** For positive integers $n,m$, let
$C_c(\mathbb R^n;\mathbb R^m)$ consist of continuous maps $g$ with compact support
$\operatorname{supp}g=\overline{\{x:g(x)\ne 0\}}$. A real linear functional $L$ on this
space is locally bounded if and only if, for each compact $K\subseteq\mathbb R^n$, the
supremum of $|L(g)|$ over tests with $\operatorname{supp}g\subseteq K$ and
$\sup_x |g(x)|\le 1$ is finite. The norm on $\mathbb R^m$ is Euclidean and the bound may
depend on $K$.

Source: Juha Kinnunen, *Real Analysis*, Aalto University, 2026, §5.2, p. 123 (test space and
closed support), p. 124, local bound and (5.7). -/
def_wanted IsLocallyBoundedOnVectorTests (n m : ℕ) [NeZero n] [NeZero m] :
    { P : (C_c(E n, E m) →ₗ[ℝ] ℝ) → Prop // ∀ L, P L ↔
      ∀ (K : Set (E n)) (hK : CompactSpace K),
        (⨆ (g : E n → E m) (hg : Continuous g) (_ : supNormOn g Set.univ ≤ 1)
            (hs : closure (Function.support g) ⊆ K),
          ‖L ⟨⟨g, hg⟩, (isCompact_iff_compactSpace.mpr hK).of_isClosed_subset
            isClosed_closure hs⟩‖ₑ) < ⊤ }

end WantedExt.MeasureTheory.VectorTestBoundsWanted
