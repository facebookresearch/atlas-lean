/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convolution
public import Mathlib.Topology.LocallyFinite
public import MathlibExt.Analysis.FriedrichsMollifier

/-!
# An ordered partition of unity from mollified rational balls

States that, for any open cover of a nonempty open set `U ⊆ ℝⁿ`, mollified indicators of the
rational balls subordinate to the cover, multiplied in the order of an enumeration, form a
nonnegative smooth partition of unity on `U` with compact supports that is finite on compact sets.
-/

@[expose] public section

namespace WantedExt.Geometry

open Metric
open scoped Convolution
open MathlibExt.Analysis.FriedrichsMollifierWanted (friedrichsMollifier mollifierRescaled)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

/-- **An ordered partition of unity from mollified rational balls.** Let $n \ge 1$ and let
$(W_\alpha)_{\alpha \in I}$ be any open cover of a nonempty open set $U \subseteq \mathbb R^n$.
The pairs $(c,r)$ with $c \in U \cap \mathbb Q^n$, $r \in \mathbb Q$, $0 < r < 1$ and
$\overline B(c,r) \subseteq U \cap W_\alpha$ for some $\alpha$ admit an enumeration without
repetition. For any such enumeration $(c_i,r_i)_{i \ge 0}$, let $B$ denote an open ball and
$\eta_\delta(x) = \delta^{-n}\eta(x/\delta)$ the rescaling of the standard nonnegative
Friedrichs mollifier of integral one. Define, using Lebesgue convolution,

$$
g_i = \eta_{r_i/4} * \mathbf 1_{B(c_i,3r_i/4)}, \qquad
\varphi_i = g_i \prod_{j<i}(1-g_j),
$$

with empty product one. Each $\varphi_i$ is nonnegative and smooth on $\mathbb R^n$ with compact
closed support in $U$, contained in $\overline B(c_i,r_i)$ and in some $W_\alpha$. These closed
supports are locally finite on $U$, and $\sum_{i \ge 0}\varphi_i(x) = 1$ for every $x \in U$.
For each compact $K \subseteq U$ there are an open $V$ with $K \subseteq V \subseteq U$ and
an index $N$ such that throughout $V$ the sum through $N$ is one and every $\varphi_j$ with
$j > N$ vanishes.

Source: [Juha Kinnunen, *Real Analysis* (Aalto University, 2 April 2026, §3.5, Example 3.20
and Theorem 3.21, pp. 73–75; §3.7, Theorem 3.29 and its proof, pp. 82–84)][kinnunen2026real]. -/
theorem_wanted orderedPartitionOfUnity_of_mollifiedRatBalls {n : ℕ} (hn : 0 < n)
    {ι : Type*} {U : Set (E n)} (hU : IsOpen U) (hne : U.Nonempty)
    (W : ι → Set (E n)) (hW : ∀ a, IsOpen (W a)) (hcover : U ⊆ ⋃ a, W a) :
    let center (q : Fin n → ℚ) : E n := WithLp.toLp 2 fun k => (q k : ℝ)
    let balls := {p : (Fin n → ℚ) × ℚ | center p.1 ∈ U ∧ p.2 ∈ Set.Ioo 0 1 ∧
      ∃ a, closedBall (center p.1) (p.2 : ℝ) ⊆ U ∩ W a}
    Nonempty (ℕ ≃ ↥balls) ∧ ∀ e : ℕ ≃ ↥balls,
      let c (i : ℕ) := center (e i).1.1
      let r (i : ℕ) : ℝ := (e i).1.2
      let η := (friedrichsMollifier n hn).1
      let g (i : ℕ) : E n → ℝ := mollifierRescaled η (r i / 4) ⋆
        (ball (c i) (3 * r i / 4)).indicator (fun _ => (1 : ℝ))
      let φ (i : ℕ) (x : E n) := g i x * ∏ j ∈ Finset.range i, (1 - g j x)
      (∀ i, IsTestFunctionOn U (φ i) ∧ (∀ x, 0 ≤ φ i x) ∧
        tsupport (φ i) ⊆ closedBall (c i) (r i) ∧ ∃ a, tsupport (φ i) ⊆ W a) ∧
      (∀ x ∈ U, HasSum (fun i => φ i x) 1) ∧
      LocallyFinite (fun i => (Subtype.val : U → E n) ⁻¹' tsupport (φ i)) ∧
      ∀ K : Set (E n), IsCompact K → K ⊆ U →
        ∃ (V : Set (E n)) (N : ℕ), IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
          ∀ x ∈ V, (∑ i ∈ Finset.range (N + 1), φ i x) = 1 ∧ ∀ j > N, φ j x = 0

end WantedExt.Geometry
