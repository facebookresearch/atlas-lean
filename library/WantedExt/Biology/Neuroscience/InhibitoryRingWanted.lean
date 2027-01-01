/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.ThresholdLinear.InhibitoryRing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Group.Even

/-!
# Fixed points of threshold-linear rings and the odd inhibitory cycle rule

* `inhibitoryRing_fixedPoints`: the statement that, for a threshold-linear ring
  (`Domains.Biology.Neuroscience.ThresholdLinear.InhibitoryRing`) on $n \ge 2$ nodes with at least
  one inhibitory node ($n \ge 3$ when there is only one), positive weights, positive inputs exactly
  after the inhibitory nodes and initial states in the invariant box: when every inhibitory node's
  largest output stays below the next node's input, there is a unique fixed point, with full
  support and globally asymptotically stable; when every such output exceeds that input, there are
  two asymptotically stable fixed points with complementary supports if the number of inhibitory
  nodes is even, and, if it is odd, a unique fixed point with full support, asymptotically stable
  for a loop gain below $1/\cos(\pi/n)$ and unstable above it.
-/

public section

namespace WantedExt.Biology.Neuroscience.InhibitoryRingWanted

open Domains.Biology.Neuroscience.ThresholdLinear
open Domains.Biology.Neuroscience.ThresholdLinear.InhibitoryRing
open Set Filter Topology

/-- **Fixed points of threshold-linear rings.** Let $n \ge 2$ and let each node of the directed ring
$0 \to 1 \to \dots \to n - 1 \to 0$ be excitatory or inhibitory, with $n_I \ge 1$ inhibitory nodes
and $n \ge 3$ when $n_I = 1$. Let the edge $j \to j + 1$ have magnitude $w_j > 0$, so that
$W_{j+1,j} = w_j$ if $j$ is excitatory and $-w_j$ if $j$ is inhibitory, all other weights being
$0$. Let the inputs be $b_i > 0$ at the nodes $i$ whose predecessor is inhibitory and $b_i = 0$ at
the others, and let $h$ be the upper corner of the initial box: $h_i = b_i$ when $i - 1$ is
inhibitory and $h_i = w_{i-1} h_{i-1}$ when $i - 1$ is excitatory. Consider the threshold-linear
network

$$x_i' = -x_i + \Big[\sum_j W_{ij} x_j + b_i\Big]_+, \qquad [y]_+ = \max(y, 0),$$

with initial states in the box $K = \{x : 0 \le x_i \le h_i \text{ for all } i\}$. A fixed point
$e$ is asymptotically stable when it is stable for the solutions on $[0, \infty)$ starting in $K$
and there is $\delta > 0$ such that every such solution with $|x(0) - e| < \delta$ tends to $e$;
it is globally asymptotically stable when it is stable for them and every such solution tends to
$e$; it is unstable when it is not stable for them. Its support is the set of nodes $i$ with
$e_i > 0$. Write $\rho = (\prod_i w_i)^{1/n}$ for the loop gain.

Consider the conditions on the blocks between consecutive inhibitory nodes: (4) $w_j h_j < b_{j+1}$
for every inhibitory node $j$, and (5) $w_j h_j > b_{j+1}$ for every inhibitory node $j$. With the
nodes $a_1 < \dots < a_{n_I}$ that follow an inhibitory node, $h_j = b_{a_k}\prod_{i=a_k}^{j-1} w_i$
on each block, so (4) and (5) are the page's conditions
$\prod_{i=a_k}^{a_{k+1}-1} w_i < b_{a_{k+1}}/b_{a_k}$ and $> b_{a_{k+1}}/b_{a_k}$ for all $k$.
Reading the page's conditions and its global stability through the box in this way, and taking
distances in the maximum norm, is introduced here.

J. Zang, S. Liu, P. Helson and A. Kumar, *Structural constraints on the emergence of oscillations
in multi-population neural networks* (2024), Theorem 2, conditions (3)-(9), Lemma 1 and
Remarks 1-3 (not read; unverified), as the page credits it, states that:

1. if $n_I$ is even and (4) holds, there is a unique fixed point; it has full support and is
   globally asymptotically stable;
2. if $n_I$ is even and (5) holds, there are two asymptotically stable fixed points whose supports
   are complementary strict subsets of the nodes;
3. if $n_I$ is odd and (4) holds, there is a unique fixed point; it has full support and is
   globally asymptotically stable;
4. if $n_I$ is odd, (5) holds and $\rho < 1/\cos(\pi/n)$, there is a unique fixed point; it has
   full support and is asymptotically stable;
5. if $n_I$ is odd, (5) holds and $\rho > 1/\cos(\pi/n)$, there is a unique fixed point; it has
   full support and is unstable.

In case 4 the page also states that the fixed point is not globally asymptotically stable; this
statement leaves that clause out.

Source: as stated on the repository page [Odd inhibitory cycle rule for threshold-linear
rings](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/neural-fields-rate-networks-and-oscillators/cycle-structure-and-oscillations-in-threshold-linear-networks/odd-inhibitory-cycle-rule-for-threshold-linear-rings.md),
which credits [J. Zang, S. Liu, P. Helson and A. Kumar, *Structural constraints on the emergence
of oscillations in multi-population neural networks* (Theorem 2, conditions (3)-(9), Lemma 1,
Remarks 1-3)][zang2024structural] (not read; unverified). -/
theorem_wanted inhibitoryRing_fixedPoints {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {inh : Fin n → Bool} {w b h : Fin n → ℝ}
    (hnI : 0 < (Finset.univ.filter fun j => inh j = true).card)
    (hnI1 : (Finset.univ.filter fun j => inh j = true).card = 1 → 3 ≤ n)
    (hw : ∀ j, 0 < w j) (hbinh : ∀ i, inh (i - 1) = true → 0 < b i)
    (hbexc : ∀ i, inh (i - 1) = false → b i = 0)
    (hhinh : ∀ i, inh (i - 1) = true → h i = b i)
    (hhexc : ∀ i, inh (i - 1) = false → h i = w (i - 1) * h (i - 1)) :
    let W := ringWeights inh w
    let K := Icc (0 : Fin n → ℝ) h
    let nI := (Finset.univ.filter fun j => inh j = true).card
    let weak := ∀ j, inh j = true → w j * h j < b (j + 1)
    let strong := ∀ j, inh j = true → b (j + 1) < w j * h j
    let ρ := (∏ j, w j) ^ (1 / (n : ℝ))
    let unique := fun e : Fin n → ℝ => ∀ e', field W b e' = 0 → e' = e
    let globallyStable := fun e : Fin n → ℝ => field W b e = 0 ∧ IsStableIn W b K e ∧
      ∀ x, IsIntegralCurveOn x (fun _ => field W b) (Ici 0) → x 0 ∈ K → Tendsto x atTop (𝓝 e)
    let asymptoticallyStable := fun e : Fin n → ℝ => field W b e = 0 ∧ IsStableIn W b K e ∧
      ∃ δ > (0 : ℝ), ∀ x, IsIntegralCurveOn x (fun _ => field W b) (Ici 0) → x 0 ∈ K →
        dist (x 0) e < δ → Tendsto x atTop (𝓝 e)
    (Even nI → weak → ∃ e, unique e ∧ (∀ i, 0 < e i) ∧ globallyStable e) ∧
    (Even nI → strong → ∃ e₁ e₂, asymptoticallyStable e₁ ∧ asymptoticallyStable e₂ ∧
      (∀ i, 0 < e₁ i ↔ e₂ i = 0) ∧ (∃ i, e₁ i = 0) ∧ ∃ i, e₂ i = 0) ∧
    (Odd nI → weak → ∃ e, unique e ∧ (∀ i, 0 < e i) ∧ globallyStable e) ∧
    (Odd nI → strong → ρ < 1 / Real.cos (Real.pi / n) →
      ∃ e, unique e ∧ (∀ i, 0 < e i) ∧ asymptoticallyStable e) ∧
    (Odd nI → strong → 1 / Real.cos (Real.pi / n) < ρ →
      ∃ e, unique e ∧ (∀ i, 0 < e i) ∧ field W b e = 0 ∧ ¬ IsStableIn W b K e)

end WantedExt.Biology.Neuroscience.InhibitoryRingWanted
