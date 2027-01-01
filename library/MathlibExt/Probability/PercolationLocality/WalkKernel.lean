/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Return probabilities and the spectral radius of simple random walk -/

@[expose] public section

namespace MathlibExt.Probability.ExpanderLimitPercolationThresholdAMR99Problem0027Wanted

open Filter Topology

/-- `walkProb G o 0` is the indicator of `o`, and `walkProb G o (k + 1) y` sums
`walkProb G o k x / deg x` over the neighbours `x` of `y`. When `o` has positive degree this is the
law of simple random walk on the locally finite graph `G` started at `o`: `walkProb G o k y` is the
probability that the walk is at `y` at time `k`. At an isolated root `o` no vertex has `o` as a
neighbour, so every positive step has mass `0`. -/
noncomputable def walkProb {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (o : V) : ℕ → V → ℝ
  | 0 => fun y => if y = o then 1 else 0
  | k + 1 => fun y => ∑ x ∈ G.neighborFinset y, walkProb G o k x / G.degree x

/-- `lim sup_n walkProb G o (2n) o ^ (1/(2n))`. When `o` has positive degree it is the spectral
radius `lim sup_n p_{2n}(o, o)^{1/(2n)}` of simple random walk on `G` from the root `o`, which sees
only the component of `o`. At an isolated root it is `0`. -/
noncomputable def spectralRadius {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (o : V) : ℝ :=
  limsup (fun n : ℕ => walkProb G o (2 * n) o ^ ((1 : ℝ) / (2 * n))) atTop

attribute [inherit_doc walkProb] walkProb.eq_1 walkProb.eq_2

end MathlibExt.Probability.ExpanderLimitPercolationThresholdAMR99Problem0027Wanted
