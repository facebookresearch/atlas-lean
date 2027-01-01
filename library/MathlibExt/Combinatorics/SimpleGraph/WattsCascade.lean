/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import MathlibExt.Combinatorics.Digraph.ThresholdActivation

/-!
# Watts fractional-threshold cascade on a finite simple graph
-/

namespace SimpleGraph

/-- The **Watts fractional-threshold cascade** on a finite simple graph $G$ starts with the
vertices in `seed` active at time zero. Each synchronous round retains every active vertex
and activates each vertex $v$ of positive degree for which the fraction of active neighbors
is at least its threshold $\varphi_v \in (0,1]$. The result at time $t$ is the active set
after $t$ rounds. Edges have unit weight and the absolute threshold is $\varphi_v \deg_G(v)$
at positive degree and $1$ at degree zero, so isolated vertices keep their initial state.

Source: [D. J. Watts, *A simple model of global cascades on random networks*
(Section 2) (not read; unverified)][watts2002cascades] and
[M. E. J. Newman, *Networks: An Introduction*
(Section 17.11) (not read; unverified)][newman2010networks]. -/
public noncomputable abbrev wattsCascade {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (φ : V → Set.Ioc (0 : ℝ) 1)
    (seed : Finset V) (t : ℕ) : Finset V :=
  (ThresholdActivation.step (fun u v => if G.Adj v u then (1 : ℝ) else 0)
    (fun v => if G.degree v = 0 then 1 else (φ v : ℝ) * G.degree v))^[t] seed

end SimpleGraph
