/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Continuous
public import MathlibExt.Dynamics.Preperiodic

@[expose] public section

namespace MathlibExt.Dynamics.OpenSetTransitivityWanted

/-- **Topological transitivity.** For a continuous self-map $f : X \to X$ of a metric space,
$P(f)$ holds if and only if, for every pair of nonempty open sets $U, V \subseteq X$, there
exist $x \in U$ and $n \in \mathbb{N}$ with $0 < n$ and $f^n(x) \in V$.

Source: Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS Graduate
Studies in Mathematics 140, author's preliminary version, §11.3, pp. 295–296, definition
following (11.9),
[author's version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=307). -/
public def_wanted IsTopologicallyTransitive (X : Type*) [MetricSpace X] :
    {P : (X → X) → Prop //
      ∀ f : X → X, Continuous f →
        (P f ↔ ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
          ∃ x ∈ U, ∃ n : ℕ, 0 < n ∧ f^[n] x ∈ V)}

end MathlibExt.Dynamics.OpenSetTransitivityWanted
