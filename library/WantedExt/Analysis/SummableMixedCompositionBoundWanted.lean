/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.PNat.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Analysis.SummableMixedCompositionBoundWanted

-- Chain of the first `j` maps: `K (idx (j-1)) ∘ ⋯ ∘ K (idx 0)`.
private def compChain {E ι : Type*} (K : ι → E → E) (idx : ℕ → ι) :
    ℕ → (E → E)
  | 0 => id
  | n + 1 => K (idx n) ∘ compChain K idx n

/-- **Summable mixed composition bound.** Let $C$ be a nonempty closed subset of a real Banach
space, $\Lambda$ a subset of a real Banach space, and $K_\lambda : C \to C$ a family of maps
indexed by $\lambda \in \Lambda$. A sequence of numbers $\theta_j \ge 0$, indexed by $j \ge 1$,
is a summable mixed composition bound for this family iff $\sum_{j=1}^\infty \theta_j < \infty$
and for every $j \ge 1$ and every tuple $(\lambda_1, \dots, \lambda_j)$ in $\Lambda$ (whose
entries need not agree), the composition $K_{\lambda_j} \circ \cdots \circ K_{\lambda_1}$ is
Lipschitz on $C$ with constant $\theta_j$.

The hypotheses that $C$ is nonempty and closed and that each $K_\lambda$ maps $C$ into $C$
are the source's setting; the definition does not use them.

Source: Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS Graduate
Studies in Mathematics 140, author's preliminary version, §9.4, Theorem 9.12, (9.42), printed
p. 269, https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=280. -/
public def_wanted summableMixedCompositionBound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (C : Set E) (_hCne : C.Nonempty) (_hCcl : IsClosed C)
    (Λ : Set F) (K : ↥Λ → E → E) (_hK : ∀ l : ↥Λ, Set.MapsTo (K l) C C)
    (θ : PNat → NNReal) :
    { P : Prop //
      P ↔ Summable θ ∧
        ∀ j : PNat, ∀ idx : ℕ → ↥Λ,
          LipschitzOnWith (θ j) (compChain K idx ↑j) C }

end WantedExt.Analysis.SummableMixedCompositionBoundWanted
