/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import MathlibExt.Combinatorics.SimpleGraph.MatrixTree

/-! # Abelian sandpile model on a finite graph with sink

The toppling rule `MathlibExt.Dynamics.AbelianSandpileWanted.abelianSandpile` of the abelian
sandpile model on a finite graph with sink, bundled with its defining equation through the
reduced Laplacian. The declarations keep the full names under which they were stated with the
wanted definition, so their pages stay linked.
-/

@[expose] public section

namespace MathlibExt.Dynamics.AbelianSandpileWanted

abbrev SandpileConfig {V : Type*} (s : V) :=
  { v : V // v ≠ s } → ℕ

def IsUnstable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : V) (c : SandpileConfig s)
    (v : { v : V // v ≠ s }) : Prop :=
  G.degree (v : V) ≤ c v

attribute [nolint docBlame] SandpileConfig

attribute [nolint docBlame unusedArguments] IsUnstable

/-- **Abelian sandpile model on a finite graph with sink.** On a finite connected simple graph
$G = (V, E)$ with $|V| \ge 2$ and sink $s \in V$, writing $\tilde{V} = V \setminus \{s\}$ for the
non-sink vertices, a sandpile configuration is a map $c : \tilde{V} \to \mathbb{N}$ assigning $c(v)$
chips to each $v \in \tilde{V}$; a vertex $v \in \tilde{V}$ is unstable when $c(v) \ge \deg_G(v)$;
toppling an unstable vertex $v$ yields the configuration $c'$ with
$c'(u) = c(u) - (\Delta_s)_{vu}$ for every $u \in \tilde{V}$, where $\Delta_s$ is the reduced
Laplacian of $G$ at $s$: $v$ loses $\deg_G(v)$ chips, each neighbor of $v$ gains one chip, and
chips toppled onto the sink disappear.

Sources: D. Dhar, "Self-organized critical state of sandpile automaton models", _Physical Review
Letters_ 64 (1990), no. 14, 1613–1616 (https://doi.org/10.1103/PhysRevLett.64.1613); C. J. Klivans,
_The Mathematics of Chip-Firing_, CRC Press, 2018, Chapter 2, Sections 2.1–2.2
(https://doi.org/10.1201/9781315206899); R. Cori and D. Rossin, "On the sandpile group of dual
graphs", _European Journal of Combinatorics_ 21 (2000), no. 4, 447–459, Section 2
(https://doi.org/10.1006/eujc.1999.0366). -/
@[nolint unusedArguments]
def abelianSandpile {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : V)
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    { topple : (c : SandpileConfig s) →
        { w : { v : V // v ≠ s } // IsUnstable G s c w } → SandpileConfig s //
      ∀ (c : SandpileConfig s)
        (v : { w : { v : V // v ≠ s } // IsUnstable G s c w })
        (u : { v : V // v ≠ s }),
        (topple c v u : ℤ) =
          (c u : ℤ) - MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted.reducedLaplacian
            G s (v : { v : V // v ≠ s }) u } :=
  ⟨fun c v u => Int.toNat ((c u : ℤ) -
      MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted.reducedLaplacian
        G s (v : { v : V // v ≠ s }) u),
    fun c v u => by
      refine Int.toNat_of_nonneg ?_
      obtain ⟨⟨v, hv⟩, hvu⟩ := v
      obtain ⟨u, hu⟩ := u
      simp only [MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted.reducedLaplacian,
        MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted.laplacianInt, Matrix.of_apply]
      split_ifs with h1 h2
      · subst h1
        have hle : G.degree v ≤ c ⟨v, hu⟩ := hvu
        omega
      · omega
      · omega⟩

end MathlibExt.Dynamics.AbelianSandpileWanted
