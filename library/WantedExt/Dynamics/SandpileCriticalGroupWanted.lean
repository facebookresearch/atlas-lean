/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.Instances.Real.Lemmas
public import MathlibExt.Dynamics.SandpileConfluence

/-!
# The sandpile group

Recurrence here means accessibility by chip addition, not a test for forbidden sets.
The return probability at a finite horizon counts words of uniformly chosen non-sink vertices.
-/

open Filter Matrix MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted

namespace MathlibExt.Dynamics.AbelianSandpileWanted

/-- **Recurrent sandpile configurations and critical group.** Let $G$ be a finite connected
simple graph on at least two vertices with sink $s$. A stable configuration has a nonnegative
integer number of chips strictly below the degree at each non-sink vertex. Construct the map
sending each configuration to the stable endpoint of a legal toppling run. On the finite set
of stable configurations, adding chip counts and then stabilizing is commutative and associative.

A stable configuration $c$ is recurrent if from each stable configuration one can add some
nonnegative chip vector and stabilize to $c$. Equivalently, starting at $c$, the probability
of returning to $c$ at a positive time by step $n$ tends to one as $n$ tends to infinity.
Each step independently chooses a uniform non-sink vertex, adds one chip there and stabilizes.

Construct the sink-firing vector, equal to the reduced Laplacian times the all-ones vector
and giving one chip to each neighbor of the sink and zero elsewhere. Construct the finite
abelian group $K(G,s)$ on the recurrent configurations with addition given by stabilized addition.

Source: [D. Dhar, *Self-organized critical state of sandpile automaton models* (pp. 1613–1616)
(not read; unverified)][dhar1990sandpile]; [C. J. Klivans, *The Mathematics of Chip-Firing*
(Chapter 4, Sections 4.1–4.2) (not read; unverified)][klivans2018chipfiring]. -/
public def_wanted sandpileCriticalGroup {V : Type*} [instV : Fintype V] [decV : DecidableEq V]
    (G : SimpleGraph V) [decAdj : DecidableRel G.Adj] (s : V)
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    let Site := {v : V // v ≠ s}
    let Stable := {c : SandpileConfig s // ∀ v, ¬ IsUnstable G s c v}
    Σ stabilization : {f : SandpileConfig s → Stable //
        ∀ c, ∃ xs, TopplingRun G s hconn hcard c xs (f c).val},
      let stab := stabilization.val
      let plus (a b : Stable) := stab (a.val + b.val)
      let recurrent (c : Stable) := ∀ a : Stable, ∃ b : SandpileConfig s, stab (a.val + b) = c
      let R := {c : Stable // recurrent c}
      let step (a : Stable) (v : Site) := stab (a.val + Pi.single v 1)
      let returnProb (c : Stable) (n : ℕ) :=
        (Nat.card {w : Fin n → Site // ∃ k : ℕ, 0 < k ∧ k ≤ n ∧
          ((List.ofFn w).take k).foldl step c = c} : ℝ) / (Fintype.card Site : ℝ) ^ n
      {β : SandpileConfig s // (fun v => (β v : ℤ)) = reducedLaplacian G s *ᵥ 1 ∧
        ∀ v, β v = if G.Adj v.val s then 1 else 0} ×
      {K : AddCommGroup R //
        Finite Stable ∧ Finite R ∧
        (∀ a b, plus a b = plus b a) ∧
        (∀ a b c, plus (plus a b) c = plus a (plus b c)) ∧
        (∀ c, recurrent c ↔ Tendsto (returnProb c) atTop (nhds 1)) ∧
        ∀ a b : R, (K.add a b).val = plus a.val b.val}

end MathlibExt.Dynamics.AbelianSandpileWanted
