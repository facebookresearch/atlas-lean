/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.LaplacianDynamicsMatrixTree
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Linear synthesis and degradation on a digraph

The transition weights use the source vertex as the first index. The dynamics act on
columns, whereas the sums over trees use the row convention.
-/

@[expose] public section

namespace WantedExt.Biology.SynthesisDegradation

open Matrix Filter Topology
open MathlibExt.Biology.Dynamics.SystemsBiology
open WantedExt.Biology.LaplacianDynamicsMatrixTreeWanted

open scoped Classical in
/-- **Steady states of linear synthesis and degradation.**

The ATLAS roadmap makes the following claims. On a finite set of vertices take fixed real
rates, all nonnegative: $W_{ij}$ from $i$ to $j$ (ignore loops), synthesis rates $s_i$ and
degradation rates $d_i$, with at least one $d_i>0$. Edges are the positive rates. Write
$F=L-\operatorname{diag}(d)$, where $L_{ji}=W_{ij}$ for $i\ne j$ and columns sum to zero.
Adjoin a vertex $\star$ with rates $s_i$ to $i$ and $d_i$ from $i$. Write $\rho_i$ for
the sum of products of edge rates over spanning trees directed towards $i$ in this graph.

1. Each real initial vector at time zero gives exactly one solution of $x'=Fx+s$ on the
   real line. A steady state is a real vector $y$ with $Fy+s=0$.
2. If the enlarged graph is strongly connected, $F$ is invertible and all its complex
   eigenvalues have negative real part. Its unique steady state $p=-F^{-1}s$ satisfies
   $p_i=\rho_i/\rho_\star$ with $\rho_\star>0$, and $\sum_i d_i p_i=\sum_i s_i$.
   It attracts every solution and is Lyapunov stable: for each $\varepsilon>0$ there is a
   $\delta>0$ such that initial distance below $\delta$ keeps the distance below
   $\varepsilon$ at all nonnegative times, in the maximum norm.
3. Let $T$ be the union of the terminal strongly connected components $C$ of the original
   graph with no degradation, and $U$ its complement. Terminal means no edge leaves the
   component. Set $N=F_{UU}$ and $B=F_{TU}$. If the enlarged graph is not strongly connected,
   $F_{UT}=0$, $N$ is invertible, and a steady state exists exactly when $s_T=0$ and
   $BN^{-1}s_U=0$. Both tests are empty when $T$ is empty.
4. Whenever a steady state exists, every solution converges to a steady state $y$ as time
   tends to positive infinity. To express the roadmap's null-vector prescription in blocks,
   put $y_U=-N^{-1}s_U$. On each $C$, distribute the mass

   $$\sum_{i\in C}\big(x_i(0)-(F_{CU}N^{-1}(x_U(0)-y_U))_i\big)$$

   in proportion to the spanning in-tree weights computed within $C$, whose sum is positive.

Source: ATLAS roadmap at `915ba62653`, *Steady states of linear synthesis–degradation
dynamics on a labeled digraph* (Setting, Theorem (1)–(4) and Expansion, first paragraph).
It credits [I. Mirzaev and D. M. Bortz, *Analytical Equilibrium Solutions of
Biochemical Systems with Synthesis and Degradation* (Proposition 3.1 and
Theorems 3.2–3.4)][mirzaev2014analytical] (not read; unverified).
The block expression spells out the limit here, not a transcription of a formula from
the paper. -/
public theorem_wanted steady_states_of_linear_synthesis_degradation
    {V : Type*} [Fintype V] [DecidableEq V] (W : V → V → ℝ) (s d : V → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hs : ∀ i, 0 ≤ s i) (hd : ∀ i, 0 ≤ d i) (hd₀ : d ≠ 0) :
    let F := laplacian W - diagonal d
    let Q := rateMatrix (fun a b : Option V => match a, b with
      | some i, some j => W i j
      | none, some j => s j
      | some i, none => d i
      | none, none => 0)
    let solution := fun x : ℝ → V → ℝ => ∀ t : ℝ, HasDerivAt x (F *ᵥ x t + s) t
    let steady := fun y : V → ℝ => F *ᵥ y + s = 0
    let terminal := fun C : Set V => IsTerminal W C ∧ ∀ i ∈ C, d i = 0
    let T : Set V := {i | ∃ C, terminal C ∧ i ∈ C}
    let U := Tᶜ
    let N := F.submatrix (Subtype.val : U → V) (Subtype.val : U → V)
    let B := F.submatrix (Subtype.val : T → V) (Subtype.val : U → V)
    let sU := fun i : U => s i
    (∀ a : V → ℝ, ∃! x : ℝ → V → ℝ, x 0 = a ∧ solution x) ∧
    (IsIrreducible Q →
      let p := -(F⁻¹ *ᵥ s)
      IsUnit F ∧ (∀ z ∈ spectrum ℂ (F.map Complex.ofReal), z.re < 0) ∧
      steady p ∧ (∀ y, steady y → y = p) ∧
      0 < treeWeight Q none ∧ (∀ i, p i = treeWeight Q (some i) / treeWeight Q none) ∧
      (∑ i, d i * p i) = ∑ i, s i ∧
      (∀ x, solution x → Tendsto x atTop (𝓝 p)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x, solution x → dist (x 0) p < δ →
        ∀ t : ℝ, 0 ≤ t → dist (x t) p < ε) ∧
    (¬ IsIrreducible Q →
      F.submatrix (Subtype.val : U → V) (Subtype.val : T → V) = 0 ∧ IsUnit N ∧
      ((∃ y, steady y) ↔ (∀ i : T, s i = 0) ∧ B *ᵥ (N⁻¹ *ᵥ sU) = 0)) ∧
    ((∃ y, steady y) → ∀ x, solution x → ∃ y, steady y ∧ Tendsto x atTop (𝓝 y) ∧
      (fun i : U => y i) = -(N⁻¹ *ᵥ sU) ∧
      ∀ C : Set V, terminal C →
        let R := F.submatrix (Subtype.val : C → V) (Subtype.val : U → V)
        let correction := R *ᵥ (N⁻¹ *ᵥ fun i : U => x 0 i - y i)
        let mass := ∑ i : C, (x 0 i - correction i)
        let total := ∑ i : C, treeWeightOn W C i
        0 < total ∧ ∀ i ∈ C, y i = mass * treeWeightOn W C i / total)

end WantedExt.Biology.SynthesisDegradation
