/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.ConnectionWindows
public import Mathlib.Data.Finset.Sym
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import MathlibExt.Probability.CorrelationInequalities.InfiniteBK

/-! # The finite-set boundary flux for independent bond percolation -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech
open scoped NNReal

variable {V : Type*} (G : SimpleGraph V)

/-- **Oriented edge boundary.** Take every ordered adjacent pair with its first vertex in the
finite set $S$ and its second vertex outside $S$. Local finiteness makes this set finite.

Source: Local definition for the finite-set flux criterion; see [H. Duminil-Copin and V. Tassion,
*A new proof of the sharpness of the phase transition for Bernoulli percolation and the Ising
model* (§1.1, equations (1.1)–(1.2))][DuminilCopinTassion2016Sharpness] for the surrounding
result. -/
noncomputable def boundaryPairs [G.LocallyFinite] (S : Finset V) : Finset (V × V) := by
  classical
  exact S.biUnion (fun x => ((G.neighborFinset x) \ S).image (fun y => (x, y)))

variable {G} in
/-- **Boundary pair membership.** An ordered pair is in the oriented edge boundary precisely when
it is an edge $(x,y)$ directed from $x\in S$ to $y\notin S$.

Source: Local proof for the finite-set flux criterion; see [H. Duminil-Copin and V. Tassion, *A
new proof of the sharpness of the phase transition for Bernoulli percolation and the Ising model*
(§1.1, equations (1.1)–(1.2))][DuminilCopinTassion2016Sharpness] for the surrounding result. -/
theorem mem_boundaryPairs [G.LocallyFinite] {S : Finset V} {e : V × V} :
    e ∈ boundaryPairs G S ↔ e.1 ∈ S ∧ G.Adj e.1 e.2 ∧ e.2 ∉ S := by
  classical
  rcases e with ⟨x, y⟩
  simp [boundaryPairs]

/-- **Window two-point function.** For Bernoulli bond density $p$, this is the probability
that $x$ and $y$ are connected by open edges restricted to the finite edge window $F$.

Source: Local definition for the finite-set flux criterion; see [H. Duminil-Copin and V. Tassion,
*A new proof of the sharpness of the phase transition for Bernoulli percolation and the Ising
model* (§1.1, equations (1.1)–(1.2))][DuminilCopinTassion2016Sharpness] for the surrounding
result. -/
noncomputable def windowProb (p : ℝ≥0) (hp : p ≤ 1) (F : Finset (Sym2 V)) (x y : V) : ℝ :=
  (bernoulliProductMeasure (E := Sym2 V) p hp).real (windowConnection G F x y)

/-- **Finite-set flux.** For $o\in S$, sum over oriented edges $(x,y)$ leaving $S$ the
probability that $o$ reaches $x$ inside $S$, times the bond density $p$.

Source: Local definition for the finite-set flux criterion; see [H. Duminil-Copin and V. Tassion,
*A new proof of the sharpness of the phase transition for Bernoulli percolation and the Ising
model* (§1.1, equations (1.1)–(1.2))][DuminilCopinTassion2016Sharpness] for the surrounding
result. -/
noncomputable def boundaryFlux [G.LocallyFinite] (p : ℝ≥0) (hp : p ≤ 1) (o : V)
    (S : Finset V) : ℝ :=
  ∑ e ∈ boundaryPairs G S, windowProb G p hp S.sym2 o e.1 * p

/-- **Flux monotonicity in density.** On a countable locally finite graph, raising the bond
density $p$ cannot lower the finite-set flux.

Source: Local proof for the finite-set flux criterion; see [H. Duminil-Copin and V. Tassion, *A
new proof of the sharpness of the phase transition for Bernoulli percolation and the Ising model*
(§1.1, equations (1.1)–(1.2))][DuminilCopinTassion2016Sharpness] for the surrounding result. -/
theorem boundaryFlux_mono [Countable V] [G.LocallyFinite] {p q : ℝ≥0} (hp : p ≤ 1) (hq : q ≤ 1)
    (hpq : p ≤ q) (o : V) (S : Finset V) : boundaryFlux G p hp o S ≤ boundaryFlux G q hq o S := by
  classical
  apply Finset.sum_le_sum
  intro e _
  apply mul_le_mul _ (show (p : ℝ) ≤ q from hpq) p.2 measureReal_nonneg
  exact ibk_measure_mono_parameter hp hq hpq S.sym2 (windowConnection_dependsOn G _ _ _)
    (windowConnection_increasing G _ _ _)

attribute [inherit_doc boundaryFlux] boundaryFlux.eq_1
attribute [inherit_doc boundaryPairs] boundaryPairs.eq_1
attribute [inherit_doc windowProb] windowProb.eq_1

end MathlibExt.Probability.PercolationLocality
