/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

open scoped ENNReal

namespace WantedExt.Analysis.PolynomialHullWanted

/-- **Polynomial hull.** For a compact set $K \subseteq \mathbb{C}$, the polynomial hull
$\widehat{K}$ is the set of all $z \in \mathbb{C}$ such that $|P(z)| \le \sup_{w \in K} |P(w)|$
for every polynomial $P$ in one complex variable. The supremum is taken in $[0, \infty]$,
hence $0$ when $K$ is empty; the test polynomial $1$ gives $\widehat{\varnothing} = \varnothing$.

Source: Jiří Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field*,
version 1.10 (November 5, 2026), §9.3, Definition 9.3.1, p. 214. -/
def polynomialHull (K : Set ℂ) (_hK : IsCompact K) :
    { S : Set ℂ //
      ∀ z, z ∈ S ↔ ∀ P : Polynomial ℂ,
        (‖P.eval z‖₊ : ℝ≥0∞) ≤ ⨆ w : ↥K, (‖P.eval (w : ℂ)‖₊ : ℝ≥0∞) } := by
  refine ⟨{z | ∀ P : Polynomial ℂ, ∃ M : ℝ≥0∞,
    IsLUB (Set.range fun w : ↥K => (‖P.eval (w : ℂ)‖₊ : ℝ≥0∞)) M ∧ (‖P.eval z‖₊ : ℝ≥0∞) ≤ M}, ?_⟩
  intro z
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun P => ?_
  exact ⟨fun ⟨_, hM, h⟩ => h.trans (hM.unique isLUB_iSup).le, fun h => ⟨_, isLUB_iSup, h⟩⟩

end WantedExt.Analysis.PolynomialHullWanted
