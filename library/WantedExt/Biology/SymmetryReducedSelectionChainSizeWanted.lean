/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.SelectionProcessSymmetry
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace WantedExt.Biology.SymmetryReducedSelectionChainSizeWanted

open Domains.Biology.PopulationGenetics.SelectionProcessSymmetry
open scoped BigOperators

open Classical in
/-- **Size of the symmetry-reduced selection Markov chain.** Let $(G,p)$ be a selection process
on $n=|G|$ sites. Finiteness and decidable equality of the sites allow binary states to be
enumerated and their alleles counted. Write $S=|\mathrm{Sym}(G,p)|$ and let $R$ be the number
of distinct orbits $[\mathbf x]=\{\mathbf x\circ\sigma:\sigma\in\mathrm{Sym}(G,p)\}$.

There is a transition function on pairs of orbits satisfying
$K(A,B)=\sum_{\mathbf z\in B}P_{\mathbf x\to\mathbf z}$ for every $\mathbf x\in A$.
The number of $1$ alleles is constant on each orbit, and
$$
\max\left(n+1,\,2+\frac{2^n-2}{S}\right)
\le R \le
2+\frac{1}{S}\sum_{k=1}^{n-1}\binom{n}{k}\gcd\left(S,\,k!\,(n-k)!\right).
$$
If $S=n!$, then $R=n+1$ and two states are in the same orbit exactly when they have the
same number of $1$ alleles.

Source: Benjamin Allen, “Symmetry in models of natural selection,” Journal of The Royal
Society Interface 20 (2023), 20230306, doi:10.1098/rsif.2023.0306. -/
theorem_wanted reducedChain_card_bounds
    {G : Type*} [Fintype G] [DecidableEq G] (P : SelectionProcess G) :
    let orbit (x : G → Fin 2) : Finset (G → Fin 2) :=
      Finset.univ.filter fun z =>
        ∃ σ : Equiv.Perm G, σ ∈ P.symmetryGroup ∧ z = x ∘ σ
    let orbits : Finset (Finset (G → Fin 2)) := Finset.univ.image orbit
    let ones (x : G → Fin 2) : ℕ := (Finset.univ.filter fun g => x g = 1).card
    let n := Fintype.card G
    let S := Nat.card P.symmetryGroup
    let R := orbits.card
    let weightedSum : ℕ := ∑ k ∈ Finset.Ico 1 n,
      n.choose k * Nat.gcd S (k.factorial * (n - k).factorial)
    (∃ K : orbits → orbits → ℝ,
      ∀ (A B : orbits) (x : G → Fin 2), x ∈ A.val →
        K A B = ∑ z ∈ B.val, P.transition x z) ∧
    (∀ x y : G → Fin 2, y ∈ orbit x → ones x = ones y) ∧
    max ((n : ℝ) + 1) (2 + ((2 : ℝ) ^ n - 2) / (S : ℝ)) ≤ (R : ℝ) ∧
    (R : ℝ) ≤ 2 + (weightedSum : ℝ) / (S : ℝ) ∧
    (S = n.factorial →
      R = n + 1 ∧ ∀ x y : G → Fin 2, y ∈ orbit x ↔ ones x = ones y)

end WantedExt.Biology.SymmetryReducedSelectionChainSizeWanted
