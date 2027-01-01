/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Set.Defs

@[expose] public section

namespace WantedExt.Logic.CounterMachineConfigurationSegmentWanted

/-- **Special segment symbols.** The five symbols $c_1$, $c_2$, $\#$, $\mathit{beg}$ and
$\mathit{pad}$ adjoined to the transition labels: two counter symbols, a parity marker, a begin
marker and a padding symbol. -/
inductive Special where
  | c1 | c2 | hash | beg | pad

/-- **Atomic propositions.** $AP = \Delta \cup \{c_1, c_2, \#, \mathit{beg}, \mathit{pad}\}$: the
transition labels together with the five special segment symbols, adjoined disjointly so that the
five symbols are pairwise distinct and lie outside $\Delta$. -/
abbrev AP (Δ : Type*) := Δ ⊕ Special

/-- **Segment code for a two-counter configuration.** For a finite set $\Delta$ of transition
labels, a label $\delta \in \Delta$ and a valuation $\nu : \{1, 2\} \to \mathbb{N}$, the set of
finite words over $2^{AP}$ coding the pair $(\delta, \nu)$, where $AP$ is $\Delta$ together with
five distinct symbols $c_1$, $c_2$, $\#$, $\mathit{beg}$ and $\mathit{pad}$ outside $\Delta$. A word
belongs to the set exactly when it has the form $\{\mathit{beg}, \delta\} P_1 \cdots P_m
\{\mathit{pad}\}^k$, where $m = \max\{\nu(1), \nu(2)\}$ and $k \ge 1$; each letter $P_i$ with
$1 \le i \le m$ is a nonempty subset of $\{\#, c_1, c_2\}$ with $\# \in P_i$ exactly when $i$ is
odd and $c_\ell \in P_i$ exactly when $i \le \nu(\ell)$ for $\ell \in \{1, 2\}$. For $m = 0$ there
are no counter letters, and $\{\mathit{pad}\}^k$ denotes $k$ copies of the padding letter.

Source: L. Bozzelli, A. Peron, and C. Sánchez, "Expressiveness and Decidability of Temporal Logics
for Asynchronous Hyperproperties", CONCUR 2022, LIPIcs 243, article 27,
doi:10.4230/LIPIcs.CONCUR.2022.27;
arXiv:2207.02956v1, Section 3.1, proof sketch of Theorem 3.6, definition of a segment. -/
public def_wanted counterMachineConfigurationSegment (Δ : Type*) [Fintype Δ] (δ : Δ)
    (ν : Fin 2 → ℕ) :
    {S : Set (List (Set (AP Δ))) //
      ∀ w : List (Set (AP Δ)), w ∈ S ↔
        ∃ k : ℕ, 1 ≤ k ∧ ∃ counters : List (Set (AP Δ)),
          counters.length = max (ν 0) (ν 1) ∧
          (∀ (j : ℕ) (h : j < counters.length),
            counters[j]'h ⊆ {Sum.inr Special.hash, Sum.inr Special.c1, Sum.inr Special.c2} ∧
            (counters[j]'h).Nonempty ∧
            (Sum.inr Special.hash ∈ counters[j]'h ↔ Odd (j + 1)) ∧
            (Sum.inr Special.c1 ∈ counters[j]'h ↔ j + 1 ≤ ν 0) ∧
            (Sum.inr Special.c2 ∈ counters[j]'h ↔ j + 1 ≤ ν 1)) ∧
          w = [{Sum.inr Special.beg, Sum.inl δ}] ++ counters ++
            List.replicate k {Sum.inr Special.pad}}

end WantedExt.Logic.CounterMachineConfigurationSegmentWanted
