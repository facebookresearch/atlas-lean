/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.FitchLabeling

/-!
# Operation count of Fitch's algorithm

`fitchOpCount` counts the work of the bottom-up phase (`fitch`) and the top-down phase
(`fitchLabeling`) of Fitch's algorithm for one character, with every state set computed once.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Phylogenetics.Parsimony

open FelsensteinPruning Tree

/-- **Operation count of Fitch's algorithm** on a rooted binary tree $t$ (edge weights are
ignored), for a finite set $S$ of $k$ states, observed leaf states $\sigma$ and a choice function
$\mathrm{ch}$ with $\mathrm{ch}(A) \in A$ for every nonempty finite $A \subseteq S$. Write $F(u)$
for the state set that `fitch` returns on a subtree $u$, and $\ell(t, s)$ for the labeling
`fitchLabeling` of $t$ with root state $s$.

State sets are stored as arrays of $k$ bits, and each $F(u)$ is computed once. Forming a singleton,
an intersection or a union, testing a set for emptiness and choosing an element of a nonempty set
cost $k$ operations each. Testing whether a state lies in a set costs $1$, and so does adding two
counts. Nothing else is charged.

* The bottom-up count $B$ is $k$ for a leaf. For an internal node with children $l$ and $r$ it is
  $B(l) + B(r) + 2k + 1$ if $F(l) \cap F(r) \ne \emptyset$, and $B(l) + B(r) + 3k + 2$ otherwise.
* The top-down count $D(t, s)$ for root state $s$ is $0$ for a leaf. For an internal node with
  children $l$ and $r$ it is $D(l, a_l) + D(r, a_r) + c_l + c_r$, where $a_l$ and $a_r$ are the
  states of $l$ and $r$ in $\ell(t, s)$, $c_l$ is $1$ if $s \in F(l)$ and $1 + k$ otherwise, and
  $c_r$ is $1$ if $s \in F(r)$ and $1 + k$ otherwise.
* The operation count is $B(t) + k + D(t, \mathrm{ch}(F(t)))$, where the middle term pays for the
  choice of the root state.

Source: the exact charges are a convention made here. For the two phases of the algorithm:
*Algorithms for Phylogenetic Reconstructions*, Bielefeld University lecture notes, summer 2019,
§5.2, pp. 28–29. -/
def fitchOpCount {L S R : Type*} [DecidableEq S] [Fintype S] (σ : L → S)
    (ch : {choose : Finset S → S // ∀ A : Finset S, A.Nonempty → choose A ∈ A})
    (t : Tree L S R) : ℕ :=
  bottomUp t + Fintype.card S + topDown t (ch.val (fitch σ t).1)
where
  /-- The operations that compute the state sets and the counts of all subtrees. -/
  bottomUp : Tree L S R → ℕ
    | leaf _ => Fintype.card S
    | node _ l _ r =>
      let k := Fintype.card S
      bottomUp l + bottomUp r +
        if ((fitch σ l).1 ∩ (fitch σ r).1).Nonempty then 2 * k + 1 else 3 * k + 2
  /-- The operations that compute the labeling from the state sets, for a given root state. -/
  topDown : Tree L S R → S → ℕ
    | leaf _, _ => 0
    | node P l Q r, s =>
      let k := Fintype.card S
      let z := fitchLabeling σ ch (node P l Q r) s
      topDown l z.1.1 + topDown r z.2.1 + (if s ∈ (fitch σ l).1 then 1 else 1 + k) +
        (if s ∈ (fitch σ r).1 then 1 else 1 + k)

end Cslib.Bioinformatics.Phylogenetics.Parsimony
