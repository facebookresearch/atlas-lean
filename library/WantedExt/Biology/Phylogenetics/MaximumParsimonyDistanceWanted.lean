/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.MaximumParsimonyDistance

/-!
# The maximum parsimony distance: SPR bounds and fixed numbers of states

Deferred statements about the maximum parsimony distance $d_{MP}$ of
`Domains.Biology.Phylogenetics.MaximumParsimonyDistance`: the unrooted subtree prune and regraft
(SPR) distance bounds it from above, for unrooted binary trees and, through their unrooted versions,
for rooted binary trees; and when the number of states of the characters is fixed, the maximum
can miss every character convex on one of the trees, or fall short of a character with one more
state.

Rooted binary phylogenetic trees on a set of taxa $X$ are given as the rooted SPR distance
`rsprDist` takes them: as unrooted binary phylogenetic trees on $X$ together with one more taxon
$\rho$, whose leaf hangs from the root. The parsimony score of a character on $X$ on such a tree
leaves the leaf $\rho$ free.

## References

* M. Fischer and S. Kelk, *On the Maximum Parsimony distance between phylogenetic trees*,
  arXiv:1402.1553v1, 2014.
-/

public section

namespace WantedExt.Biology.Phylogenetics.MaximumParsimonyDistanceWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted
open Cslib.Bioinformatics.Phylogenetics.Splits
open Domains.Biology.Phylogenetics.MaximumParsimonyDistance
open WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted (rsprDist)

-- `ℓ[T] χ` is the parsimony score of the character `χ` on the tree `T`: the length
-- `charLength` on the graph of `T`, with the leaves of `T` as the labelled vertices.
local notation "ℓ[" T "]" =>
  charLength (UnrootedBinaryTree.G T) (fun x => Subtype.val (UnrootedBinaryTree.label T x))

/-- **A fixed number of states does not suffice for the maximum parsimony distance.**
Write $l_\chi(T)$ for the parsimony score of a character $\chi$ on an unrooted binary
phylogenetic tree $T$, and call $\chi$ convex on $T$ when $l_\chi(T)$ is one less than the number
of states $\chi$ takes.

1. For some $r \ge 2$, some $n$ and some unrooted binary phylogenetic trees $T_1$, $T_2$ on the
   taxa $\{0, \dots, n - 1\}$, every character $\chi$ with values in $\{0, \dots, r - 1\}$ that
   maximizes $|l_\chi(T_1) - l_\chi(T_2)|$ among such characters is convex on neither tree.
2. For every $r > 1$ there are unrooted binary phylogenetic trees $T_1$, $T_2$ on the taxa
   $\{0, \dots, (r + 1)^2 - 1\}$ and a character $\chi$ with values in $\{0, \dots, r\}$ that
   takes all $r + 1$ of them, such that $|l_\psi(T_1) - l_\psi(T_2)| < |l_\chi(T_1) - l_\chi(T_2)|$
   for every character $\psi$ with values in $\{0, \dots, r - 1\}$ that takes all $r$ of them.

Source: M. Fischer and S. Kelk, *On the Maximum Parsimony distance between phylogenetic trees*,
arXiv:1402.1553v1, 2014, Lemma 3.7 and Theorem 3.16, which shows item 1 with $r = 2$ and two
binary trees on $8$ taxa and draws the trees of both results rooted, parsimony scores not
depending on the root (Section 2). -/
theorem_wanted fixed_number_of_states_not_enough :
    (∃ (r n : ℕ) (_ : 2 ≤ r) (T₁ T₂ : UnrootedBinaryTree (Fin n)), ∀ χ : Fin n → Fin r,
      (∀ ψ : Fin n → Fin r, Nat.dist (ℓ[T₁] ψ) (ℓ[T₂] ψ) ≤ Nat.dist (ℓ[T₁] χ) (ℓ[T₂] χ)) →
        ¬ IsConvex T₁ χ ∧ ¬ IsConvex T₂ χ) ∧
    ∀ r : ℕ, 1 < r → ∃ (T₁ T₂ : UnrootedBinaryTree (Fin ((r + 1) ^ 2)))
      (χ : Fin ((r + 1) ^ 2) → Fin (r + 1)), Function.Surjective χ ∧
        ∀ ψ : Fin ((r + 1) ^ 2) → Fin r, Function.Surjective ψ →
          Nat.dist (ℓ[T₁] ψ) (ℓ[T₂] ψ) < Nat.dist (ℓ[T₁] χ) (ℓ[T₂] χ)

/-- **The unrooted SPR distance bounds the maximum parsimony distance.** For unrooted binary
phylogenetic trees $T_1$ and $T_2$ on a finite set of taxa $X$, every character $\chi : X \to C$,
for any set of states $C$, has $|l_\chi(T_1) - l_\chi(T_2)| \le d_{SPR}(T_1, T_2)$, and the
maximum parsimony distance $d_{MP}(T_1, T_2)$, the largest value of
$|l_\chi(T_1) - l_\chi(T_2)|$ over all characters $\chi$ on $X$, satisfies
$d_{MP}(T_1, T_2) \le d_{SPR}(T_1, T_2)$. Here $l_\chi(T)$ is the parsimony score of $\chi$ on
$T$ and $d_{SPR}$ is the unrooted subtree prune and regraft distance.

Source: M. Fischer and S. Kelk, *On the Maximum Parsimony distance between phylogenetic trees*,
arXiv:1402.1553v1, 2014, Theorem 3.8 and Corollary 3.12, which are stated there for binary
phylogenetic trees. -/
theorem_wanted dist_charLength_le_sprDist {X : Type} [Fintype X] [DecidableEq X]
    (T₁ T₂ : UnrootedBinaryTree X) :
    (∀ (C : Type) (χ : X → C), Nat.dist (ℓ[T₁] χ) (ℓ[T₂] χ) ≤ sprDist T₁ T₂) ∧
      mpDist T₁ T₂ ≤ sprDist T₁ T₂

/-- **For rooted trees the maximum parsimony distance is bounded by the SPR distances.**
Let $\rho$ be a taxon of a finite set $Y$ and $X = Y \setminus \{\rho\}$.
Let $T_1$, $T_2$ be unrooted binary phylogenetic trees on $Y$, each standing for the rooted
binary phylogenetic tree on $X$ obtained by deleting the leaf $\rho$ and rooting at its
neighbour, and let $\tilde T_1$, $\tilde T_2$ be unrooted binary phylogenetic trees on $X$ such
that $\tilde T_i$ displays a quartet on distinct taxa of $X$ exactly when $T_i$ does (the rooted
trees with their roots suppressed). Then
$d_{MP}(T_1, T_2) = d_{MP}(\tilde T_1, \tilde T_2) \le d_{SPR}(\tilde T_1, \tilde T_2) \le
d_{rSPR}(T_1, T_2)$. Here $d_{MP}(T_1, T_2)$ is the greatest value of
$|l_\chi(T_1) - l_\chi(T_2)|$ over characters $\chi : X \to X$, with the parsimony score
$l_\chi(T_i)$ computed on $T_i$ with the leaf $\rho$ free; $d_{MP}(\tilde T_1, \tilde T_2)$, the
maximum parsimony distance, is the same greatest value with the scores computed on $\tilde T_1$
and $\tilde T_2$; $d_{SPR}$ is the unrooted subtree prune and regraft (SPR) distance and
$d_{rSPR}$ the rooted SPR distance. A tree displays the quartet $xy|zw$ when some side of one of
its edges contains $x$ and $y$ but neither $z$ nor $w$.

Source: M. Fischer and S. Kelk, *On the Maximum Parsimony distance between phylogenetic trees*,
arXiv:1402.1553v1, 2014, Theorem 3.11. -/
theorem_wanted mpDist_rooted_le_rsprDist {Y : Type} [Fintype Y] [DecidableEq Y] (ρ : Y)
    (T₁ T₂ : UnrootedBinaryTree Y) (U₁ U₂ : UnrootedBinaryTree {y // y ≠ ρ})
    (hU₁ : ∀ a b c d : {y // y ≠ ρ}, [a, b, c, d].Nodup →
      (DisplaysQuartet U₁ a b c d ↔ DisplaysQuartet T₁ a.1 b.1 c.1 d.1))
    (hU₂ : ∀ a b c d : {y // y ≠ ρ}, [a, b, c, d].Nodup →
      (DisplaysQuartet U₂ a b c d ↔ DisplaysQuartet T₂ a.1 b.1 c.1 d.1)) :
    (Finset.univ.sup fun χ : {y // y ≠ ρ} → {y // y ≠ ρ} =>
        Nat.dist (charLength T₁.G (fun x => (T₁.label x.1).1) χ)
          (charLength T₂.G (fun x => (T₂.label x.1).1) χ)) = mpDist U₁ U₂ ∧
      mpDist U₁ U₂ ≤ sprDist U₁ U₂ ∧ sprDist U₁ U₂ ≤ rsprDist ρ T₁ T₂

end WantedExt.Biology.Phylogenetics.MaximumParsimonyDistanceWanted
