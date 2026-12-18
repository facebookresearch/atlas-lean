/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.MatroidCongestionGame

/-!
# Exponentially long best-response sequences beyond matroids

Theorem 3.1 of Ackermann, Röglin and Vöcking, the converse of
`MathlibExt.GameTheory.PotentialGame.CongestionGame.IsMatroidGame.bestResponse_convergence`:
every nonempty strategy space that is an anti-chain but not the set of bases of a matroid gives
games with exponentially long sequences of best-response moves.

## Implementation notes

* Ackermann, Röglin and Vöcking call a family `Σ` of subsets of a finite set `R` a non-matroid
  set system when `(R, {X ⊆ S | S ∈ Σ})` is not a matroid, that is, for an anti-chain `Σ`, when
  `Σ` is not the set of bases of a matroid (Lemma 3.4), and an anti-chain when no member of `Σ`
  is a proper subset of another (§3). The statement takes the second form of non-matroid, for
  matroids on `R` with any ground set.
* The statement asks for a nonempty family `F`. The empty family is an anti-chain and is the set
  of bases of no matroid, since every matroid has a base; but with it no player has a strategy,
  no strategy profile exists, and the conclusion fails. In Ackermann, Röglin and Vöcking's
  setting every player plays a strategy in each state (§1.1), and Proposition 3.5, which their
  proof of Lemma 3.4 uses, is stated for a nonempty collection.
* Their delays are natural numbers (§1.1); the statement asks for natural-number delays that are
  nondecreasing in the load. Their `O(n · |R|)` resources are read as at most `C n |R|` for a
  constant `C` that does not depend on `Σ` or `n`. They state Theorem 3.1 for every `n ∈ ℕ`; the
  statement takes `n ≥ 1`, since for `n = 0` there are no players and no move.
* A strategy space isomorphic to `Σ` is the image of `Σ` under an injection of `R` into the
  resources of the game.
* The proof, not formalized here, finds three resources at which `Σ` violates the matroid
  exchange property (Lemma 3.4) and chains `n` gadgets of four players each that count in
  binary (§3.2). There the top gadget is started "by, e.g., introducing one additional player",
  `4n + 1` players in all. A proof with `4n` players can instead give the top gadget's resource
  `r⁰` the same delay at load `1` as at load `2`: no other player uses that resource, so the
  gadget's first player then moves without being triggered, and the delays stay nondecreasing.
  The `4n` copies of `R` then hold all the resources, so `C = 4` should do. This suggestion is not
  checked here.

## References

* H. Ackermann, H. Röglin and B. Vöcking, "On the impact of combinatorial structure on
  congestion games", Journal of the ACM 55(6) (2008), 1–22; numbering of the authors' version of
  18 December 2007, the version read: §1.1, §3, Theorem 3.1, Corollary 3.2, Definition 3.3,
  Lemma 3.4, Proposition 3.5 and §3.2.
-/

@[expose] public section

namespace WantedExt.GameTheory.MatroidCongestionGameWanted

open MathlibExt.GameTheory.PotentialGame

/-- **Non-matroid strategy spaces admit exponentially long best-response sequences.** There is
a constant `C` with the following property. Let `F` be a nonempty family of subsets of a finite
set `R` that is an anti-chain, no member of `F` being a proper subset of another, and that is not
the set of bases of any matroid on `R`, and let `n ≥ 1`. Then there are a congestion game `G`
with `4n` players and a finite set `R'` of at most `C n |R|` resources, injections `f i : R ↪ R'`
for the players `i` and natural-number delays `D r k`, nondecreasing in the load `k`, such that

* the resource sets of player `i`'s strategies are exactly the images `f i '' X` of the members
  `X` of `F`,
* `G.delay r k = D r k` for every resource `r` and load `k`, and
* some sequence of `2ⁿ` best-response moves `s 0 → s 1 → ⋯ → s (2ⁿ)` exists in `G`.

Ackermann, Röglin and Vöcking's version (Theorem 3.1): for every non-matroid anti-chain `Σ` on a
set of resources `R` and every `n ∈ ℕ` there is a congestion game with `4n` players, each with a
strategy space isomorphic to `Σ`, and `O(n · |R|)` resources with non-negative and
non-decreasing delay functions, that has a best response sequence of length `2ⁿ`.

Source: H. Ackermann, H. Röglin and B. Vöcking, "On the impact of combinatorial structure on
congestion games", Journal of the ACM 55(6) (2008), 1–22, numbering of the authors' version of
18 December 2007 (the version read): Theorem 3.1. -/
public theorem_wanted exists_exponential_bestResponse_sequence :
    ∃ C : ℕ, ∀ (R : Type) [Fintype R] [DecidableEq R] (F : Finset (Finset R)), F.Nonempty →
      IsAntichain (· ⊆ ·) (F : Set (Finset R)) →
      (¬ ∃ M : Matroid R, ∀ B : Finset R, M.IsBase (B : Set R) ↔ B ∈ F) →
      ∀ n : ℕ, 0 < n →
        ∃ (R' : Type) (_ : Fintype R') (_ : DecidableEq R') (S : Fin (4 * n) → Type)
          (G : CongestionGame (Fin (4 * n)) R' S) (f : Fin (4 * n) → R ↪ R')
          (D : R' → ℕ → ℕ),
          Fintype.card R' ≤ C * n * Fintype.card R ∧
          (∀ i (B : Finset R'), (∃ a, G.uses i a = B) ↔ ∃ X ∈ F, B = X.map (f i)) ∧
          (∀ r, Monotone (D r)) ∧ (∀ r k, G.delay r k = D r k) ∧
          ∃ s : ℕ → ∀ i, S i, ∀ j < 2 ^ n, BestResponseMove G.cost (s (j + 1)) (s j)

end WantedExt.GameTheory.MatroidCongestionGameWanted
