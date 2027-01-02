/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.SignedCyclicReversalInterleavingDefs

/-!
# Equality of signed cyclic reversal distance and Euler genus

`Domains.Biology.ComputationalBiology.SignedCyclicReversal` defines signed cyclic permutations,
their reversal distance and their Euler genus, and proves that the genus is at most the distance;
`Domains.Biology.ComputationalBiology.SignedCyclicReversalInterleavingDefs` defines reversible
pairs, the interleaving graph and the steps of the Hannenhalli–Pevzner algorithm. We state the
progress lemma behind that algorithm, and equality, with that algorithm, for signed cyclic
permutations with elements of both signs whose interleaving graph has no non-trivial orientable
component.

## References

* [N. Fuladi, A. Hubard and A. de Mesmay, *Degenerate crossing number and signed reversal
  distance* (§2.2 and §§4.1–4.3)][fuladiDegenerateV3].
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.SignedCyclicReversal

namespace SignedOrder

variable {n : ℕ}

/-- **Progress lemma.** If labels `j` and `j + 1` form a reversible pair of a signed cyclic
permutation `p`, and a signed cyclic reversal turns `p` into `q`, in which `j` and `j + 1` are
homotopic, then the Euler genus drops by exactly one: `eg(q) = eg(p) - 1`.

Source: [N. Fuladi, A. Hubard and A. de Mesmay, *Degenerate crossing number and signed reversal
distance* (Lemma 4.1, p. 16)][fuladiDegenerateV3]. -/
theorem_wanted eulerGenus_add_one_of_isReversiblePair (p q : SignedOrder n) (j : Fin n)
    (hj : p.IsReversiblePair j) (hpq : p.ReversalStep q) (hq : q.IsHomotopicPair j) :
    q.eulerGenus + 1 = p.eulerGenus

/-- **Equality, and the Hannenhalli–Pevzner algorithm.** Let `p` be a non-orientable signed
cyclic permutation, one with labels of both signs, whose interleaving graph has no non-trivial
orientable connected component. Then the signed cyclic reversal distance of `p` equals its Euler
genus. Moreover, every complete run of the Hannenhalli–Pevzner algorithm from `p`, greedy steps
until no reversible pair is left, takes exactly `eg(p)` steps and ends at the positive identity up
to rotation and flip.

The source's Theorem 4.2 assumes that `p` is non-orientable and reduced, meaning that its
portions tree (§2.2) is a single vertex. The hypothesis here is instead that `L_π` has no
non-trivial orientable component. By the source's Lemmas 4.10 and 4.12, for a non-orientable `p`
this says that `p` has no non-trivial orientable portion, the form in which the source's proof of
its Lemma 4.3 uses reducedness. Homotopic labels, which the source identifies by cleaning, are
allowed here. The source says that the algorithm gives a sorting sequence of length `eg(p)`; the
statement says this of every complete run, whichever pair of maximal score and whichever of its
reversals each step takes. The source does not prove the theorem in this form.

Source: [N. Fuladi, A. Hubard and A. de Mesmay, *Degenerate crossing number and signed reversal
distance* (Theorem 4.2, p. 17; Lemma 4.10, p. 23; Lemma 4.12, p. 24)][fuladiDegenerateV3]. -/
theorem_wanted reversalDistance_eq_eulerGenus (p : SignedOrder n)
    (hp : ∃ j k, p.negative j ≠ p.negative k) (hred : ¬ p.HasNontrivialOrientableComponent) :
    p.reversalDistance = p.eulerGenus ∧
      ∀ (k : ℕ) (path : Fin (k + 1) → SignedOrder n), path 0 = p →
        (∀ i : Fin k, (path i.castSucc).IsGreedyStep (path i.succ)) →
        (∀ j, ¬ (path (Fin.last k)).IsReversiblePair j) →
        k = p.eulerGenus ∧ (identity n).IsEquivalent (path (Fin.last k))

end SignedOrder

end WantedExt.Biology.ComputationalBiology.SignedCyclicReversal
