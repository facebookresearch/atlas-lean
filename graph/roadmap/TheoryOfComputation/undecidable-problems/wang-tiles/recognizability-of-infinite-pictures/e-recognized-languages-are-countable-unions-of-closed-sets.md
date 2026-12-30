# E-recognized picture languages are countable unions of closed sets

Every language of infinite pictures that a tiling system E-recognizes is a union of countably many closed sets.

Let $\Sigma$ be an alphabet with at least two letters, and give $\Sigma^{\omega,\omega}$ the topology of [infinite pictures](tiling-systems-on-infinite-pictures.md). If a language $L\subseteq\Sigma^{\omega,\omega}$ is E-recognized by a tiling system $(\mathcal A,F)$ with state set $Q$, that is, $L$ is the set of $\omega$-pictures that have a run of $\mathcal A$ taking a state of $F$ at some position, then $L$ is a union of countably many [closed sets](../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md), a $\Sigma^0_2$ set.

## Depends on

- [Tiling systems and their acceptance conditions on infinite pictures](tiling-systems-on-infinite-pictures.md)
- [Closed set](../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)

## Proof depends on

- [Tychonoff's theorem](../../../../Topology/compactness/tychonoff-theorem.md)
- [Finite topological spaces are compact](../../../../Topology/compactness/finite-topological-space-compact.md)
- [A closed subset of a compact space is compact](../../../../Topology/compactness/closed-subset-compact.md)
- [The image of a compact subset under a map continuous on it](../../../../Topology/compactness/compact-subsets/image-of-compact-subset.md)
- [Products of Hausdorff spaces are Hausdorff](../../../../Topology/general-topology/hausdorff-separation/products-hausdorff.md)
- [A compact subset of a Hausdorff space is closed](../../../../Topology/general-topology/hausdorff-separation/compact-in-hausdorff-closed.md)

## Expansion

A good expansion adds pages, each from a source that settles it or with its proof reviewed, for the facts that the set of pairs $(p,\rho)$ with $\rho$ a run of $\mathcal A$ on $p$ is closed in $\Sigma^{\omega,\omega}\times Q^{\omega\times\omega}$ and that the set of all pairs $(p,\rho)\in\Sigma^{\omega,\omega}\times Q^{\omega\times\omega}$ with $\rho(v)\in F$ for some position $v$ is open, both of which Finkel's 2004 proof calls easy to see; for the fact that in $\Sigma^{\omega,\omega}\times Q^{\omega\times\omega}$ the intersection of a closed set and an open set is a union of countably many closed sets; for the compactness of $\Sigma^{\omega,\omega}$; for the fact that $\Sigma^{\omega,\omega}$ is a Hausdorff space; and for the continuity of the projection of $\Sigma^{\omega,\omega}\times Q^{\omega\times\omega}$ onto $\Sigma^{\omega,\omega}$.

## Sources

- O. Finkel, "On recognizable languages of infinite pictures", *International Journal of Foundations of Computer Science* 15(6) (2004) 823–840 (not read; unverified); read in arXiv:0901.3828v1, whose numbering is used here: Lemma 5.2 with its proof.
- O. Finkel, "Highly Undecidable Problems about Recognizability by Tiling Systems", *Fundamenta Informaticae* 91(2):305–323, 2009, doi:[10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045) (not read; unverified); read in arXiv:0811.3704v1: Section 4 for the topology and the class $\Sigma^0_2$, and the proof of Theorem 5.11.
