# A domino system tiles the quadrant iff the plane of a Peano system has a compatible partition

Let $(\mathcal N, \mathcal Z, \mathcal S, \pi)$ be a [Peano system](peano-system.md), and let $\mathbb D = (D, H, V)$ be a domino system: a finite nonempty set $D = \{d_1, \ldots, d_\ell\}$ of domino types, with $d_1, \ldots, d_\ell$ distinct, and maps $H$ and $V$ that assign to each $d \in D$ subsets $H(d), V(d) \subseteq D$. A *compatible tiling* of $\mathbb D$ is a map $t : \mathbb N \times \mathbb N \to D$ with $t[m + 1, n] \in H(t[m, n])$ and $t[m, n + 1] \in V(t[m, n])$ for all $m, n \in \mathbb N$; it is a solution of the [quadrant tiling instance](../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) $(D, \{(d, d') : d' \in H(d)\}, \{(d, d') : d' \in V(d)\})$.

Then $\mathbb D$ has a compatible tiling if and only if there are pairwise disjoint sets $A_1, \ldots, A_\ell$, some possibly empty, with $A_1 \cup \cdots \cup A_\ell = \mathcal N \times_\pi \mathcal N$, such that for all $u, v, u', v' \in \mathcal N$ and all $1 \le i, j \le \ell$ with $\pi(u, v) \in A_i$ and $\pi(u', v') \in A_j$:

- (D1) if $\pi(u, u') \in \mathcal S$ and $v = v'$, then $d_j \in H(d_i)$;
- (D2) if $\pi(v, v') \in \mathcal S$ and $u = u'$, then $d_j \in V(d_i)$.

## Remarks

The source's claims beyond the statement above. The source observes that a tiling of a domino system partitions the integer plane $\mathbb N \times \mathbb N$, since it gives each pair exactly one domino type, and that by the properties of Peano systems a compatible tiling yields a partition of the plane with (D1) and (D2) whichever Peano system is used (p. 233). Its domino systems, tilings and compatible tilings are those of Definition 1 (p. 233). The source states the reformulation for a fixed Peano system; the page reads it as holding for each Peano system, which is how the proof of Theorem 2 uses it: the partition it builds from a model lives on the model's Peano system, and the partition it builds from a tiling lives on $\mathbb S_0$ (pp. 234–235). The page reads a partitioning $(A_1, \ldots, A_\ell)$ as a tuple of pairwise disjoint sets with union $\mathcal N \times_\pi \mathcal N$ that may include empty sets, since a tiling need not use every domino type, and takes $d_1, \ldots, d_\ell$ distinct, as the source's notation $D = \{d_1, \ldots, d_\ell\}$ does.

## Depends on

- [Peano systems relative to a pairing function](peano-system.md)
- [The quadrant tiling problem](../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)

## Proof depends on

The proof uses that every Peano system is isomorphic to the natural numbers with $0$ and the successor map (see the Expansion).

## Expansion

The source justifies the lemma only by an appeal to the properties of Peano systems (p. 233) and refers to [14], Y. Moschovakis, *Notes on Set Theory*, second edition, Springer, 2005, for Peano systems. A complete expansion adds a page, resting on a source that proves it, stating that for every Peano system $(\mathcal N, \mathcal Z, \mathcal S, \pi)$ there is a bijection $h : \mathbb N \to \mathcal N$ with $h(0) = \mathcal Z$ and $h(n + 1) = \mathcal S h(n)$ for all $n$, and lists it above. The lead is [14], which was not read for this page.

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224–237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, the copy EPTCS deposited, with its published page numbers: §5, Definition 1 and the paragraphs after Definition 2, p. 233.
