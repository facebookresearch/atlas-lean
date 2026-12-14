# A domino system tiles the quadrant iff the plane of a Peano system has a compatible partition

Let $(\mathcal N, \mathcal Z, \mathcal S, \pi)$ be a [Peano system](peano-system.md), and let $\mathbb D = (D, H, V)$ be a domino system: a finite nonempty set $D = \{d_1, \ldots, d_\ell\}$ of domino types, with $d_1, \ldots, d_\ell$ distinct, and maps $H$ and $V$ that assign to each $d \in D$ subsets $H(d), V(d) \subseteq D$. A *compatible tiling* of $\mathbb D$ is a map $t : \mathbb N \times \mathbb N \to D$ with $t[m + 1, n] \in H(t[m, n])$ and $t[m, n + 1] \in V(t[m, n])$ for all $m, n \in \mathbb N$; it is a solution of the [quadrant tiling instance](../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) $(D, \{(d, d') : d' \in H(d)\}, \{(d, d') : d' \in V(d)\})$.

Then $\mathbb D$ has a compatible tiling if and only if there are pairwise disjoint sets $A_1, \ldots, A_\ell$, some possibly empty, with $A_1 \cup \cdots \cup A_\ell = \mathcal N \times_\pi \mathcal N$, such that for all $u, v, u', v' \in \mathcal N$ and all $1 \le i, j \le \ell$ with $\pi(u, v) \in A_i$ and $\pi(u', v') \in A_j$:

- (D1) if $\pi(u, u') \in \mathcal S$ and $v = v'$, then $d_j \in H(d_i)$;
- (D2) if $\pi(v, v') \in \mathcal S$ and $u = u'$, then $d_j \in V(d_i)$.

## Remarks

The source states: "The domino problem can be easily reformulated in pure set-theoretic terms. To this purpose, we observe that any tiling $t$ for a domino system induces a partitioning of the integer plane $\mathbb N \times \mathbb N$, as it associates exactly one domino type to each pair $\langle n, m \rangle \in \mathbb N \times \mathbb N$. Hence, given a domino system $\mathbb D = (\{d_1, \ldots, d_\ell\}, H, V)$, the domino problem for $\mathbb D$ can be expressed in set-theoretic terms as the problem of deciding whether there exists a partitioning $P = (A_1, \ldots, A_\ell)$ of $\mathcal N \times_\pi \mathcal N$, for some fixed Peano system $\mathbb S = (\mathcal N, \mathcal Z, \mathcal S, \pi)$, such that for all $u, v, u', v' \in \mathcal N$, and for all $1 \le i, j \le \ell$ such that $\pi(u, v) \in A_i$ and $\pi(u', v') \in A_j$, (D1) if $\pi(u, u') \in \mathcal S$ (i.e., $u'$ is the successor of $u$) and $v = v'$ then $d_j \in H(d_i)$, and (D2) if $\pi(v, v') \in \mathcal S$ (i.e., $v'$ is the successor of $v$) and $u = u'$ then $d_j \in V(d_i)$. Notice that from the properties of Peano systems it follows that if a domino system $\mathbb D$ admits a compatible tiling $t$ then we can construct a partitioning of the integer plane which satisfies (D1) and (D2) however the Peano system is chosen." (p. 233), after "Definition 1 (Domino problem). A domino system is a triple $\mathbb D = (D, H, V)$, where $D = \{d_1, \ldots, d_\ell\}$ is a finite nonempty set of domino types, and $H$ and $V$, respectively the horizontal and vertical compatibility conditions, are two functions which associate to each domino type $d \in D$ a subset of $D$, respectively $H(d)$ and $V(d)$. A tiling $t$ for a domino system $\mathbb D = (D, H, V)$ is any mapping which associates a domino type in $D$ to each ordered pair of natural numbers in $\mathbb N \times \mathbb N$. A tiling $t$ is said to be compatible if and only if $t[m + 1, n] \in H(t[m, n])$ and $t[m, n + 1] \in V(t[m, n])$ for all $n, m \in \mathbb N$." (p. 233). The page reads "for some fixed Peano system" as "for each Peano system", which is how the proof of Theorem 2 uses it: the partition it builds from a model lives on the model's Peano system, and the partition it builds from a tiling lives on $\mathbb S_0$ (pp. 234–235). It reads a partitioning $(A_1, \ldots, A_\ell)$ as a tuple of pairwise disjoint sets with union $\mathcal N \times_\pi \mathcal N$ that may include empty sets, since a tiling need not use every domino type, and takes $d_1, \ldots, d_\ell$ distinct, as in "$D = \{d_1, \ldots, d_\ell\}$".

## Depends on

- [Peano systems relative to a pairing function](peano-system.md)
- [The quadrant tiling problem](../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)

## Proof depends on

The proof uses that every Peano system is isomorphic to the natural numbers with $0$ and the successor map (see the Expansion).

## Expansion

The source justifies the lemma only by "from the properties of Peano systems it follows that" (p. 233) and refers to [14], Y. Moschovakis, *Notes on Set Theory*, second edition, Springer, 2005, for Peano systems. A complete expansion adds a page, resting on a source that proves it, stating that for every Peano system $(\mathcal N, \mathcal Z, \mathcal S, \pi)$ there is a bijection $h : \mathbb N \to \mathcal N$ with $h(0) = \mathcal Z$ and $h(n + 1) = \mathcal S h(n)$ for all $n$, and lists it above. The lead is [14], which was not read for this page.

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224–237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, the copy EPTCS deposited, with its published page numbers: §5, Definition 1 and the paragraphs after Definition 2, p. 233.
