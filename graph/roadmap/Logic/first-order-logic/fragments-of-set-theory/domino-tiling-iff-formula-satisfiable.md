# A domino system has a compatible tiling iff its formula is satisfiable

Let $\mathbb D = (D, H, V)$ be a domino system, with $D = \{d_1, \ldots, d_\ell\}$ a finite nonempty set of distinct domino types and $H(d), V(d) \subseteq D$ for each $d \in D$, and let $\varphi_{\mathbb D}$ be the [formula of $\mathbb D$](formula-of-a-domino-system.md). Then $\mathbb D$ has a compatible tiling, a map $t : \mathbb N \times \mathbb N \to D$ with $t[m + 1, n] \in H(t[m, n])$ and $t[m, n + 1] \in V(t[m, n])$ for all $m, n \in \mathbb N$, if and only if $\varphi_{\mathbb D}$ is satisfiable, that is, some [pair-aware interpretation](pair-aware-interpretation.md) satisfies it.

Equivalently, the [quadrant tiling instance](../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) $(D, \{(d, d') : d' \in H(d)\}, \{(d, d') : d' \in V(d)\})$ has a solution if and only if $\varphi_{\mathbb D}$ is satisfiable.

## Remarks

The source's claims beyond the statement above. The source proves the statement in the proof of Theorem 2 (p. 235). From a model $I$ of $\varphi_{\mathbb D}$ it obtains the Peano system $(I\mathsf N, I\mathsf Z, I\mathsf S, \pi^I)$, because $\mathtt{is\_Peano}(\mathsf N, \mathsf Z, \mathsf S)$ is one of the conjuncts of $\varphi_{\mathbb D}$, and checks (D1) and (D2) for the blocks $I\mathsf Q_1, \ldots, I\mathsf Q_\ell$. Conversely, from a compatible tiling it takes the partition $(A_1, \ldots, A_\ell)$ of $\mathcal N_0 \times \mathcal N_0$ that the tiling induces, which satisfies (D1) and (D2) for the Peano system $\mathbb S_0 = (\mathcal N_0, \emptyset, \mathcal S_0, \pi_{\mathrm{Kur}})$, and any interpretation $I$ with $\pi^I = \pi_{\mathrm{Kur}}$, $I\mathsf N = \mathcal N_0$, $I\mathsf Z = \emptyset$, $I\mathsf S = \mathcal S_0$ and $I\mathsf Q_i = A_i$ for $i = 1, \ldots, \ell$ (p. 235).

## Depends on

- [The formula of a domino system](formula-of-a-domino-system.md)
- [Pair-aware interpretations of set and map variables](pair-aware-interpretation.md)
- [The quadrant tiling problem](../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)

## Proof depends on

- [Models of the Peano-system formula are Peano systems](models-of-the-peano-system-formula-are-peano-systems.md)
- [The Zermelo numerals with Kuratowski pairs satisfy the Peano-system formula](zermelo-numerals-satisfy-the-peano-system-formula.md)
- [A domino system tiles the quadrant iff the plane of a Peano system has a compatible partition](domino-tiling-iff-peano-plane-partition.md)

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224–237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, the copy EPTCS deposited, with its published page numbers: proof of Theorem 2, pp. 234–235; Definition 1, p. 233.
