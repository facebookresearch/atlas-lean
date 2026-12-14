# A domino system has a compatible tiling iff its formula is satisfiable

Let $\mathbb D = (D, H, V)$ be a domino system, with $D = \{d_1, \ldots, d_\ell\}$ a finite nonempty set of distinct domino types and $H(d), V(d) \subseteq D$ for each $d \in D$, and let $\varphi_{\mathbb D}$ be the [formula of $\mathbb D$](formula-of-a-domino-system.md). Then $\mathbb D$ has a compatible tiling, a map $t : \mathbb N \times \mathbb N \to D$ with $t[m + 1, n] \in H(t[m, n])$ and $t[m, n + 1] \in V(t[m, n])$ for all $m, n \in \mathbb N$, if and only if $\varphi_{\mathbb D}$ is satisfiable, that is, some [pair-aware interpretation](pair-aware-interpretation.md) satisfies it.

Equivalently, the [quadrant tiling instance](../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) $(D, \{(d, d') : d' \in H(d)\}, \{(d, d') : d' \in V(d)\})$ has a solution if and only if $\varphi_{\mathbb D}$ is satisfiable.

## Remarks

The source states, in the proof of Theorem 2: "We show next that $\varphi_{\mathbb D}$ is satisfiable if and only if the domino system $\mathbb D$ admits a compatible tiling." (p. 235). It proves the forward direction from a model $I$ through "Plainly, $(I\mathsf N, I\mathsf Z, I\mathsf S, \pi^I)$ is a Peano system, as $\mathtt{is\_Peano}(\mathsf N, \mathsf Z, \mathsf S)$ is a conjunct of $\varphi_{\mathbb D}$." and the conditions (D1) and (D2) for the blocks $I\mathsf Q_1, \ldots, I\mathsf Q_\ell$, and the converse with "any interpretation $I$ such that $\pi^I = \pi_{\mathrm{Kur}}$, $I\mathsf N = \mathcal N_0$, $I\mathsf Z = \emptyset$, $I\mathsf S = \mathcal S_0$, $I\mathsf Q_i = A_i$ (for $i = 1, \ldots, \ell$)", where $(A_1, \ldots, A_\ell)$ is "the induced partitioning of $\mathcal N_0 \times \mathcal N_0$ which satisfies (D1) and (D2), relative to the Peano system $\mathbb S_0 = (\mathcal N_0, \emptyset, \mathcal S_0, \pi_{\mathrm{Kur}})$" (p. 235).

## Depends on

- [The formula of a domino system](formula-of-a-domino-system.md)
- [Pair-aware interpretations of set and map variables](pair-aware-interpretation.md)
- [The quadrant tiling problem](../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)

## Proof depends on

- [Models of the Peano-system formula are Peano systems](models-of-is-peano-are-peano-systems.md)
- [The Zermelo numerals with Kuratowski pairs satisfy the Peano-system formula](zermelo-numerals-satisfy-the-peano-system-formula.md)
- [A domino system tiles the quadrant iff the plane of a Peano system has a compatible partition](domino-tiling-iff-peano-plane-partition.md)

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224–237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, the copy EPTCS deposited, with its published page numbers: proof of Theorem 2, pp. 234–235; Definition 1, p. 233.
