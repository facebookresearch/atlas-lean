# The Zermelo numerals with Kuratowski pairs satisfy the Peano-system formula

Let $N$ and $Z$ be distinct set variables and $S$ a map variable. Let $\mathcal N_0$ be the smallest set that contains $\emptyset$ and contains $\{u\}$ for each of its members $u$, let $\pi_{\mathrm{Kur}}(u, v) = \{\{u\}, \{u, v\}\}$ be the [Kuratowski pair](../../../SetTheory/axiomatic-set-theory/ordered-pair.md), and let $\mathcal S_0 = \{\pi_{\mathrm{Kur}}(u, v) : u, v \in \mathcal N_0 \text{ and } u \in v\}$. Every [pair-aware interpretation](pair-aware-interpretation.md) $I$ with $\pi^I = \pi_{\mathrm{Kur}}$, $I N = \mathcal N_0$, $I Z = \emptyset$ and $I S = \mathcal S_0$ satisfies the [Peano-system formula](peano-system-formula.md) $\mathtt{is\_Peano}(N, Z, S)$.

## Remarks

The source's claims beyond the statement above. The source says that the statement follows directly from the definition of $\mathbb S_0$, and concludes from it that $\mathtt{is\_Peano}(\mathsf N, \mathsf Z, \mathsf S)$ is satisfiable (proof of Theorem 2, p. 234). It defines $\mathcal N_0$ and $\mathcal S_0$ on p. 233 and $\pi_{\mathrm{Kur}}$ on p. 227.

## Depends on

- [The Peano-system formula](peano-system-formula.md)
- [Pair-aware interpretations of set and map variables](pair-aware-interpretation.md)
- [Ordered pair of sets](../../../SetTheory/axiomatic-set-theory/ordered-pair.md)

## Proof depends on

None.

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224–237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, the copy EPTCS deposited, with its published page numbers: proof of Theorem 2, p. 234; §5, p. 233 ($\mathcal N_0$ and $\mathcal S_0$); §2, p. 227 ($\pi_{\mathrm{Kur}}$).
