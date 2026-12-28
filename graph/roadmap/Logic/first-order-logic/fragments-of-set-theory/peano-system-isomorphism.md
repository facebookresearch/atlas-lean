# Every Peano system is isomorphic to the natural numbers with zero and successor

Let $(\mathcal N, \mathcal Z, \mathcal S, \pi)$ be a [Peano system](peano-system.md). For $u \in \mathcal N$, write $\mathcal S u$ for the unique $v \in \mathcal N$ with $\pi(u,v) \in \mathcal S$. There is a bijection $h : \mathbb N \to \mathcal N$ such that

$$
h(0) = \mathcal Z, \qquad h(n+1) = \mathcal S h(n) \quad \text{for every } n \in \mathbb N.
$$

## Remarks

The source's claims beyond the statement above. In the proof sketch of Theorem 3.1 (§3.1, pp. 11–12), Doets lists the elements of each of two Peano systems by starting at its distinguished element and iterating its successor. Injectivity and the exclusion of the starting element from the successor's range rule out repetitions. Applying the induction axiom to the set of listed elements shows that every element occurs. The isomorphism matches elements with the same index.

This page takes the two triples in Doets's notation to be $(\mathbb N, 0, n \mapsto n+1)$ and $(\mathcal N, \mathcal Z, u \mapsto \mathcal S u)$. In Cantone and Longo's Definition 2, (P1) gives the distinguished element, (P2) the successor function, (P3) its injectivity and (P4) the exclusion of the distinguished element from its range. Induction in (P5) ranges over all subsets of $\mathcal N$, as in the full models of Maddy and Väänänen's Theorem 2. The pairing function $\pi$ encodes the graph of the successor; it is not an operation that $h$ must preserve.

## Depends on

- [Peano systems relative to a pairing function](peano-system.md)

## Proof depends on

None.

## Sources

- P. Maddy and J. Väänänen, *Philosophical Uses of Categoricity Arguments*, Cambridge University Press, 2023, read in [arXiv:2204.13754v2](https://arxiv.org/pdf/2204.13754v2): §2.2, Definitions 1–2 and the proof of Theorem 1, pp. 3–4; §2.3, Theorem 2 and footnote 9, p. 6 (the bijection for full models).
- H. C. Doets, [*Zermelo-Fraenkel Set Theory*](https://resources.illc.uva.nl/emeriti/uploaded_files/inlineitem/zf.pdf), University of Amsterdam lecture notes, 25 March 2022, §3.1, pp. 11–12 (the natural numbers with successor, the definition of isomorphism and Theorem 3.1).
- D. Cantone and C. Longo, [*A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions*](https://arxiv.org/pdf/1210.2461v1), GandALF 2012, Electronic Proceedings in Theoretical Computer Science 96, 2012, §5, Definition 2, p. 233 (the pairing-function convention).
