# Coding infinite pictures and tiling runs by words

For $\Sigma=\{a,b\}$, a recursive bijection $b:(\mathbb N\setminus\{0\})^2\to\mathbb N\setminus\{0\}$ codes a picture $p^\sigma$ by an infinite word $\sigma\in\Sigma^\omega$: its interior has $p^\sigma(i,j)=\sigma(b(i,j))$. The two axes carry the border symbol. A state labeling on the entire quadrant can likewise be coded by an infinite binary word.

For a Büchi tiling system $T$ and codes $\sigma,\rho$, the predicate that $\rho$ codes a Büchi-accepting run of $T$ on $p^\sigma$ is arithmetical. The same positive-index pairing codes a sequence of words $(\sigma_i)_{i\geq1}$ in one word by $\sigma_i(j)=\sigma(b(i,j))$.

## Depends on

- [Infinite pictures over a finite alphabet](infinite-pictures.md)
- [Büchi acceptance of infinite pictures](buchi-recognition.md)
- [Analytical hierarchy](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [The pairing function is computable](../../../degrees-and-hierarchies/arithmetical-hierarchy/computable-pair.md)
- [The first projection of the pairing function is computable](../../../degrees-and-hierarchies/arithmetical-hierarchy/computable-unpair-fst.md)
- [The second projection of the pairing function is computable](../../../degrees-and-hierarchies/arithmetical-hierarchy/computable-unpair-snd.md)

## Expansion

Separate the coding of interior letters, the coding of states including both axes, the arithmetical accepting-run test, and the coding of countably many distinct pictures and their witnesses.

## Sources

- Olivier Finkel, “Highly Undecidable Problems about Recognizability by Tiling Systems,” *Fundamenta Informaticae* 91(2), 305–323 (2009), [doi:10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045). proof of Theorem 5.6 (picture codes, run codes and countably many witnesses) in [arXiv:0811.3704v1](https://arxiv.org/abs/0811.3704v1).
