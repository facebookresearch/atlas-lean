# Conditional Solomonoff probability is not lower semicomputable

The conditional probability $M(xy \mid x) = M(xy) / M(x)$ of Solomonoff's prior is not lower semicomputable: the set of triples
$(x, xy, q)$ with $M(xy \mid x) > q$ is not recursively enumerable.

**Theorem.** Over an alphabet $\mathcal X$ with at least two symbols, for [Solomonoff's prior](solomonoff-s-prior-and-the-measure-mixture.md) $M$, the set

$$
\{ (x, xy, q) : M(xy \mid x) > q \} ,
$$

with $x, y$ finite strings and $q$ a rational number, is not recursively enumerable. Thus $M(xy \mid x)$ is not lower
semicomputable, although $M$ itself is lower semicomputable.

The source also shows that $M(xy \mid x)$ is limit computable, so it lies in $\Delta^0_2$ without being $\Sigma^0_1$-computable.

## Depends on

- [Solomonoff's prior and the measure mixture](solomonoff-s-prior-and-the-measure-mixture.md)
- [Recognizability by multi-stack machines](../../decidable-and-recognizable-predicates/tm2-recognizable.md)
- [The arithmetical class $\Sigma_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [The class Δₙ of the arithmetical hierarchy](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-delta.md)

## Proof depends on

- [Solomonoff's prior can fail to learn that every second symbol repeats its predecessor](solomonoff-s-prior-fails-to-learn-repeated-symbols.md): the linked proof covers the binary reference construction. Using it here for a general finite alphabet and an arbitrary reference machine requires the extension described there.
- [Universal dominance of Solomonoff's prior](universal-dominance-of-solomonoff-s-prior.md)

## Sources

- J. Leike and M. Hutter, "On the computability of Solomonoff induction and knowledge-seeking", in *Algorithmic Learning Theory (ALT 2015)*, Lecture Notes in Computer Science 9355, pp. 364–378, Springer, 2015, doi:10.1007/978-3-319-24486-0_24; numbering of the version arXiv:1507.04124v1: Theorem 6 with its proof and Theorem 3 (ii) (conditional $M$ is limit computable).
