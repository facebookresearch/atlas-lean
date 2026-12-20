# The witness machine on a larger output alphabet

Let $\mathcal X$ be a finite alphabet with more than two symbols and let $0$
and $1$ denote two distinct members. The finite-alphabet formulation asks for
a universal monotone machine $U'$ with output in $\mathcal X$ whose measure
mixture has a strict lower cut outside $\Delta^0_2$. That is, $x$ ranges over
**all** finite words in $\mathcal X^*$ and $q$ over the rationals in the test
$\overline M_{U'}(x)>q$. The mixture counts the probability of infinite
outputs beginning with $x$ on fair random binary input.

Identify a sourced construction of the witness for this alphabet, including
its simulation of machines that write symbols other than $0$ and $1$ and the
comparison of masses at $1^{n+1}0$ and $0^{n+1}1$ for $n\in\mathbb N$.

## Depends on

- [Solomonoff's prior and the measure mixture](solomonoff-s-prior-and-the-measure-mixture.md)
- [The arithmetical class $\Delta_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-delta.md)

## Proof depends on

- [A second-level arithmetical set that is not limit computable](pi02-separating-set.md)
- [Encoding membership by the masses of two binary cylinders](paired-cylinder-mass-gap.md)

## Sources

- J. Leike and M. Hutter, [*On the Computability of Solomonoff Induction and Knowledge-Seeking*](https://doi.org/10.1007/978-3-319-24486-0_24), ALT 2015, pp. 364–378. [arXiv:1507.04124v1](https://arxiv.org/abs/1507.04124v1), §2.2 (finite alphabets) and Theorem 4 with its three-branch reference machine.
