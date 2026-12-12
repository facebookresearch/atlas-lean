# A binary universal machine whose measure mixture is not limit computable

There exists a universal monotone machine $U'$ with binary output for which
the strict lower cut of the measure mixture is not in $\Delta^0_2$:

$$
\{(x,q)\in\{0,1\}^*\times\mathbb Q:\overline M_{U'}(x)>q\}\notin\Delta^0_2.
$$

Here $x$ ranges over finite binary words, including the empty word, and
$\overline M_{U'}(x)$ is the probability that $U'$ on fair random input bits
produces an **infinite** output beginning with $x$. The words and rationals
in the cut are effectively encoded. The machine is existentially quantified:
the theorem does not assert this lower bound for every reference machine.

## Proof idea

Leike and Hutter choose a set $A\in\Pi^0_2\setminus\Delta^0_2$.
For their machine, the mixture masses at $1^{n+1}0$ and $0^{n+1}1$ agree
when $n\notin A$ and differ by $2^{-n-2}$ when $n\in A$. A limit
computation of the two masses would therefore make membership in $A$ limit
computable, contrary to the choice of $A$.

## Depends on

- [Solomonoff's prior and the measure mixture](solomonoff-s-prior-and-the-measure-mixture.md)
- [The arithmetical class $\Delta_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-delta.md)

## Proof depends on

- [A second-level arithmetical set that is not limit computable](pi02-separating-set.md)
- [Encoding membership by the masses of two binary cylinders](paired-cylinder-mass-gap.md)
- [Post's theorem: $\Delta_{n+1}$ sets and the jump](../../degrees-and-hierarchies/post-jump.md) (at $n=1$, a $\Delta^0_2$ cut is decidable with the halting oracle).

## Sources

- J. Leike and M. Hutter, [*On the Computability of Solomonoff Induction and Knowledge-Seeking*](https://doi.org/10.1007/978-3-319-24486-0_24), ALT 2015, pp. 364–378. [arXiv:1507.04124v1](https://arxiv.org/abs/1507.04124v1), Definition 1, §3 Eq. (4), and Theorem 4 with its binary machine and mass-gap argument.
