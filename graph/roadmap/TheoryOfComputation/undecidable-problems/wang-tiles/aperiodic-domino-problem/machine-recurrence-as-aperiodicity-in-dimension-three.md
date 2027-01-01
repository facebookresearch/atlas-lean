# Machine recurrence as aperiodicity of a three-dimensional sofic subshift

There is an algorithm that, given a nondeterministic Turing machine $\mathcal{M}$ and a state $q_0$, computes a
[sofic subshift](subshifts-and-the-aperiodic-domino-problem.md) $Y \subseteq \Sigma^{\mathbb{Z}^3}$, given by a subshift
of finite type and a letter-to-letter map, such that:

1. every period $p$ of every configuration of $Y$, that is, every $p \in \mathbb{Z}^3$ with $\sigma^p(y) = y$ for some
   $y \in Y$, has first coordinate $0$;
2. $Y$ contains an aperiodic configuration if and only if $\mathcal{M}$ has an infinite run on the empty input that visits
   $q_0$ infinitely often.

## Expansion

A good expansion adds pages for the two effective subshifts of dimension two from which $Y$ is built. In each of them the
columns are arranged by the 2-adic valuation of their distance to a possibly missing centre, the columns of valuation $i$
carry the symbol number $i$ of a sequence determined by a run, and they are periodic with smallest period $2^i$ if this
symbol records a visit of $q_0$.

## Depends on

- [Subshifts of finite type, sofic and effective subshifts](subshifts-and-the-aperiodic-domino-problem.md)

## Proof depends on

- [Lifts of effective subshifts to one more dimension are sofic](lifts-of-effective-subshifts-are-sofic.md)

## Sources

- The result is derived here. A reduction of the same problem to three-dimensional sofic subshifts is in A. Callard and
  B. Hellouin de Menibus, "The Aperiodic Domino Problem in Higher Dimension", *39th International Symposium on Theoretical
  Aspects of Computer Science (STACS 2022)*, Leibniz International Proceedings in Informatics 219, 2022, Article 19,
  doi:[10.4230/LIPIcs.STACS.2022.19](https://doi.org/10.4230/LIPIcs.STACS.2022.19), Section 3, Theorem 11, in the
  numbering of arXiv:2202.07377v1 (not read; unverified).
