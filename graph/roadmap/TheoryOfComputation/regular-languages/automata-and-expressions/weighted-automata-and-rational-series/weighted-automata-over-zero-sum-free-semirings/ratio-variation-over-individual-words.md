# Ratio variation as a supremum over individual words

Let $s,s'$ be states of a labeled Markov chain over $\Sigma$. For the ratio variation function $r$, it is sufficient to consider the supremum over words $w\in\Sigma^*$ rather than events $E\subseteq\Sigma^*$:

$$
r(s,s')=\sup_{w\in\Sigma^*}\frac{f_s(w)}{f_{s'}(w)}.
$$

Here $f_s(w)$ is the weight of $w$ from $s$; the ratio uses $0/0=0$ and $x/0=\infty$ for $x>0$.

## Depends on

- [The ratio variation function of a labeled Markov chain](ratio-variation-of-trace-distributions.md)

## Proof depends on

- [Continuity from below for increasing families of sets](../../../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/tendsto-measure-i-union-at-top.md)

## Sources

- D. Chistikov, S. Kiefer, A. S. Murawski and D. Purser, [“The Big-O Problem”](https://arxiv.org/pdf/2007.07694v6), *Logical Methods in Computer Science* 18(1):40 (2022), Proposition 3.2, p. 40:6; zero-denominator conventions on p. 40:4.
