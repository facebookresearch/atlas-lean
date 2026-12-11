# The ratio variation function of a labeled Markov chain

Let $s,s'$ be states of a labeled Markov chain over $\Sigma$. For each state $q$, the word weights $f_q(w)$ extend to a measure on the power set of $\Sigma^*$ by $f_q(E)=\sum_{w\in E}f_q(w)$. This is a subdistribution: $\sum_{w\in\Sigma^*}f_q(w)\le 1$.

The *(asymmetric) ratio variation function* is

$$
r(s,s')=\sup_{E\subseteq\Sigma^*}\frac{f_s(E)}{f_{s'}(E)},
$$

with $0/0=0$ and $x/0=\infty$ for $x>0$.

## Depends on

- [Labeled Markov chains on finite words](labeled-markov-chain-on-finite-words.md)
- [Measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)

## Sources

- D. Chistikov, S. Kiefer, A. S. Murawski and D. Purser, [“The Big-O Problem”](https://arxiv.org/pdf/2007.07694v6), *Logical Methods in Computer Science* 18(1):40 (2022), §1, pp. 40:3–40:4, the paragraph following Definition 2.4, p. 40:5, and §3.1, p. 40:6.
