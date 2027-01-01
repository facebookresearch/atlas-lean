# The halting-time posterior is almost continuous

Let $(\mathsf X,\mathsf N)$ be the halting-time mixture, with $\mathsf X\in[0,1]$ and $\mathsf N\in\mathbb N=\{0,1,\ldots\}$. Let $\mu=\Pr_{\mathsf X}$ be the law of $\mathsf X$. Give $\mathbb N$ the discrete topology and its Borel probability measures the weak topology. The conditional distribution map of $\mathsf N$ given $\mathsf X$ has a version continuous on the set of nondyadic points of $[0,1]$. This is a measurable set of full $\mu$-measure, with the subspace topology. A point is dyadic if it is of the form $m/2^j$ for integers $m$ and $j\ge0$.

## Depends on

- [Regular conditional distribution (kernel form)](../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [The halting-time mixture](halting-time-mixture.md)

## Proof depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof sketch

Let $p_{h(n)}$ be the mixture's likelihood density at index $n$ and $\pi_n=\Pr(\mathsf N=n)$. The marginal observation density is $g(x)=\sum_{n\ge0}\pi_np_{h(n)}(x)$. For every $x\in[0,1]$, Bayes' rule gives the posterior version with atom masses

$$
K(x)(\{n\})=\frac{\pi_np_{h(n)}(x)}{g(x)}\qquad(n\in\mathbb N).
$$

All likelihoods lie between $2/3$ and $4/3$, so the denominator is positive everywhere and the marginal law is absolutely continuous with respect to Lebesgue measure. In particular the countable set of dyadic points is null. Every likelihood is continuous when restricted to the nondyadic points. The bound $\sum_{n>r}\pi_np_{h(n)}(x)\le(4/3)5^{-r-1}$ for each $r\in\mathbb N$ gives uniform convergence, also for the numerator sum against any bounded test function on $\mathbb N$. This proves weak continuity of $K$ on the stated set.

## Sources

- N. L. Ackerman, C. E. Freer, and D. M. Roy, “On the Computability of Conditional Probability,” *Journal of the ACM* 66(3), Article 23 (2019), <https://doi.org/10.1145/3321699>. In arXiv v4, <https://arxiv.org/html/1005.3014v4#S7>: Lemma 7.3 and equations (54)–(56); Lemma 3.11 and Proposition 3.12 for Bayes' rule and continuity under bounded positive likelihoods.
