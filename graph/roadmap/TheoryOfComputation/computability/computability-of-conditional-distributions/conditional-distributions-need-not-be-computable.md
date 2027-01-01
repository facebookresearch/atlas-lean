# Conditional distributions of computable random variables need not be computable

Let $\Omega=\{0,1\}^{\mathbb N}$ carry its Borel $\sigma$-algebra and the fair-coin product measure $\Pr$, where $\mathbb N=\{0,1,\ldots\}$. Give $[0,1]$ the Euclidean metric and the rational ideal points. Write $\mathcal M_1([0,1])$ for the Borel probability measures on $[0,1]$, with the weak topology and its Prokhorov computable presentation.

**Theorem (Ackerman, Freer and Roy).** There exist $\Pr$-almost computable random variables $\mathsf W,\mathsf Y:\Omega\to[0,1]$ such that a conditional distribution map of $\mathsf Y$ given $\mathsf W$ is continuous on a measurable set of full $\Pr_{\mathsf W}$-measure, but no version of the map is computable on any measurable set of full $\Pr_{\mathsf W}$-measure. Here $\Pr_{\mathsf W}$ is the law of $\mathsf W$. A conditional distribution map is a Borel map $K:[0,1]\to\mathcal M_1([0,1])$ satisfying, for every pair of Borel sets $A,B\subseteq[0,1]$,

$$
\int_A K(x)(B)\,\Pr_{\mathsf W}(dx)=\Pr(\mathsf W\in A,\ \mathsf Y\in B).
$$

Continuity on the stated set means continuity of the restriction in the subspace topology. Computability on such a set requires one algorithm that transforms any name of any point in the set into a name of the corresponding probability measure. The joint law of $(\mathsf W,\mathsf Y)$ is computable, since the pair is almost computable.

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Regular conditional distribution (kernel form)](../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Almost computability on Polish spaces](almost-computability-on-polish-spaces.md)

## Proof depends on

- [The halting-time mixture](halting-time-mixture.md)
- [The halting-time posterior is almost continuous](halting-time-posterior-almost-continuous.md)
- [Halting-time posterior atom probabilities are not semicomputable on large sets](halting-time-posterior-not-semicomputable.md)

## Proof sketch

Use the halting-time mixture's observations $\mathsf X_j$, indexed by $j\in\mathbb N\cup\{\infty\}$, with densities $p_j$ relative to Lebesgue measure on $[0,1]$. Let $h(n)$ be the halting time of machine $n$ on input $0$, or $\infty$ if it never halts. Sample a uniform $\mathsf Y$ independently of the randomness used for the observations. For $n\in\mathbb N$, put $I_n=(2^{-n-1},2^{-n})$ and $q_n=2^{-n-1}$. Set $\mathsf M=n$ when $\mathsf Y\in I_n$, and set $\mathsf M=0$ off their union, a null set. Then $\mathsf M$ is almost computable by finding the interval containing $\mathsf Y$. Set $\mathsf W=\mathsf X_{h(\mathsf M)}$. Bounded simulation computes each finite binary prefix of $\mathsf W$ almost surely, just as for the halting-time mixture.

Write $g_q(x)=\sum_{n\ge0}q_np_{h(n)}(x)$ for the density of $\Pr_{\mathsf W}$, and let $L_n$ be the uniform law on $I_n$. Bayes' rule gives the version $K(x)=\sum_{n\ge0}m_n(x)L_n$, where $m_n(x)=q_np_{h(n)}(x)/g_q(x)$. The likelihoods are bounded between $2/3$ and $4/3$ and are continuous on the nondyadic points of $[0,1]$. The geometric tail bound gives uniform convergence of the denominator and of the sums against bounded continuous test functions. Thus $K$ is continuous on the nondyadic points, a conull set.

For noncomputability, the prior of the auxiliary variable $\mathsf N$ in the halting-time mixture has masses $\pi_n=4\cdot5^{-n-1}$, not $q_n$. Recover its posterior atom probabilities by changing the weights:

$$
\Pr[\mathsf N=k\mid\mathsf X=x]
=\frac{(\pi_k/q_k)m_k(x)}{\sum_{n\ge0}(\pi_n/q_n)m_n(x)}.
$$

If a version of $K$ were computable on a conull set, restrict that set to where it agrees with the displayed version. The mass $m_n(x)=K(x)(I_n)$ is then computable uniformly in $n$: the open interval and the open complement of its closure give lower bounds for the mass and for its complement, since $K(x)$ gives the endpoints zero mass. The denominator is positive, and the sum over $n>r$ is at most $\frac85(\frac25)^{r+1}$ for every $r\in\mathbb N$. The formula would therefore compute the posterior atom probabilities on that set. Both observation laws have densities bounded below by $2/3$ and above by $4/3$, so the set is also conull for $\Pr_{\mathsf X}$. This contradicts the nonsemicomputability of the auxiliary posterior.

## Sources

- N. L. Ackerman, C. E. Freer, and D. M. Roy, “On the Computability of Conditional Probability,” *Journal of the ACM* 66(3), Article 23 (2019), <https://doi.org/10.1145/3321699>. In arXiv v4, <https://arxiv.org/html/1005.3014v4#S7>: Theorem 7.6 and its proof; Lemma 3.11 for Bayes' rule, Proposition 2.18 for computability of the joint law, and Definition 4.3 and Lemma 4.7 for computability of probability kernels and their open-set masses.
