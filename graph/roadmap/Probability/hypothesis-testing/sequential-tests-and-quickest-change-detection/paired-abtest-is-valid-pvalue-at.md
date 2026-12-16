# Always-valid p-value for the paired A/B test

Let $(\mathcal F_n)_{n \in \mathbb N}$ be a
filtration on a standard Borel space with a probability measure $P$, and let real random
variables $A_n, B_n$ be strongly $\mathcal F_n$-measurable. Suppose the null hypothesis that for
every $i$ the contrast $A_{i+1} - B_{i+1}$ is conditionally sub-Gaussian given $\mathcal F_i$
with variance proxy $c \ge 0$: $e^{s (A_{i+1} - B_{i+1})}$ is integrable and
$\mathbb E[e^{s (A_{i+1} - B_{i+1})} \mid \mathcal F_i] \le e^{c s^2 / 2}$ almost
surely, for every real $s$. Fix a real $\lambda$, let $E_n$ be the two-sided
paired-contrast e-process

$$E_n = \cosh\left(\lambda \sum_{i=1}^{n} (A_i - B_i)\right) \exp\left(-\frac{c \lambda^2 n}{2}
\right),$$

and let $T$ be any function from the sample space to $\mathbb N$, measurable or not and not
necessarily a stopping time. Then $p = 1 / \max(E_T, 1)$ is a valid p-value: for every
$s \in [0, 1]$, $P(p \le s) \le s$, where the probability of a set that is not measurable is
Mathlib's outer measure.
The time $T$ takes finite values only; a time that may be infinite is not covered by this
statement.

## Sources

- R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always valid inference: continuous monitoring of A/B tests*, Oper. Res. 70(3), 1806–1821, published online 10 August 2021, DOI 10.1287/opre.2021.2135; locators from the three-author preprint R. Johari, L. Pekelis and D. Walsh, arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read in its PDF http://arxiv.org/pdf/1512.04922v3.pdf, Definition 1, equation (3), p. 13 (defines always-valid p-values by $P_{\theta_0}(p_T \le s) \le s$ for every $s \in [0, 1]$ and every possibly infinite stopping time $T$), and, in its HTML rendering https://arxiv.org/html/1512.04922, which has no page numbers, Section 6.1 (two-stream always-valid p-values for observations arriving in pairs, for normal data with known common variance, and approximately always valid for Bernoulli data); the source does not state this sub-Gaussian paired-contrast p-value.
