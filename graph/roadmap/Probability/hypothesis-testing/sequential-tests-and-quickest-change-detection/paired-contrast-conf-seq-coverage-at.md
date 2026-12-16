# Paired-contrast coverage at an arbitrary random time

Let $(\mathcal F_n)_{n \in \mathbb N}$
be a filtration on a standard Borel space with a probability measure $P$, and let real random
variables $A_n, B_n$ be strongly $\mathcal F_n$-measurable. Let $\Delta$ be a real number such
that for every $i$ the centred contrast $A_{i+1} - B_{i+1} - \Delta$ is conditionally
sub-Gaussian given $\mathcal F_i$ with variance proxy $c \ge 0$:
$e^{s (A_{i+1} - B_{i+1} - \Delta)}$ is integrable and
$\mathbb E[e^{s (A_{i+1} - B_{i+1} - \Delta)} \mid \mathcal F_i] \le e^{c s^2 / 2}$
almost surely, for every real $s$. Let $\lambda > 0$ and $\alpha > 0$. Then for every function
$T$ from the sample space to $\mathbb N$, measurable or not and not necessarily a stopping time,
$\Delta$ lies in the paired-contrast confidence set at time $T$ with probability at least
$1 - \alpha$; for a set that is not measurable, its probability is Mathlib's outer measure.
The time $T$ takes finite values only; a time that may be infinite is not covered by this
statement.

## Sources

- R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always valid inference: continuous monitoring of A/B tests*, Oper. Res. 70(3), 1806–1821, published online 10 August 2021, DOI 10.1287/opre.2021.2135; locators from the three-author preprint R. Johari, L. Pekelis and D. Walsh, arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read in its PDF http://arxiv.org/pdf/1512.04922v3.pdf, Definition 2, equation (6), p. 15 (defines always-valid confidence intervals by coverage at every stopping time); the source does not state the sub-Gaussian paired-contrast case.
