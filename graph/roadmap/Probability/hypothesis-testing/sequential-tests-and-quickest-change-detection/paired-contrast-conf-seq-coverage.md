# Anytime-valid coverage of the paired-contrast confidence sequence

Let
$(\mathcal F_n)_{n \in \mathbb N}$ be a filtration on a standard Borel space with a probability
measure $P$. Two variants are observed in pairs: real random variables $A_0, A_1, \dots$ and
$B_0, B_1, \dots$, each $A_n$ and $B_n$ strongly $\mathcal F_n$-measurable, where round $i + 1$
gives $A_{i+1}$ and $B_{i+1}$. Let $\Delta$ be a real number (the difference of means of the two
variants in the source) such that for every $i$ the centred contrast
$A_{i+1} - B_{i+1} - \Delta$ is conditionally sub-Gaussian given $\mathcal F_i$ with variance
proxy $c \ge 0$: $e^{s (A_{i+1} - B_{i+1} - \Delta)}$ is integrable and
$\mathbb E[e^{s (A_{i+1} - B_{i+1} - \Delta)} \mid \mathcal F_i] \le e^{c s^2 / 2}$
almost surely, for every real $s$. Let $\lambda > 0$ and $\alpha > 0$. Then, with
probability at least $1 - \alpha$, $\Delta$ lies in the paired-contrast confidence set at every
time $n \in \mathbb N$ simultaneously, the set of $\theta$ with

$$\left|\sum_{i=1}^{n} (A_i - B_i) - n \theta\right| \le \frac{\lambda c n}{2} +
\frac{\log(2/\alpha)}{\lambda}.$$

The variables $A_0$ and $B_0$ play no role beyond their measurability.

## Sources

- R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always valid inference: continuous monitoring of A/B tests*, Oper. Res. 70(3), 1806–1821, published online 10 August 2021, DOI 10.1287/opre.2021.2135; locators from the three-author preprint R. Johari, L. Pekelis and D. Walsh, arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read in its PDF http://arxiv.org/pdf/1512.04922v3.pdf, Definition 2, equation (6), p. 15 (defines always-valid confidence intervals by coverage at every stopping time), and, in its HTML rendering https://arxiv.org/html/1512.04922, which has no page numbers, Section 6.1 (two-stream always-valid p-values for observations arriving in pairs, for normal data with known common variance, and approximately always valid for Bernoulli data); the source does not state this sub-Gaussian paired-contrast confidence sequence.
- S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric, nonasymptotic confidence sequences*, Ann. Statist. 49(2) (2021), 1055–1080, DOI 10.1214/20-AOS1991, https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf, Section 2, Lemma 1, equation (2.5), p. 1061 (states the one-sided linear boundary for sub-$\psi$ processes, and in Section 2 that upper and lower bounds combine by a union bound into a two-sided one, p. 1059); the source does not state this two-sided confidence sequence for paired contrasts.
