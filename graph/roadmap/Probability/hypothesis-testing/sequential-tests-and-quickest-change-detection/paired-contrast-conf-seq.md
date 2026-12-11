# Paired-contrast confidence sequence

For real observations $A_i, B_i$ indexed by
$i \ge 1$ (given as functions $\omega \mapsto A_i(\omega)$, $\omega \mapsto B_i(\omega)$), a
variance proxy $c \ge 0$, a tuning parameter $\lambda$, a level $\alpha$ and a time $n$, the set of
real numbers $\theta$ with

$$\left|\sum_{i=1}^{n} \bigl(A_i(\omega) - B_i(\omega)\bigr) - n \theta\right| \le
\frac{\lambda c n}{2} + \frac{\log(2/\alpha)}{\lambda}.$$

Here $\log$ is the real logarithm, with $\log x = \log |x|$ and $\log 0 = 0$, and division by
$0$ gives $0$.

This set stands for the confidence set at time $n$ of a confidence sequence for the mean
contrast: the set $\mathrm{CI}_t$ of Howard et al. and the always-valid confidence interval of
Johari, Pekelis and Walsh. It is built from the linear boundary of Howard et al., not from the
mixture likelihood ratios of Johari, Pekelis and Walsh.

## Sources

- S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric, nonasymptotic confidence sequences*, Ann. Statist. 49(2) (2021), 1055–1080, DOI 10.1214/20-AOS1991, https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf, Section 1, equation (1.1), p. 1055 (defines a $(1-\alpha)$-confidence sequence $(\mathrm{CI}_t)$ by $P(\forall t \ge 1 : \theta_t \in \mathrm{CI}_t) \ge 1 - \alpha$), and Section 2, Lemma 1, equation (2.5), p. 1061 (states the linear boundary); the source does not state this paired-contrast set.
- R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always valid inference: continuous monitoring of A/B tests*, Oper. Res. 70(3), 1806–1821, published online 10 August 2021, DOI 10.1287/opre.2021.2135; locators from the three-author preprint R. Johari, L. Pekelis and D. Walsh, arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read in its PDF http://arxiv.org/pdf/1512.04922v3.pdf, Definition 2, equation (6), p. 15 (defines always-valid confidence intervals by coverage at every stopping time), and, in its HTML rendering https://arxiv.org/html/1512.04922, which has no page numbers, Section 6.1 (thresholds a mixture likelihood ratio for observations arriving in pairs); the source does not state this set.
