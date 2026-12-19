# Two-sided paired-contrast e-process

For real observations $A_i, B_i$ ($i \ge 1$), a
variance proxy $c \ge 0$, a real tuning parameter $\lambda$ and a time $n$,

$$E_n(\omega) = \cosh\left(\lambda \sum_{i=1}^{n} \bigl(A_i(\omega) - B_i(\omega)\bigr)\right)
\exp\left(-\frac{c \lambda^2 n}{2}\right).$$

This process stands for the evidence process of an always-valid paired test in the sense of
Johari, Pekelis and Walsh; it is not their mixture likelihood ratio.

## Sources

- R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always valid inference: continuous monitoring of A/B tests*, Oper. Res. 70(3), 1806–1821, published online 10 August 2021, DOI 10.1287/opre.2021.2135; locators from the three-author preprint R. Johari, L. Pekelis and D. Walsh, arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read in its PDF http://arxiv.org/pdf/1512.04922v3.pdf, Definition 1, equation (3), p. 13 (defines always-valid p-values), and, in its HTML rendering https://arxiv.org/html/1512.04922, which has no page numbers, Section 6.1 (thresholds a mixture likelihood ratio for observations arriving in pairs); the source does not state this process.
