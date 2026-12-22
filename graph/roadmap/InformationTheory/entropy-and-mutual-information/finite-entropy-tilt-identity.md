# Normalizing a nonnegative tilt identifies its entropy and separates conditional costs

On a finite probability space with weights $w_i$, let $m=\sum_i w_i g_i>0$ and tilt the
law to $t_i=w_i g_i/m$. The unnormalized entropy is $m\sum_i t_i\log(t_i/w_i)$.
More generally, on a two-stage finite law it splits into the entropy of the conditional
means and the average of the conditional entropies. All three terms are nonnegative;
zero probability atoms contribute zero and need not be removed.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Exercise 10.22(b–c), pp. 319–320, which asks for entropy positivity, constancy at equality, homogeneity and a relative-entropy identity for a cube density. The normalized finite-law identity and its additive split under a finite partition are proved here, including zero masses.
