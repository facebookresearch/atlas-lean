# Linear functions close to Boolean are close to dictatorships

Fix $0 < p < 1$. Let $f : \mathcal{P}([n]) \to \mathbb{R}$ be [linear](p-biased-low-degree-truncation-degree-and-linearity.md), $f = \widehat{f}(\emptyset) + \sum_i \widehat{f}(\{i\}) \chi_{\{i\}}$, and let $\varepsilon = \| |f| - 1 \|_2^2$, the squared distance of $f$ from the nearest Boolean function, and suppose $\varepsilon > 0$. If $i_0$ is an index with $|\widehat{f}(\{i_0\})|$ maximal, then

$$\bigl\| f - \bigl(\widehat{f}(\emptyset) + \widehat{f}(\{i_0\}) \chi_{\{i_0\}}\bigr) \bigr\|_2^2 < (1 + o(1))\, \varepsilon,$$

where $o(1)$ tends to $0$ as $\varepsilon \to 0$ for fixed $p$.

## Depends on

- [Low-degree truncation, degree and linearity under the $p$-biased measure](p-biased-low-degree-truncation-degree-and-linearity.md)

## Proof depends on

- [Azuma's inequality](../../../../Probability/concentration-inequalities/azuma-s-inequality/azuma-inequality.md): a related bound sufficient here, with denominator $2\sum_i c_i^2$ for increment bounds $c_i$, rather than the stronger constant in Theorem 15.5 of the source.

## Sources

- G. Kindler, *Property Testing, PCP, and Juntas*, Ph.D. thesis, Tel Aviv University, 2002, Part III, <https://www.cs.huji.ac.il/w~gkindler/Homepage%20of%20Guy%20Kindler_files/thesis%20homepage.pdf>: Theorem 15.1 and its proof (Chapter 15), through Claim 15.3, Lemma 15.4 and Azuma's inequality (Theorem 15.5); the source states the bound with "$<$", which needs $\varepsilon > 0$.
