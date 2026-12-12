# Bounded odd polynomial approximation of 1/x

For $\varepsilon, \delta \in (0, 1/2]$ there is an odd real polynomial of degree $O(\frac{1}{\delta}\log\frac{1}{\varepsilon})$, bounded by $1$ on $[-1, 1]$, that $\varepsilon$-approximates $\frac{3}{4}\frac{\delta}{x}$ on $[-1, 1] \setminus [-\delta, \delta]$.

**Theorem.** (Gilyén–Su–Low–Wiebe 2019, full version arXiv:1806.01838v1, Corollary 69) Let $\varepsilon, \delta \in (0, \frac{1}{2}]$. Then there is an odd polynomial $P \in \mathbb{R}[x]$ of degree $O\bigl(\frac{1}{\delta}\log\frac{1}{\varepsilon}\bigr)$ with $|P(x)| \le 1$ for all $x \in [-1, 1]$ and

$$
\max_{x \in [-1, 1] \setminus [-\delta, \delta]} \left|P(x) - \frac{3}{4}\,\frac{\delta}{x}\right| \le \varepsilon.
$$

With $\delta = 1/\kappa$ the domain is $D_\kappa = [-1, -1/\kappa] \cup [1/\kappa, 1]$.

## Proof sketch

Childs, Kothari and Somma write $\frac{1}{x} = x\sum_{j=0}^{b-1}(1 - x^2)^j + \frac{(1 - x^2)^b}{x}$ and expand $(1 - x^2)^j$ in Chebyshev polynomials, which gives an odd polynomial approximating $1/x$ on $D_\kappa$ (their Lemmas 14 and 17); rescaling it and bounding it on $[-\delta, \delta]$ gives the bounded version.

## Depends on

- [Quantum singular value transformation (QSVT) theorem](quantum-singular-value-transformation-theorem.md)

## Proof depends on

- [Quantum singular value transformation (QSVT) theorem](quantum-singular-value-transformation-theorem.md)

## Sources

- A. Gilyén, Y. Su, G. H. Low and N. Wiebe, *Quantum singular value transformation and beyond: exponential improvements for quantum matrix arithmetics*, Proc. 51st Annual ACM STOC (2019), 193–204 (full version arXiv:1806.01838v1, Corollary 69). <https://doi.org/10.1145/3313276.3316366>
- A. M. Childs, R. Kothari and R. D. Somma, *Quantum algorithm for systems of linear equations with exponentially improved dependence on precision*, SIAM J. Comput. 46 (2017), 1920–1950, Lemmas 14 and 17. <https://doi.org/10.1137/16M1087072>
