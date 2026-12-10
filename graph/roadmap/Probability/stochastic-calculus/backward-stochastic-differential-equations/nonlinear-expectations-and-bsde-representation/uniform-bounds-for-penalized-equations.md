# Uniform bounds for penalized equations

In the setting of [penalized equations stay below a supermartingale and increase](penalized-equations-stay-below-a-supermartingale-and-increase.md), let $(g^{(n)}, z^{(n)})$ be the pair that [represents the $\mathcal{E}$-martingale](f-expectation-martingales-solve-dominated-backward-equations.md) $y^{(n)}(t) + A^{(n)}(t)$, where $A^{(n)}(t) = n \int_0^t (Y_s - y^{(n)}(s)) \, ds$, so that $|g^{(n)}| \le \mu |z^{(n)}|$ and

$$
y^{(n)}(t) = Y_T + \int_t^T \big[ g^{(n)}(s) + n \big( Y_s - y^{(n)}(s) \big) \big] \, ds - \int_t^T z^{(n)}(s) \, dB_s .
$$

**Theorem.** There is a constant $C$, independent of $n$, with $E[\sup_{t \le T} |y^{(n)}(t)|^2] \le C$, $E \int_0^T |z^{(n)}(s)|^2 \, ds \le C$ and $E[(A^{(n)}_T)^2] \le C$.

*Proof sketch (from the source).* The first bound follows from $y^{(1)} \le y^{(n)} \le Y$. The equation gives $E[(A^{(n)}_T)^2] \le C_1 + C_2 E \int_0^T |z^{(n)}|^2$. Itô's formula for $|y^{(n)}|^2$, the bound $|g^{(n)}| \le \mu |z^{(n)}|$ and $2ab \le \varepsilon a^2 + b^2 / \varepsilon$ with $\varepsilon = 4 C_2$ bound $E \int_0^T |z^{(n)}|^2$ by a constant independent of $n$, and then $E[(A^{(n)}_T)^2]$.

## Depends on

- [Penalized equations stay below a supermartingale and increase](penalized-equations-stay-below-a-supermartingale-and-increase.md): the penalized solutions and their monotonicity.
- [F-expectation martingales solve dominated backward equations](f-expectation-martingales-solve-dominated-backward-equations.md): the pairs $(g^{(n)}, z^{(n)})$.

## Proof depends on

- [Itô's formula for Itô processes with locally integrable coefficients](../../it-s-formula/ito-formula-for-ito-processes-time-dependent-loc.md): the expansion of $|y^{(n)}|^2$.

## Sources

- F. Coquet, Y. Hu, J. Mémin and S. Peng, “Filtration-consistent nonlinear expectations and related g-expectations”, *Probability Theory and Related Fields* 123 (2002), 1–27, <https://doi.org/10.1007/s004400100172>; publisher-hosted version of record (Springer): Section 6, proof of Theorem 6.3, (6.7)–(6.12) and Lemma 6.3.
