# Talagrand's positivity principle for spin-glass overlaps

Whenever a weakly exchangeable positive-semidefinite overlap array $(R_{\ell,\ell'})$ satisfies the Ghirlanda–Guerra identities, its off-diagonal overlaps are almost surely nonnegative: $\mathbb{P}(R_{1,2} \ge 0) = 1$.

Let $R = (R_{\ell, \ell'})_{\ell, \ell' \ge 1}$ be a weakly exchangeable infinite random symmetric positive-semidefinite array taking values in $[-1, 1]$ with $R_{\ell, \ell} = 1$ almost surely. Assume that $R$ satisfies the *Ghirlanda–Guerra identities*: for every integer $n \ge 2$, every bounded measurable function $f : [-1, 1]^{n \times n} \to \mathbb{R}$, and every integer $p \ge 1$,

$$
\mathbb{E}\bigl[f(R^n)\, R_{1, n + 1}^p\bigr] = \frac{1}{n}\, \mathbb{E}\bigl[f(R^n)\bigr]\, \mathbb{E}\bigl[R_{1, 2}^p\bigr] + \frac{1}{n} \sum_{\ell = 2}^{n} \mathbb{E}\bigl[f(R^n)\, R_{1, \ell}^p\bigr],
$$

where $R^n = (R_{\ell, \ell'})_{1 \le \ell, \ell' \le n}$.

**Theorem (Talagrand's Positivity Principle; Talagrand, 2011, Vol. II, §12.3; Panchenko, 2013, Theorem 2.16).** Any weakly exchangeable positive-semidefinite array $R$ satisfying the Ghirlanda–Guerra identities has nonnegative off-diagonal entries almost surely:

$$
\mathbb{P}\bigl(R_{1, 2} \ge 0\bigr) = 1.
$$

Consequently, for any mixed $p$-spin model perturbed by a vanishing generic perturbation (so that every subsequential overlap limit obeys the Ghirlanda–Guerra identities), negative overlaps have asymptotically vanishing probability under the averaged Gibbs measure, restricting the support of the Parisi overlap distribution $\mu$ to $[0, 1]$.

## Depends on

- [Dovbysh–Sudakov representation of weakly exchangeable overlap arrays](dovbysh-sudakov-overlap-representation.md): Dovbysh–Sudakov Hilbert-space representation of weakly exchangeable positive-semidefinite arrays

## Proof depends on

- [Dovbysh–Sudakov representation of weakly exchangeable overlap arrays](dovbysh-sudakov-overlap-representation.md): expressing $R_{\ell,\ell'} = \langle \sigma^\ell, \sigma^{\ell'}\rangle$ to contradict negative inner products across large conditionally independent clusters

## Expansion

Break into: (1) showing from the Ghirlanda–Guerra identities that if $\mathbb{P}(R_{1,2} < -\varepsilon) > 0$, then with positive probability an arbitrarily large finite clique of $k$ replicas satisfies $R_{\ell, \ell'} < -\varepsilon$ for all $1 \le \ell < \ell' \le k$; (2) elementary Hilbert-space Gram-matrix contradiction: $0 \le \|\sum_{\ell=1}^k \sigma^\ell\|^2 = \sum_\ell R_{\ell,\ell} + 2\sum_{\ell<\ell'} R_{\ell,\ell'} < k - k(k-1)\varepsilon < 0$ as soon as $k > 1 + 1/\varepsilon$; (3) alternative finite-$N$ perturbation proof via Talagrand's Gaussian concentration of the perturbed free energy.

## Sources

- M. Talagrand, *Mean Field Models for Spin Glasses, Volume II: Advanced Replica-Symmetry and Low Temperature*, Ergebnisse der Mathematik 55, Springer, 2011, §12.3, Theorem 12.3.1, [doi:10.1007/978-3-642-22253-5](https://doi.org/10.1007/978-3-642-22253-5).
- D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer Monographs in Mathematics, Springer, 2013, Chapter 2, Theorem 2.16, [doi:10.1007/978-1-4614-6289-7](https://doi.org/10.1007/978-1-4614-6289-7).
