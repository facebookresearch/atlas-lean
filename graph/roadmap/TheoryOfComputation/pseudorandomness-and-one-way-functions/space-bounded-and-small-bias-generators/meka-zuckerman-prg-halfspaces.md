# Meka–Zuckerman: pseudorandom generators for polynomial threshold functions

Meka and Zuckerman constructed pseudorandom generators fooling halfspaces with seed length logarithmic in n plus the square of the logarithm of the inverse error, and generators for polynomial threshold functions of fixed degree.

**Theorem (Meka–Zuckerman, 2013).** Let $\mathrm{sign}(t) = 1$ for $t \ge 0$ and $-1$ for $t < 0$. A generator $G : \{0,1\}^{\ell} \to \{-1,1\}^n$ $\varepsilon$-fools a class of functions $h : \{-1,1\}^n \to \{-1,1\}$ if $|\Pr[h(G(U_\ell)) = 1] - \Pr[h(U) = 1]| \le \varepsilon$ for all $h$ in the class, $U$ uniform on $\{-1,1\}^n$.

1. (Halfspaces) For every constant $c > 0$ there is an explicit generator that $\varepsilon$-fools all halfspaces $h(x) = \mathrm{sign}(\langle w, x \rangle - \theta)$, $w \in \mathbb{R}^n$, $\theta \in \mathbb{R}$, for every $\varepsilon \ge n^{-c}$, with seed length $\ell = O(\log n + \log^2(1/\varepsilon))$.
2. (Polynomial threshold functions) For every $d \ge 1$ and $0 < \varepsilon < 1$ there is an explicit generator that $\varepsilon$-fools all functions $\mathrm{sign}(p(x))$ with $p$ a real polynomial of degree at most $d$, with seed length $2^{O(d)} \log n / \varepsilon^{8d + 3}$.

## Expansion

Hash the coordinates into $t = \mathrm{poly}(1/\varepsilon)$ buckets with a pairwise independent hash function and fill each bucket with an independent $k$-wise independent string, $k = O(\log(1/\varepsilon))$ for halfspaces; the bucket seeds are supplied by a generator for space-bounded computation (Nisan's or the Impagliazzo–Nisan–Wigderson generator), which is where the restriction $\varepsilon \ge n^{-c}$ keeps the seed $O(\log n + \log^2(1/\varepsilon))$. For regular halfspaces (no large weights), the bucket sums are close to Gaussian by a Berry–Esseen type argument using bounded independence; general halfspaces are decomposed at the critical index into a few heavy coordinates and a regular remainder. For polynomial threshold functions, bounded independence fools regular polynomials via an invariance principle and anti-concentration (Carbery–Wright), with the larger seed.

Key unstated prerequisites needed before this node is ready for formalization:

- Bounded independence, pairwise independent hashing and generators for space-bounded computation.
- Berry–Esseen bounds, the critical-index decomposition of halfspaces, and anti-concentration for low-degree polynomials.
- The invariance principle for low-degree polynomials of low influence.

## Depends on

- [Small-bias distribution and generator](small-bias-distributions.md)

## Proof depends on

- [Small-bias distribution and generator](small-bias-distributions.md)

## Sources

- R. Meka and D. Zuckerman, "Pseudorandom generators for polynomial threshold functions", SIAM Journal on Computing 42(3) (2013), 1275–1301, [doi:10.1137/100811623](https://doi.org/10.1137/100811623) (Theorems 1.2 and 1.3).
