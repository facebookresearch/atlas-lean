# Maynard's Proposition 4.1: asymptotics of $S_1$ and $S_2$ for multidimensional sieve weights

If the primes have level of distribution $\theta \in (0, 1)$, then for every admissible $k$-tuple and smooth compactly supported profile $F$ on Maynard's simplex, the multidimensional sieve sums $S_1$ and $S_2$ satisfy, provided $I_k(F) \neq 0$ and $J_k^{(m)}(F) \neq 0$ for each $m$, the asymptotics $\frac{\varphi(W)^k}{W^{k+1}} N (\log R)^k I_k(F)$ and $\frac{\varphi(W)^k}{W^{k+1}} \frac{N}{\log N} (\log R)^{k+1} \sum_{m=1}^k J_k^{(m)}(F)$.

Let $\mathcal{H} = \{h_1, \dots, h_k\}$ be an admissible $k$-tuple of $k \ge 2$ distinct integers, and suppose the primes have level of distribution $\theta \in (0, 1)$ (in particular, every $\theta < \tfrac{1}{2}$ holds unconditionally by the Bombieri–Vinogradov theorem). Fix $\delta \in (0, \theta / 2)$, set $R := N^{\theta / 2 - \delta}$, let $W = \prod_{p \le D_0} p$ with $D_0 = \log\log\log N$, and let $w_n$ be the Maynard–Tao multidimensional sieve weights attached to a smooth profile $F$ supported on Maynard's simplex $\mathcal{R}_k$. Define

$$
S_1 := \sum_{\substack{N \le n < 2N \\ n \equiv v_0 \pmod W}} w_n,
\qquad
S_2 := \sum_{\substack{N \le n < 2N \\ n \equiv v_0 \pmod W}} \left(\sum_{m=1}^{k} \mathbf{1}_{\mathbb{P}}(n + h_m)\right) w_n.
$$

Then, provided $I_k(F) \neq 0$ and $J_k^{(m)}(F) \neq 0$ for each $1 \le m \le k$, as $N \to \infty$,

$$
S_1 = \bigl(1 + o(1)\bigr) \frac{\varphi(W)^k}{W^{k+1}}\, N (\log R)^k I_k(F),
$$

$$
S_2 = \bigl(1 + o(1)\bigr) \frac{\varphi(W)^k}{W^{k+1}}\, \frac{N}{\log N} (\log R)^{k+1} \sum_{m=1}^{k} J_k^{(m)}(F),
$$

where $I_k(F)$ and $J_k^{(m)}(F)$ are Maynard's integral functionals. Combining these asymptotics with Maynard's Proposition 4.2 and $M_k > \log k - 2\log\log k - 2$ proves the Maynard–Tao bounded prime-gaps theorem for arbitrary $m \ge 1$.

## Depends on

- [Maynard–Tao multidimensional Selberg sieve weights](maynard-tao-multidimensional-sieve-weights.md)
- [Maynard's functional $I_k$](../gpy-maynard-sieve/maynard-i.md)
- [Maynard's functional $J_k^{(m)}$](../gpy-maynard-sieve/maynard-j.md)
- [Elliott–Halberstam estimate at level $\theta$](../../prime-gaps-short-intervals/bounded-gaps-between-primes/elliott-halberstam-at.md)

## Proof depends on

- [Maynard–Tao multidimensional Selberg sieve weights](maynard-tao-multidimensional-sieve-weights.md)
- [Bombieri–Vinogradov theorem](../../primes-in-progressions/bombieri-vinogradov-theorem/bombieri-vinogradov.md)
- [Siegel–Walfisz theorem for Chebyshev's function in residue classes](../../primes-in-progressions/siegel-walfisz-theorem/siegel-walfisz.md)
- [Maynard's Proposition 4.2, reduction to the asymptotics of Proposition 4.1](../gpy-maynard-sieve/infinite-lt-prime-shift-count-of-lt-mayn.md)

## Expansion

Break the proof into: (1) expanding $S_1 = \sum_{d, e} \lambda_d \lambda_e \sum_{n \equiv v_0 \pmod W,\, [d_i, e_i] \mid (n + h_i)} 1$ via the Chinese remainder theorem (using $\gcd(d_i, e_j) = 1$ for $i \ne j$ ensured by the $W$-trick), diagonalizing the resulting quadratic form via the Selberg change of variables $y_{r_1, \dots, r_k} = \mu(\prod r_i) \prod \varphi(r_i) \sum_{r_i \mid d_i} \lambda_d / \prod d_i$ (Maynard Lemma 5.1); (2) evaluating the diagonal sum $\sum_{r_1, \dots, r_k} \frac{\mu(\prod r_i)^2}{\prod \varphi(r_i)} F\bigl(\frac{\log r_1}{\log R}, \dots, \frac{\log r_k}{\log R}\bigr)^2$ by partial summation and Mertens' estimates to obtain $I_k(F)(\log R)^k$ (Maynard Lemma 5.2); (3) expanding $S_2^{(m)}$ for each fixed $1 \le m \le k$ by fixing $n + h_m$ prime (which forces $d_m = e_m = 1$) and applying the level-of-distribution hypothesis (any $\theta < \tfrac{1}{2}$ via Bombieri–Vinogradov) to bound the congruence error sum over $q = W \prod_{i \ne m} [d_i, e_i] \ll R^2 W \le N^{\theta - \delta}$; and (4) diagonalizing the $(k - 1)$-variable main term via $y^{(m)}_{r_1, \dots, \hat{r}_m, \dots, r_k}$ to recover $J_k^{(m)}(F) (\log R)^{k+1}$ (Maynard Lemmas 5.3 and 6.1–6.3).

## Sources

- J. Maynard, *Small gaps between primes*, [Ann. of Math. (2) 181 (2015), no. 1, 383–413](https://doi.org/10.4007/annals.2015.181.1.7), Proposition 4.1 and Sections 5–6, pp. 390–400.
