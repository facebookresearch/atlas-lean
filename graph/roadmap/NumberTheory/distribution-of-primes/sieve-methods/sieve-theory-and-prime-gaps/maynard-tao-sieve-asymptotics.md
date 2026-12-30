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
- [Congruence counts in Maynard's sieve](maynard-sieve-congruence-count.md)
- [The diagonal estimate for Maynard's unweighted sieve sum](maynard-unweighted-sieve-diagonal.md)
- [Prime progression decomposition for one Maynard shift](maynard-prime-progression-decomposition.md)
- [Averaging the Selberg transform over one Maynard coordinate](maynard-prime-transform-comparison.md)

## Expansion

1. The congruence-count and unweighted diagonal pages give the two reductions of Lemma 5.1. A cross-coordinate common prime makes the congruences inconsistent: it would divide a fixed shift difference and hence lie in $W$, contrary to the coefficient support.
2. For the smooth choice of $y$, evaluate the unweighted diagonal sum over squarefree coordinate products coprime to $W$. The remaining steps are removing the pairwise coprimality restrictions with the error in (6.5) and iterating the one-variable summation estimate of Lemma 6.1, using Mertens estimates, to recover $(\varphi(W)/W)^k(\log R)^k I_k(F)$ as in Lemma 6.2.
3. The prime progression decomposition accounts for $d_m=e_m=1$ and gives the discrepancy sum over $q=W\prod_{i\ne m}\operatorname{lcm}(d_i,e_i)<WR^2\le N^{\theta-\delta}$ for large $N$. The remaining bound on that weighted sum uses the coefficient estimate (5.9), the multiplicity of pairs at a fixed modulus, Cauchy–Schwarz, and the level-of-distribution hypothesis in (5.19)–(5.20). Bombieri–Vinogradov supplies the hypothesis for $\theta<1/2$.
4. The prime-transform comparison gives the arithmetic average in Lemma 5.3. The remaining steps are diagonalizing the progression main term with the $g$-kernel, bounding its off-diagonal terms, and replacing $X_N$ by $N/\log N$ in Lemma 5.2. For the smooth profile, evaluate the average as a coordinate integral, remove the remaining pairwise coprimality restrictions, and apply Lemma 6.1 in the other $k-1$ coordinates to recover the $J_k^{(m)}(F)$ main term with its $(\log R)^{k+1}$ factor in Lemma 6.3.

## Sources

- J. Maynard, *Small gaps between primes*, [Ann. of Math. (2) 181 (2015), no. 1, 383–413](https://doi.org/10.4007/annals.2015.181.1.7), Proposition 4.1 and Sections 5–6, pp. 390–400.
