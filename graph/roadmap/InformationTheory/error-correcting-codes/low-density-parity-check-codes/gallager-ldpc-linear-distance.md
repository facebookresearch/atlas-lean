# Gallager linear minimum distance of regular LDPC codes

For regular low-density parity-check ensembles with column weight at least three, almost every code has minimum distance growing linearly in the block length.

**Theorem (Gallager, 1963).** For integers $3 \le j < k$ and $n$ divisible by $k$, let $\mathcal{E}_n(j, k)$ be Gallager's ensemble of binary $(n, j, k)$ low-density parity-check codes: parity-check matrices consisting of $j$ submatrices, the first being a fixed matrix with one $1$ per column and $k$ consecutive $1$s per row, and the others independent uniformly random column permutations of it. Let

$$
B_{jk}(\lambda) = \limsup_{n \to \infty,\ k \mid n} \frac1n \ln E_{H \sim \mathcal{E}_n(j, k)}\bigl[\#\{x \in \ker H : \operatorname{wt}(x) = \lfloor \lambda n \rfloor\}\bigr], \qquad 0 < \lambda < 1,
$$

and let $\delta_{jk} = \sup\{\delta \in (0, 1/2] : B_{jk}(\lambda) < 0 \text{ for all } \lambda \in (0, \delta]\}$. Then $\delta_{jk} > 0$, and for every $0 < \delta < \delta_{jk}$,

$$
\lim_{n \to \infty,\ k \mid n} \Pr_{H \sim \mathcal{E}_n(j, k)}\bigl[d_{\min}(\ker H) \ge \delta n\bigr] = 1 .
$$

## Expansion

Compute the expected number of codewords of weight $w$: each of the $j$ layers independently imposes that a uniformly permuted weight-$w$ word meets every row of the layer in an even number of positions, and a generating-function (saddle-point) calculation gives the exponent $B_{jk}(w/n)$ in closed parametric form. For $j \ge 3$ the expected number of nonzero codewords of weight at most $\epsilon n$, for a small constant $\epsilon > 0$, tends to $0$ as a negative power of $n$, and $B_{jk} < 0$ on $[\epsilon, \delta]$ for $\delta < \delta_{jk}$ makes the remaining weights contribute exponentially little. Markov's inequality then shows that with probability tending to $1$ there is no nonzero codeword of weight below $\delta n$. For $j = 2$ the small-weight terms do not vanish, which is why $j \ge 3$ is required.

Key unstated prerequisites needed before this node is ready for formalization:

- Gallager's $(n, j, k)$ ensemble and the probability that a fixed word satisfies a random layer of checks.
- Saddle-point evaluation of the expected weight enumerator and the exponent $B_{jk}$.
- The first-moment (Markov) bound on the number of low-weight codewords.

## Depends on

- [Gallager's $(n, j, k)$ matrix with $n = mk$](gallager-matrix.md)
- [Regular low-density parity-check matrix](is-regular.md)

## Proof depends on

- [Gallager's $(n, j, k)$ matrix with $n = mk$](gallager-matrix.md)
- [Regular low-density parity-check matrix](is-regular.md)
- [Rate of a regular low-density parity-check code](one-sub-div-le-rate.md)
- [Gilbert–Varshamov bound](../bounds-on-code-size/exists-code-pow-le-card-mul-sum.md)

## Sources

- R. G. Gallager, *Low-Density Parity-Check Codes*, MIT Press (1963), [doi:10.7551/mitpress/4347.001.0001](https://doi.org/10.7551/mitpress/4347.001.0001) (Chapter 2, distance properties).
