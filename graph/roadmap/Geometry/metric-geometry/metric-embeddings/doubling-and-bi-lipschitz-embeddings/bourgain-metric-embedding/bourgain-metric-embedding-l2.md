# Bourgain's $O(\log n)$-distortion metric embedding into $\ell_2$

Every $n$-point metric space ($n \ge 2$) embeds into Euclidean space $\ell_2^m$ with bi-Lipschitz distortion at most $C \log n$ for an absolute constant $C > 0$.

There exists an absolute constant $C > 0$ such that for every integer $n \ge 2$ and every $n$-point metric space $(X, d)$, there exist a finite dimension $m \ge 1$ and a map $\Phi : X \to \ell_2^m$ satisfying

$$\frac{1}{C \log n} d(x, y) \le \|\Phi(x) - \Phi(y)\|_2 \le d(x, y) \qquad \text{for all } x, y \in X.$$

Moreover, composing $\Phi$ with the Johnson–Lindenstrauss lemma reduces the target dimension to $m = O(\log n)$ while increasing the distortion by at most a constant factor.

The proof evaluates Bourgain's dyadic Fréchet embedding across scales $k = 1, \dots, \lfloor \log_2 n \rfloor$: for any pair $x \neq y$, defining radii $r_k$ so that closed balls of radius $r_k$ around $x$ and $y$ both contain at least $2^k$ points, at each scale where $r_k < d(x, y)/2$ the random subset $S$ hits one ball while missing the open ball of radius $r_{k+1}$ around the other with constant probability, yielding $\mathbb{E}|d(x, S) - d(y, S)| \gtrsim r_{k+1} - r_k$; summing over scales and applying Cauchy–Schwarz gives the lower bound $\Omega(d(x, y) / \log n)$.

## Depends on

None.

## Proof depends on

- [Fréchet random-subset coordinate embedding](frechet-random-subset-embedding.md)
- [Johnson–Lindenstrauss lemma](../../johnson-lindenstrauss.md)

## Sources

- J. Bourgain, *On Lipschitz embedding of finite metric spaces in Hilbert space*, Israel J. Math. 52(1–2) (1985), 46–52, [DOI: 10.1007/bf02776078](https://doi.org/10.1007/bf02776078).
- N. Linial, E. London, and Y. Rabinovich, *The geometry of graphs and some of its algorithmic applications*, Combinatorica 15(2) (1995), 215–245, §3, [DOI: 10.1007/bf01200757](https://doi.org/10.1007/bf01200757).
- J. Matoušek, *Lectures on Discrete Geometry*, Springer GTM 212 (2002), Ch. 15, §15.7, [DOI: 10.1007/978-1-4613-0039-7](https://doi.org/10.1007/978-1-4613-0039-7).
