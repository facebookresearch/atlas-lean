# Wasserstein stability of persistence diagrams

For tame Lipschitz functions on a triangulable compact metric space that implies bounded degree-$k$ total persistence, the $p$-Wasserstein distance between their persistence diagrams for $p > k$ is Hölder-continuous in the uniform norm $\|f - g\|_\infty$.

Let $(X, d)$ be a triangulable compact metric space, and say that $X$ *implies bounded degree-$k$ total persistence* ($k \ge 1$) if there exists a constant $C_X < +\infty$ such that every tame $1$-Lipschitz function $h \colon X \to \mathbb{R}$ satisfies $\operatorname{Pers}_k(h) = \sum_{(b, d) \in \mathrm{Dgm}(h)} (d - b)^k \le C_X$ (for example, by Cohen-Steiner–Edelsbrunner–Harer–Mileyko 2010, Bounded Total Persistence Lemma, if the minimal number of $r$-balls covering $X$ satisfies $N(r) \le C_0 r^{-m}$ for $m \ge 1$, then $X$ implies bounded degree-$k$ total persistence for every real $k > m$).

Let $f, g \colon X \to \mathbb{R}$ be tame Lipschitz functions with Lipschitz constants $\mathrm{Lip}(f), \mathrm{Lip}(g) \le L$ ($L > 0$) and persistence diagrams $\mathrm{Dgm}(f)$ and $\mathrm{Dgm}(g)$ in a fixed homological degree over a field $\mathbb{F}$. Then for every real exponent $p > k$ (with $p \ge 1$), the [$p$-Wasserstein distance](../persistence-modules-and-barcodes/wasserstein-dist.md) satisfies

$$W_p\bigl(\mathrm{Dgm}(f), \mathrm{Dgm}(g)\bigr) \le C^{1/p}\, \|f - g\|_\infty^{1 - k/p},$$

where $C = C_X \cdot \max(L, 1)^k$ depends only on $X$, $k$, and $L$, and is independent of $f$ and $g$. In particular, for $p > k$ the map $f \mapsto \mathrm{Dgm}(f)$ is Hölder-continuous with exponent $1 - k/p$ in the uniform norm.

## Depends on

- [Wasserstein distance between barcodes](../persistence-modules-and-barcodes/wasserstein-dist.md)
- [Sublevel-set persistence bottleneck stability](sublevel-set-bottleneck-stability.md)

## Proof depends on

- [Wasserstein distance between barcodes](../persistence-modules-and-barcodes/wasserstein-dist.md)
- [Sublevel-set persistence bottleneck stability](sublevel-set-bottleneck-stability.md)

## Sources

- D. Cohen-Steiner, H. Edelsbrunner, J. Harer, and Y. Mileyko, [Lipschitz functions have $L_p$-stable persistence](https://doi.org/10.1007/s10208-010-9060-6), *Foundations of Computational Mathematics* 10 (2010), 127–139, Bounded Total Persistence Lemma (p. 131) and Stability Theorem (p. 134).
