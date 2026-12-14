# Birkhoff's ergodic theorem holds at Martin-Löf random points

For a computable ergodic measure-preserving map of Cantor space with a computable measure, and a lower semicomputable function, the ergodic averages converge to the integral at every Martin-Löf random point.

**Theorem (Bienvenu, Day, Hoyrup, Mezhirov and Shen, 2012; Franklin, Greenberg, Miller and Ng, 2012).** Let $\mu$ be a computable probability measure on Cantor space $\Omega = 2^{\mathbb{N}}$ (the map $\sigma \mapsto \mu([\sigma])$ on finite strings is computable). A point $x \in \Omega$ is *Martin-Löf random for $\mu$* if $x \notin \bigcap_m [W_m]$ for every sequence $(W_m)$ of sets of strings, uniformly c.e. in $m$, with $\mu([W_m]) \le 2^{-m}$. Let $T \colon \Omega \to \Omega$ be a partial computable map whose domain has $\mu$-measure $1$, which preserves $\mu$ and is ergodic for $\mu$. Let $f \colon \Omega \to [0, +\infty]$ be lower semicomputable, that is, $\{(x, q) \in \Omega \times \mathbb{Q} : q \lt f(x)\}$ is effectively open (uniformly in $q$). Then every Martin-Löf random $x$ lies in the domain of every iterate $T^k$, and

$$
\lim_{n \to \infty} \frac{1}{n} \sum_{k=0}^{n-1} f\bigl(T^k x\bigr) = \int_{\Omega} f \, d\mu ,
$$

where the integral may be $+\infty$, in which case the averages tend to $+\infty$. The source states that the same holds on computable probability spaces for $\mu$-layerwise computable $T$ and $\mu$-layerwise lower semicomputable $f$. For the special case of indicator functions of effectively closed (or effectively open) sets the result was obtained independently by Franklin, Greenberg, Miller and Ng.

## Expansion

The proof does not use an effective version of the usual proof of Birkhoff's theorem; it uses the classical theorem as a black box together with a generalization of Kučera's theorem.

*Step 1 (Kučera's theorem for ergodic maps).* If $A \subseteq \Omega$ is effectively open with $\mu(A) \lt 1$, then the set $A^{\ast}$ of points all of whose iterates $T^k x$ ($k \ge 0$) lie in $A$ is effectively $\mu$-null, so no Martin-Löf random point belongs to it. Fix rationals $r', r$ with $\mu(A) \lt r' \lt r \lt 1$ (a non-uniform choice). For a cylinder $I$, $\mu(I \cap \bigcap_{i \le n} T^{-i}A)$ is at most the average over $i \le n$ of $\mu(I \cap T^{-i}A)$, which by invariance equals the inner product of $\chi_{T^{-n}A}$ with $a_n = \frac{1}{n+1}\sum_{i \le n} \chi_{T^{-i}I}$. By von Neumann's mean ergodic theorem (this is where ergodicity enters) $a_n \to \mu(I)$ in $L^2(\mu)$, so by the Cauchy–Schwarz inequality the inner product is at most $\mu(A)\mu(I) + \|a_n - \mu(I)\|_2$. Each $T^{-i}I$ is effectively open with the computable measure $\mu(I)$, so it can be approximated from inside by finite unions of cylinders to any precision; hence $\|a_n - \mu(I)\|_2$ is computable, and one effectively finds $n$ with $\|a_n - \mu(I)\|_2 \le (r - r')\mu(I)$, which gives $\mu(I \cap \bigcap_{i \le n} T^{-i}A) \le r\,\mu(I)$. (An almost everywhere defined computable map is handled by extending it to finite and infinite sequences, so that the preimages remain effectively open.) Covering $A^{\ast} \cap I$ in this way inside each cylinder of a disjoint decomposition of the current cover and iterating shrinks the cover's measure by the factor $r$ at each round, giving a Martin-Löf test.

*Step 2 (upper bound).* Assume $\int f\,d\mu \lt \infty$ and let $f_n = \frac{1}{n}\sum_{k \lt n} f \circ T^k$. For a rational $r \gt \int f\,d\mu$ the sets $G_N = \{x : \exists n \ge N\ f_n(x) \gt r\}$ are effectively open, uniformly in $N$, because each $f_n$ is lower semicomputable. They decrease, and by the classical Birkhoff theorem $f_n \to \int f\,d\mu \lt r$ almost everywhere, so $\mu(\bigcap_N G_N) = 0$ and some $G_N$ has measure less than $1$. By Step 1 a random $x$ has an iterate $T^k x \notin G_N$, so $\limsup_n f_n(T^k x) \le r$; a finite shift of the orbit does not change the $\limsup$, hence $\limsup_n f_n(x) \le r$, and letting $r \downarrow \int f\,d\mu$ gives the upper bound.

*Step 3 (lower bound).* If $g \le f$ is a basic function (a finite nonnegative rational combination of indicators of cylinders), then $\liminf_n f_n(x) \ge \liminf_n g_n(x)$, and for $g$ the averages converge to $\int g\,d\mu$ at random $x$: indicators of cylinders and of their complements are indicators of effectively open sets, so Step 2 applied to them bounds the averages from above and from below. Since $\int g\,d\mu$ can be made arbitrarily close to $\int f\,d\mu$ (including the case $\int f\,d\mu = +\infty$), $\liminf_n f_n(x) \ge \int f\,d\mu$. Membership of random points in the domains of the iterates holds because the complement of the domain of a partial computable map with full-measure domain is a union of effectively closed null sets, each of which is effectively null for computable $\mu$.

Key unstated prerequisites needed before this node is ready for formalization:

- Computable probability measures on Cantor space and Martin-Löf randomness with respect to a computable measure (not only the fair-coin measure).
- Lower semicomputable functions and effectively open sets; lower semicomputability of $f_n$ uniformly in $n$ for computable $T$.
- Birkhoff's pointwise ergodic theorem, and von Neumann's mean ergodic theorem ($L^2$ convergence of averages to the integral for ergodic maps).
- Generalized Kučera theorem (Step 1): for computable ergodic $T$ and effectively open $A$ with $\mu(A) \lt 1$, the set of points whose whole forward orbit lies in $A$ is effectively null.

## Depends on

- [Birkhoff's pointwise ergodic theorem](../../../Dynamics/ergodic-theory/birkhoff-ergodic-theorem/tendsto-birkhoff-average-cond-exp-ae.md)

## Proof depends on

- [Birkhoff's pointwise ergodic theorem](../../../Dynamics/ergodic-theory/birkhoff-ergodic-theorem/tendsto-birkhoff-average-cond-exp-ae.md)

## Sources

- L. Bienvenu, A. R. Day, M. Hoyrup, I. Mezhirov and A. Shen, "A constructive version of Birkhoff's ergodic theorem for Martin-Löf random points", *Information and Computation* 210 (2012), 21–30, [https://doi.org/10.1016/j.ic.2011.10.006](https://doi.org/10.1016/j.ic.2011.10.006) (Section 3: the generalized Kučera theorem for computable ergodic maps, the effective ergodic theorem for effectively open sets and for lower semicomputable functions, and the extension to computable probability spaces).
- J. N. Y. Franklin, N. Greenberg, J. S. Miller and K. M. Ng, "Martin-Löf random points satisfy Birkhoff's ergodic theorem for effectively closed sets", *Proceedings of the American Mathematical Society* 140 (2012), 3623–3628, [https://doi.org/10.1090/S0002-9939-2012-11179-7](https://doi.org/10.1090/S0002-9939-2012-11179-7) (main theorem: the case of indicator functions of effectively closed sets).
