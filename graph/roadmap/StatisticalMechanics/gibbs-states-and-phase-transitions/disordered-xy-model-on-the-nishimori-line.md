# The disordered XY model on the Nishimori line

Let $d \ge 1$ and let $\Lambda \subset \mathbb Z^d$ be a finite set. Write $E(\Lambda)$ for the set of oriented nearest-neighbour edges of $\Lambda$: the ordered pairs $(i, j)$ of points $i, j \in \Lambda$ at Euclidean distance $1$, so that each nearest-neighbour pair of $\Lambda$ gives two oriented edges, $(i, j)$ and $(j, i)$. A spin configuration assigns an angle $\theta(i) \in [0, 2\pi)$ to each $i \in \Lambda$.

**Disorder.** Fix $u > 0$. A quenched disorder is a random family $\omega = (\omega_{i,j})_{(i,j) \in E(\Lambda)}$ of real numbers such that

- $\omega_{i,j} = -\omega_{j,i}$ for every $(i, j) \in E(\Lambda)$;
- choosing one orientation of each nearest-neighbour pair, the variables $\omega_{i,j}$ so chosen are independent;
- for each $(i, j) \in E(\Lambda)$, the law of $\omega_{i,j}$ is supported on $[-\pi, \pi)$ with density

    $$
    \rho_u(w) = \frac{e^{u \cos w}}{Z_{\rho_u}}, \qquad Z_{\rho_u} = \int_{-\pi}^{\pi} e^{u \cos w}\, dw .
    $$

So $\omega$ has the product law, of $\rho_u$ over the nearest-neighbour pairs; write $\mathbb P^{XY}_u$ and $\mathbb E^{XY}_u$ for this law of $\omega$ and its expectation.

**Quenched Gibbs measure.** For a fixed disorder $\omega$ and an inverse temperature $\beta > 0$, the quenched Gibbs measure $\langle \cdot \rangle_{\omega, \beta, \Lambda}$ with free boundary conditions is the probability measure on $[0, 2\pi)^\Lambda$ with density proportional to

$$
\exp\Big(\frac{\beta}{2} \sum_{(i,j) \in E(\Lambda)} \cos\big(\theta(i) - \theta(j) + \omega_{i,j}\big)\Big)
$$

with respect to the product $\prod_{i \in \Lambda} d\theta(i)$ of Lebesgue measures; its partition function, the integral of this density, is $Z_{\omega, \beta, \Lambda}$.

**The Nishimori line** is the case $u = \beta$. Along it, the averaged quenched expectation of a function $F$ of the spins is $\mathbb E^{XY}_\beta \langle F \rangle_{\omega, \beta, \Lambda}$, the expectation over $\omega$ drawn from $\mathbb P^{XY}_\beta$ of its quenched expectation.

## Depends on

None beyond the definitions on this page.

## Proof depends on

This is a definition.

## Remarks

**The source's version.** Garban and Spencer state Definition 1.1 for "a finite box" $\Lambda \subset \mathbb Z^d$ and apply it to every finite $\Lambda \subset \mathbb Z^d$ in their Theorem 1.3. On the factor $\frac12$ in the weight they write: "Notice the factor $\frac12$ in the modified Gibbs weight which was not present in the classical XY model in (1.1). This is due to that fact that in this less symmetric case one needs to sum over oriented edges (equivalently one may also choose a prescribed direction for each edge and remove $\frac12$). Both definitions match when $u \to \infty$." (footnote 1, p. 3). They also note: "Notice that as $u \to \infty$, $\mathbb P^{XY}_u$ converges in law to the case of no disorder $\omega \equiv 0$." (p. 3). The source states (2) for any two edges; the law it denotes $\mathbb P^{XY}_u$, and its Lemma 2.1, are the product law.

## Sources

- C. Garban and T. Spencer, "Continuous symmetry breaking along the Nishimori line", *Journal of Mathematical Physics* 63(9) (2022), 093302, <https://doi.org/10.1063/5.0087024>, read in [arXiv:2109.01617v3](https://arxiv.org/abs/2109.01617v3) (March 27, 2023): §1.2.1, Definition 1.1, (1.3)–(1.5), Definition 1.2 and footnote 1, p. 3; §2, Lemma 2.1, p. 7.
