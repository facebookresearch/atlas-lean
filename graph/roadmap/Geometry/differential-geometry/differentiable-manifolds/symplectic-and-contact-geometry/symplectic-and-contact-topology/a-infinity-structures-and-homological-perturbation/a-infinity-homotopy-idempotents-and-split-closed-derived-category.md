# Homotopy idempotents and the split-closed derived category $D^\pi(\mathcal A)$

Adjoining direct summands for homotopy idempotents to $\operatorname{Tw}(\mathcal A)$ constructs the idempotent-complete $A_\infty$-category $\Pi\operatorname{Tw}(\mathcal A)$ and the split-closed derived triangulated category $D^\pi(\mathcal A) = H^0(\Pi\operatorname{Tw}(\mathcal A))$.

Let $\mathcal A$ be a cohomologically unital $A_\infty$-category over a field $\mathbb K$.

1. **Homotopy idempotents:** An **abstract homotopy idempotent** on an object $X \in \operatorname{Ob}(\mathcal A)$ is a sequence $p = (p^1, p^2, \dots)$ with $p^d \in \hom_{\mathcal A}^{1-d}(X, X)$ ($d \ge 1$) defining a non-unital $A_\infty$-functor $\mathbb K e \to \mathcal A$ from the $1$-dimensional idempotent algebra $\mathbb K e$ ($e^2 = e$, $de = 0$). Explicitly, $\mu^1(p^1) = 0$ and $\mu^2(p^1, p^1) = p^1 - \mu^1(p^2)$, so $[p^1] \in H^0(\hom_{\mathcal A}(X, X))$ is an idempotent in $H^0(\mathcal A)$, and every cohomological idempotent in $H^0(\mathcal A)$ lifts to a homotopy idempotent.

2. **Idempotent completion $\Pi(\mathcal A)$:** The **$A_\infty$ idempotent completion** (Karoubi envelope) $\Pi(\mathcal A)$ is defined as the full dg-subcategory of $\operatorname{mod}(\mathcal A)$ consisting of all right $A_\infty$-modules that are direct summands in $H^0(\operatorname{mod}(\mathcal A))$ of representable Yoneda modules $\mathcal Y_X^r$ ($X \in \operatorname{Ob}(\mathcal A)$); equivalently, objects may be presented as pairs $(X, p)$ of an object $X$ and a homotopy idempotent $p$ on $X$.

3. **Split-closed derived category $D^\pi(\mathcal A)$:** Applying idempotent completion to twisted complexes gives the pre-triangulated, split-closed $A_\infty$-category $\Pi\operatorname{Tw}(\mathcal A)$ and the **split-closed derived category**

$$
D^\pi(\mathcal A) = H^0\bigl(\Pi\operatorname{Tw}(\mathcal A)\bigr).
$$

By the Balmer–Schlichting theorem, $D^\pi(\mathcal A)$ carries a unique triangulated structure for which the canonical embedding $D(\mathcal A) \hookrightarrow D^\pi(\mathcal A)$ is an exact functor realizing the classical Karoubi idempotent completion of the triangulated category $D(\mathcal A)$.

## Depends on

- [Twisted complexes over an $A_\infty$-category](a-infinity-twisted-complexes.md)
- [The $A_\infty$-Yoneda embedding and strictification](a-infinity-yoneda-embedding.md)

## Proof depends on

- [Twisted complexes over an $A_\infty$-category](a-infinity-twisted-complexes.md)
- [The $A_\infty$-Yoneda embedding and strictification](a-infinity-yoneda-embedding.md)

## Sources

- P. Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, European Mathematical Society, 2008, §4a–4c (Abstract idempotents, $\Pi\mathcal A$, and $D^\pi(\mathcal A)$), [doi:10.4171/063](https://doi.org/10.4171/063).
- P. Balmer and M. Schlichting, *Idempotent completion of triangulated categories*, J. Algebra 236 (2001), 819–834, Theorem 1.5, [doi:10.1006/jabr.2000.8529](https://doi.org/10.1006/jabr.2000.8529).
