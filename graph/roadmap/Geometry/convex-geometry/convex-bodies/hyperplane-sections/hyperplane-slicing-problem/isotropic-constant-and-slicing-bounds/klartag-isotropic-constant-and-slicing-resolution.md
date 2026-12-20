# Klartag's isomorphic perturbation and $n^{1/4}$ isotropic-constant bound

Klartag showed that every convex body $K \subset \mathbb{R}^n$ lies within geometric distance $1 + \varepsilon$ of a convex body $T$ with $L_T \le C / \sqrt{\varepsilon}$, removing the logarithm from Bourgain's bound to give $L_n \le C' n^{1/4}$.

There exist absolute constants $C, C' > 0$ such that for every dimension $n \ge 1$, every convex body $K \subset \mathbb{R}^n$, and every real $\varepsilon \in (0, 1)$, there exists a convex body $T \subset \mathbb{R}^n$ at geometric distance at most $1 + \varepsilon$ from $K$ (meaning $T \subseteq K + x \subseteq (1 + \varepsilon) T$ for some $x \in \mathbb{R}^n$ after translation of $T$ to contain $0$) whose isotropic constant satisfies

$$L_T \le \frac{C}{\sqrt{\varepsilon}}.$$

As a consequence (Klartag 2006, §1 and §5), combining this isomorphic perturbation theorem with volume-ratio and covering estimates removes the logarithmic factor from Bourgain's estimate and yields the dimension-$n$ bound

$$L_n = \sup_{K \subset \mathbb{R}^n} L_K \le C' n^{1/4}.$$

## Depends on

- [Convex bodies in $\mathbb{R}^n$](../is-convex-body.md)
- [Isotropic constant of a convex body](../../../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/body-isotropic-constant.md)
- [Supremum of isotropic constants in a fixed dimension](../../../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/dimension-body-supremum.md)

## Proof depends on

- [Isotropic position of a convex body](isotropic-position-convex-body.md)
- [Milman–Pajor equivalence between hyperplane slicing and the isotropic constant](milman-pajor-slicing-isotropic-equivalence.md)
- [Isotropic constant of a convex body](../../../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/body-isotropic-constant.md)

## Expansion

Decompose Klartag's isomorphic perturbation theorem and $n^{1/4}$ corollary into: (1) construction of a logarithmic-Laplace / Legendre-transform body $T$ approximating $K$ within geometric distance $1 + \varepsilon$, (2) proof that $L_T \le C / \sqrt{\varepsilon}$ via $M$-ellipsoid and Santaló-type volume estimates, and (3) Klartag's $\psi_2$ / volume-ratio reduction (Klartag 2006, §5) combining the perturbation theorem with covering-number bounds to eliminate the logarithm and deduce $L_n \le C' n^{1/4}$.

## Remarks

The full slicing problem $L_n \le C$ (for a universal constant $C > 0$ independent of $n$) was subsequently resolved affirmatively by Klartag and Lehec (2025), recorded at [Hyperplane slicing theorem](../conjecture-holds.md).

## Sources

- B. Klartag, *On convex perturbations with a bounded isotropic constant*, Geom. Funct. Anal. 16(6) (2006), 1274–1290, [DOI: 10.1007/s00039-006-0588-1](https://doi.org/10.1007/s00039-006-0588-1).
- B. Klartag and J. Lehec, *Affirmative resolution of Bourgain's slicing problem using Guan's bound*, Geom. Funct. Anal. 35(4) (2025), 1147–1168, [DOI: 10.1007/s00039-025-00718-w](https://doi.org/10.1007/s00039-025-00718-w).
