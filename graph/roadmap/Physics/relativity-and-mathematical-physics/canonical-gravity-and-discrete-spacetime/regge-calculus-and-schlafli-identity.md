# Regge calculus and the Schläfli identity

**Theorem (Penrose, §33.1 (not read; unverified)).** Penrose (§33.1) states that on a closed piecewise-flat simplicial manifold with hinge volumes $A_h$ and deficit angles $\varepsilon_h$, Schläfli's identity $\sum_h A_h\,d\varepsilon_h = 0$ makes $S_R = \sum_h A_h\varepsilon_h$ stationary iff $\sum_h (\partial A_h/\partial \ell_e)\,\varepsilon_h = 0$.

Setting. Let $n \ge 3$ and let $\mathcal T$ be a finite simplicial complex whose underlying space is a closed (compact, boundaryless) $n$-manifold. An **edge-length assignment** is a function $\ell : \{\text{edges of } \mathcal T\} \to (0, \infty)$ such that every $n$-simplex $\sigma$ of $\mathcal T$ is isometric to a nondegenerate Euclidean simplex with those edge lengths (all Cayley–Menger determinants of $\sigma$ and of its faces have the sign of a nondegenerate simplex); these assignments form an open set $\mathcal L \subseteq (0, \infty)^{E}$, and each $\ell \in \mathcal L$ makes $\mathcal T$ a **piecewise-flat (Regge) manifold**. A **hinge** is an $(n-2)$-simplex $h$; $A_h(\ell)$ is its $(n-2)$-dimensional Euclidean volume. For an $n$-simplex $\sigma \supset h$, $\theta_{h, \sigma}(\ell) \in (0, \pi)$ is the interior dihedral angle of $\sigma$ at $h$, the angle between the two facets of $\sigma$ containing $h$. The **deficit angle** at $h$ is

$$
\varepsilon_h = 2\pi - \sum_{\sigma \supset h} \theta_{h, \sigma} ,
$$

the sum running over the $n$-simplices containing $h$, and the **Regge action** is $S_R(\ell) = \sum_h A_h(\ell)\, \varepsilon_h(\ell)$. All these functions are real-analytic on $\mathcal L$.

1. (Schläfli identity for one simplex.) For a smooth one-parameter family of nondegenerate Euclidean $n$-simplices,

    $$
    \sum_{h \subset \sigma} A_h\, \frac{d\theta_{h, \sigma}}{ds} = 0 ,
    $$

    the sum running over the $\binom{n+1}{2}$ codimension-two faces $h$ of $\sigma$.
2. (Schläfli identity for a Regge manifold.) Summing part 1 over the $n$-simplices of $\mathcal T$ gives, on $\mathcal L$,

    $$
    \sum_h A_h\, d\varepsilon_h = 0 .
    $$

3. (Regge equations.) Consequently $dS_R = \sum_h \varepsilon_h\, dA_h$, so $\ell \in \mathcal L$ is a critical point of $S_R$ if and only if for every edge $e$

    $$
    \sum_h \frac{\partial A_h}{\partial \ell_e}\, \varepsilon_h = 0 ,
    $$

    where only hinges containing $e$ contribute. For $n = 4$ one has $\partial A_h/\partial \ell_e = \frac12 \ell_e \cot\theta_{e,h}$, with $\theta_{e,h}$ the angle of the triangle $h$ opposite to $e$.
4. (Flat case.) The deficit angles all vanish if and only if the piecewise-flat metric is locally Euclidean near the relative interior of every hinge; such $\ell$ solve the Regge equations.

## Depends on

None.

## Proof depends on

None.

## Remarks

Regge calculus is a discretization of the Einstein–Hilbert action concentrating curvature on hinges (Penrose, §33.1 (not read; unverified)); as a candidate fundamental discreteness of spacetime it is not an established physical theory.

## Sources

- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §33.1 (not read; unverified).
