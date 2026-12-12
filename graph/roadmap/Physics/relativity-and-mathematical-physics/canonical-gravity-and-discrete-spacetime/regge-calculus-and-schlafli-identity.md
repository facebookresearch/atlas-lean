# Regge calculus and the Schläfli identity

**Theorem (Schläfli; Regge 1961).** On a closed piecewise-flat simplicial manifold with hinge volumes $A_h$ and deficit angles $\varepsilon_h$, Schläfli's identity $\sum_h A_h\, d\varepsilon_h = 0$ holds, so the Regge action $S_R = \sum_h A_h\varepsilon_h$ is stationary in the edge lengths exactly when $\sum_h (\partial A_h/\partial \ell_e)\, \varepsilon_h = 0$ for every edge $e$.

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

Regge calculus is a discretization of the Einstein–Hilbert action, introduced by Regge, in which curvature is concentrated on the hinges; Cheeger, Müller and Schrader proved that, for suitable sequences of triangulations of a smooth Riemannian manifold, the curvature measures of the piecewise-flat approximations, built from the $A_h$ and $\varepsilon_h$, converge in the sense of measures to the corresponding smooth curvature measures, the scalar curvature included. Regge calculus is a computational and mathematical model; as a candidate fundamental discreteness of spacetime it is not an established physical theory. For $n = 2$ the hinges are vertices, $A_h = 1$, and $S_R = 2\pi\chi$ by the discrete Gauss–Bonnet theorem.

## Sources

- T. Regge, "General relativity without coordinates", *Il Nuovo Cimento* 19 (1961), 558–571. https://doi.org/10.1007/BF02733251
- J. Milnor, "The Schläfli differential equality", in *Collected Papers, Volume 1: Geometry*, Publish or Perish, 1994.
- J. Cheeger, W. Müller and R. Schrader, "On the curvature of piecewise flat spaces", *Communications in Mathematical Physics* 92 (1984), 405–454. https://doi.org/10.1007/BF01210729
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §33.1 (theories where geometry has discrete elements).
