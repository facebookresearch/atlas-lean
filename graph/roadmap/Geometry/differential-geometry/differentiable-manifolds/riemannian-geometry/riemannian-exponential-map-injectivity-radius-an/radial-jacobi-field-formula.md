# The Jacobi field from varying initial velocity

Let $M$ be a smooth finite-dimensional Riemannian manifold without boundary, let $p\in M$, and write $E=\exp_p$. Fix $v,w\in T_pM$ and a real number $T>0$ such that $Tv$ belongs to the domain of $E$. Along the geodesic $\gamma(s)=E(sv)$ for $0\le s\le T$, let $J_w$ be the unique Jacobi field with $J_w(0)=0$ and $D_sJ_w(0)=w$, where $D_s$ is covariant differentiation along $\gamma$ for the Levi-Civita connection. Then for every $s\in[0,T]$,

$$
J_w(s)=dE_{sv}(sw).
$$

Here the tangent space of the vector space $T_pM$ at $sv$ is identified with $T_pM$ by translation.

## Depends on

- [Is Riemannian Exp](is-riemannian-exp.md)
- [Jacobi fields along a geodesic](../covariant-derivatives-along-curves-jacobi-fields/is-jacobi-field.md)

## Proof depends on

- [Apply zero](apply-zero.md)
- [Geodesic velocity curves](../geodesic-flow/is-geodesic-velocity-curve.md)

## Sources

- Frédéric Paulin, Groupes et géométries, M2 course notes, Université Paris-Saclay and Institut Polytechnique de Paris, 2026–27 version, Proposition 2.53, pp. 221–222, https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf
