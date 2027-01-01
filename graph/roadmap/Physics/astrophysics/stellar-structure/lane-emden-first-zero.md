# Lane–Emden first zeros below index five and positivity at five

For a real index $0\le n\le5$, let $\theta_n$ be the unique [regular Lane–Emden solution](lane-emden-regular-centre.md) with central value $1$ and right derivative $0$ at the centre. Write $[0,\xi_1)$ for its maximal interval of positivity.

- If $0\le n<5$, then $0<\xi_1<\infty$. The continuous extension has its first zero at $\xi_1$, and its left derivative is the finite, strictly negative limit of $\theta_n'(\xi)$ as $\xi\uparrow\xi_1$. Thus the [surface constant](lane-emden-surface-slope.md) $\omega_n=-\xi_1^2\theta_n'(\xi_1^-)$ is positive. For $n=0$ the first zero is $\sqrt{6}$.
- If $n=5$, then $\xi_1=\infty$: the solution is positive at every finite radius.

## Depends on

- [Regular Lane–Emden solutions from the centre](lane-emden-regular-centre.md)
- [Monotonicity and surface slope](lane-emden-surface-slope.md): the finite-endpoint convention and $\omega_n$

## Proof depends on

- [Regular Lane–Emden solutions from the centre](lane-emden-regular-centre.md): existence, uniqueness and maximality
- [Monotonicity and surface slope](lane-emden-surface-slope.md): the flux identity and the finite-endpoint result
- [Euclidean Laplacian in terms of the radial profile](../../../Analysis/potential-theory/fundamental-solutions-of-the-laplacian/laplacian-in-terms-of-the-radial-profile.md) in dimension three
- [Subcritical Hénon–Lane–Emden nonexistence off the origin](../../../Analysis/partial-differential-equations/elliptic-equations/elliptic-rigidity-extrema-and-inverse-problems/subcritical-henon-lane-emden-nonexistence.md) for $0<n<5$

## Expansion

For $0<n<5$, an infinite positive interval would give $u(x)=v(x)=\theta_n(\|x\|)$ on $\mathbb R^3$. The radial reduction needs continuity at the origin and $C^2$ regularity only off it, where $-\Delta u=u^n$. With weights $A=B=0$ and exponents $p=q=n$, the strict inequality is $6/(n+1)>1$.

Neither endpoint uses that nonexistence theorem. At $n=0$ the flux equation reduces to $(\xi^2\theta_0')'=-\xi^2$. At $n=5$ the direct check is that $f(\xi)=(1+\xi^2/3)^{-1/2}$ is positive, has the two central data and satisfies $(\xi^2 f')'=-\xi^2 f^5$. Uniqueness and maximality identify the positive interval in each case, independently of the [closed-form solutions](lane-emden-exact-solutions.md).

The cubic case also has a separate route: [nonexistence of a globally positive pair](no-global-positive.md), [a nonpositive value](exists-nonpos.md) and [a first zero](exists-first-zero.md) for a global cubic solution continuous from the right and positive at the centre. The [unique regular index-three profile](exists-unique-index-three-profile.md) fixes the central normalisation.

## Related topics

For $0<n<5$, these are the constants in the [polytropic mass–radius relation](polytrope-mass-radius-relation.md): the radius is $R=\alpha\xi_1$ for length scale $\alpha>0$, and $\omega_n$ enters the mass. Numerical integration gives the surface data for [index $3/2$](../compact-stars/degenerate-star-mass-radius-relation.md) and [index $3$](../compact-stars/chandrasekhar-mass.md).

## Sources

The result is derived here for the normalisation above. The literature references are background, not verification of the index threshold.

- ATLAS, *Lane–Emden solutions have a first zero below index 5*, Theorem, parts 2–3, and Expansion, steps 3–4 (revision `5c9277465d97a360f70733c75b6c137c970388b6`).
- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University (September 2011), [chapters 1–4](https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf), §4.1 and Table 4.1 (not read; unverified).
- S. Chandrasekhar, *An Introduction to the Study of Stellar Structure*, University of Chicago Press (1939), Chapter IV (not read; unverified).
