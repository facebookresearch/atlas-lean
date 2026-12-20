# Uniqueness of proper pointed length space limits

Let $(X_i,p_i)$ be a sequence of pointed proper length metric spaces. Suppose it converges in the pointed Gromov–Hausdorff sense both to $(Y,q)$ and to $(Z,r)$, also proper length metric spaces. Here proper means that closed bounded balls are compact. Then there is a bijective isometry $F:Y\to Z$ with $F(q)=r$.

## Depends on

- [Pointed Gromov–Hausdorff convergence](../../pointed-gromov-hausdorff-convergence/pointed-ghconverges.md)
- [Length space](../../geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/is-length-space.md)

## Proof depends on

- [Metric Hopf–Rinow (Cohn–Vossen) theorem](../../pointed-gromov-hausdorff-convergence/gromov-hausdorff-theory/metric-hopf-rinow-cohn-vossen.md)

## Expansion

For each $R>0$, convert one-sided approximations on an open ball of radius $R+1$ to pointed approximations in both directions on the closed balls of radius $R$. Bound the effect of trimming excess radius along minimizing segments, both on distortion and on coverage of the boundary. The closed-ball uniqueness result requires this conversion. Obtain compatible limits of the ball isometries on a countable dense set and check surjectivity.

## Sources

The uniqueness result for one-sided maps on open balls is derived here. Jansen proves uniqueness for closed balls, not the conversion from open balls.

- D. Jansen, [*Notes on pointed Gromov–Hausdorff convergence*](https://arxiv.org/pdf/1703.09595v1), 28 March 2017, Definition 1.3 and Propositions 1.4–1.5, pp. 3–5 (approximation maps), Definition 2.1, p. 17 (closed balls), Lemma 2.3(a), pp. 18–19 (radial trimming for two-sided approximations), and Proposition 2.6, pp. 21–22 (closed-ball uniqueness).
- S. Alexander, V. Kapovitch and A. Petrunin, [*Alexandrov geometry: foundations*](https://arxiv.org/pdf/1903.08539v6), author version of 9 June 2023, §5D, Exercise 5.15, p. 59 (a related exercise with a common converging sequence of points, not the open-ball conversion).
