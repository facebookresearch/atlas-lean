# Locally soluble twists of Skorobogatov's double cover

Work over $\mathbb Q$ with Skorobogatov's specific bielliptic surface. Let $C$ and $E$ be the smooth projective curves given by

$$
C:\quad u^2=3(t^4-54t^2-117t-243),\qquad E:\quad v^2=x^2+1,\quad w^2=x^2+2.
$$

Let $f:Y=C\times E\to X$ be the quotient by the involution negating $u,v,w$ and fixing $t,x$.

For $d\in H^1(\mathbb Q,\mathbb Z/2\mathbb Z)=\mathbb Q^\times/(\mathbb Q^\times)^2$, let $Y^d\to X$ be the twist of $f$ by $d$. If $Y^d$ has a point over every completion of $\mathbb Q$, then $d=1$ in the square class group.

## Depends on

- [Skorobogatov's bielliptic surface construction](skorobogatov-bielliptic-surface-construction.md), for the free involution and the double cover
- [Colliot-Thélène–Sansuc torsor descent set](colliot-thelene-sansuc-torsor-descent-set.md), for twists by cohomology classes

## Proof depends on

- [Kummer theory for abelian extensions of exponent dividing n](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/kummer-theory.md), for the quadratic extensions attached to square classes
- Descent of the two factors with the same quadratic character, including the charts above infinity.
- The valuation criterion for a positive rational number to be a square, together with the finite-place and real-place tests below.

## Expansion

- Identify the two factors of the twist by writing the descended equations with a common square class.
- Control the valuation of that class at every finite prime using the two quadratics in $x$, treating the points at infinity as well. Determine its sign at the real place.

## Sources

- B. Poonen, [*Rational Points on Varieties*](https://math.mit.edu/~poonen/papers/Qpoints.pdf#page=262), Graduate Studies in Mathematics 186 (2017), §8.6.1, Theorem 8.6.1, Definition 8.6.2 and the example following Warning 8.6.3, pp. 248–249, for the bielliptic quotient and the affine equation.
- D. Harari and A. N. Skorobogatov, [*Non-abelian Cohomology and Rational Points*](https://www.ma.imperial.ac.uk/~anskor/HS_CM.pdf#page=25), Compositio Mathematica 130 (2002), §5.1, p. 265, for $Y\to X$ (the second curve is called $D$ there); proof of Proposition 5.1, p. 266, the implication for the twist $Y^t$ of this double cover. The proposition itself concerns a different cover.
- A. N. Skorobogatov, [*Beyond the Manin obstruction*](https://arxiv.org/pdf/alg-geom/9711006v1#page=2), MPI preprint 97-101 (1997), §2, pp. 2–3, (2.1), and S. Siksek's appendix, (A.2), p. 14, for the coordinate convention for the double cover and the quartic.
- A. N. Skorobogatov, [*Beyond the Manin obstruction*](https://doi.org/10.1007/s002220050291), Inventiones Mathematicae 135 (1999), proof of Theorem 2(a) (not read; unverified), as cited by Harari and Skorobogatov.
