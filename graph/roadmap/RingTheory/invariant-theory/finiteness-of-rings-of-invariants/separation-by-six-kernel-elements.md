# Six separating invariants in five variables

Work over a characteristic-zero field $k$. In $R=k[x,s,t,u,v]$ consider the $k$-derivation

$$
D=x^3\partial_s+s\partial_t+t\partial_u+x^2\partial_v.
$$

The additive group acts through the exponential of this locally nilpotent derivation; its invariant ring is $A=\ker D$. Give $x,s,t,u,v$ weights $1,3,3,3,2$, respectively.

The following six polynomials are homogeneous for these weights, belong to $A$, and form a separating set:

$$
\begin{aligned}
f_1&=x,\\
f_2&=2x^3t-s^2,\\
f_3&=s^3-3x^3st+3x^6u,\\
f_4&=xv-s,\\
f_5&=2x^3tv-3x^5u-s^2v+x^2st,\\
f_6&=9x^6u^2-18x^3stu+6s^3u+8x^3t^3-3s^2t^2.
\end{aligned}
$$

Precisely, if $p,q\in k^5$ satisfy $f_i(p)=f_i(q)$ for $1\le i\le6$, then $a(p)=a(q)$ for every $a\in A$. Separation concerns the values of invariants, not whether $p$ and $q$ are in the same orbit. As Dufresne and Kohls recall (§2, p. 2), Daigle and Freudenburg proved that $A$ is not finitely generated over $k$.

## Depends on

- [The five-variable derivation of Daigle and Freudenburg](five-variable-derivation.md)
- [Local nilpotence of a derivation](../../algebras-and-differentials/kahler-differentials-and-derivations/iterated-derivations-and-the-leibniz-rule/locally-nilpotent-derivations-and-slices/local-nilpotence.md)
- [Homogeneity for a choice of variable weights](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/weighted-homogeneity.md)
- [Evaluation at a point of an affine set](../../../AlgebraicGeometry/varieties-and-projective-geometry/affine-varieties-and-polynomial-maps/regular-functions-on-algebraic-sets/eval-at.md), with the full affine space as the set of points.
- [Finitely generated algebra](../../algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md), for the distinction between separation and algebra generation.
- [The invariant kernel after inverting the first coordinate](kernel-after-inverting-x.md)
- [The derivation after setting the first coordinate to zero](specialization-at-x-zero.md)
- [The four-variable kernel on the hyperplane where the first coordinate vanishes](kernel-at-x-zero.md)
- [Invariants are constant on the locus where the first two coordinates vanish](kernel-modulo-x-and-s.md)

## Proof depends on

- [Partial derivatives are the coordinates of a polynomial differential](../../algebras-and-differentials/kahler-differentials-and-derivations/k-hler-differentials/partial-derivative-coordinates.md)

## Related results

- [Rings of invariants of linear algebraic groups need not be finitely generated](invariant-rings-finitely-generated-refut.md) concerns linear representations; the five-coordinate additive action here is nonlinear.

## Expansion

Verify local nilpotence, identify the invariant ring of the exponential action with the kernel, and check the weights and derivatives of the displayed polynomials. Compare evaluations first at a common nonzero $x$, where denominators are allowed. At $x=0$ recover $s$ from $f_4$; for nonzero $s$ recover $v$ and $2us-t^2$ from $f_5$ and $f_6$. At $x=s=0$ use the restriction to constants. Only equality of invariant values is required.

## Sources

- Emilie Dufresne and Martin Kohls, [*A finite separating set for Daigle and Freudenburg’s counterexample to Hilbert’s fourteenth problem*](https://arxiv.org/pdf/0912.0638v1), arXiv:0912.0638v1 (3 December 2009), Separation, p. 1; §2, equation (1), the grading, the attribution of non-finite generation and Theorem 2.1, p. 2; Lemma 3.1, equation (2), proof of Theorem 2.1 and Proposition 3.2, pp. 3–4.
- The [White Rose record](https://eprints.whiterose.ac.uk/id/eprint/138125/) links the [accepted manuscript](https://eprints.whiterose.ac.uk/138125/1/0912.0638v1.pdf), identified as such on its cover (read 19 December 2026). The article begins with the arXiv:0912.0638v1 identifier; printed pages 1–6 follow the cover. Journal edition: [*Communications in Algebra* **38** (2010), no. 11, 3987–3992](https://doi.org/10.1080/00927872.2010.507230) (not read; unverified). Zbl 1210.13010 (not read; unverified).
