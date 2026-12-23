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

- In [Multivariate polynomials and their coefficients](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/README.md), take five indeterminates; the weight of a monomial is the sum of the weights of its factors, counted with multiplicity.
- The operators in $D$ are the formal partial derivatives of [Partial derivatives are the coordinates of a polynomial differential](../../algebras-and-differentials/kahler-differentials-and-derivations/k-hler-differentials/partial-derivative-coordinates.md); local nilpotence means that each polynomial is killed by some iterate, so the exponential in §2, (1), p. 2 is finite on each input.
- [Evaluation at a point of an affine set](../../../AlgebraicGeometry/varieties-and-projective-geometry/affine-varieties-and-polynomial-maps/regular-functions-on-algebraic-sets/eval-at.md) supplies the comparison at two $k$-points: a pair distinguishable by any invariant must already differ on at least one of the six values.

## Proof depends on

- Lemma 3.1 (p. 3) uses [Localization away from an element and prime avoidance](../../ideals-and-constructions/localization-of-rings-and-modules/localization-away-from-an-element-and-prime-avoi/README.md) at $x$: the slice $s/x^3$ gives $A\subseteq k[f_1,f_2,f_3,f_4,1/x]$.
- On setting $x=0$, equation (2) (p. 3) gives $\ker(s\partial_t+t\partial_u)=k[s,2us-t^2,v]$ in $k[s,t,u,v]$, the kernel used on the stratum $s\ne0$.
- Proposition 3.2 (p. 4) puts $A$ inside $k+(x,s)R$, so the restriction of any invariant to $x=s=0$ is constant.

## Related results

- [Rings of invariants of linear algebraic groups need not be finitely generated](hilbert-s-fourteenth-problem/invariant-rings-finitely-generated-refut.md) concerns linear representations; the five-coordinate additive action here is nonlinear.

## Expansion

Formalize the six polynomials and the implication from agreement on their values to agreement throughout the kernel, using the indicated weighted grading.

## Sources

- Emilie Dufresne and Martin Kohls, [*A finite separating set for Daigle and Freudenburg’s counterexample to Hilbert’s fourteenth problem*](https://arxiv.org/abs/0912.0638v1), *Communications in Algebra* **38** (2010), no. 11, DOI `10.1080/00927872.2010.507230`, Zbl 1210.13010. Locators for arXiv:0912.0638v1: separation, p. 1; §2, equation (1), grading and Theorem 2.1, p. 2; Lemma 3.1, equation (2), proof of Theorem 2.1 and Proposition 3.2, pp. 3–4.
