# Decomposition on the finite lower ball-density locus

Let $\mu$ and $\nu$ be positive Radon measures on $\mathbb R^n$. Write $C(x,r)=\{y:|y-x|\le r\}$ for the centered closed ball of radius $r>0$. For a positive Radon measure $\rho$, let $\underline D_\mu\rho(x)$ and $\overline D_\mu\rho(x)$ be the limit inferior and limit superior, respectively, of $\rho(C(x,r))/\mu(C(x,r))$ as $r\downarrow0$. If **any** denominator ball at $x$ has zero mass, set both quantities to $+\infty$, regardless of the numerator. Write $D_\mu\rho(x)$ for the common value only where the two quantities agree and are finite.

Use the Borel set

$$
B=\{x:\underline D_\mu\nu(x)<\infty\}.
$$

Finiteness of the **lower** derivative defines $B$; agreement with the upper derivative is not part of the test. Restrict $\nu$ to $B$ and its complement: for Borel $A$ put $\nu_a(A)=\nu(A\cap B)$ and $\nu_s(A)=\nu(A\setminus B)$. These are the absolutely continuous and singular Radon components of $\nu$ relative to $\mu$. In particular $\nu_a\ll\mu$, while $\mu(B^c)=0$ and $\nu_s(B)=0$.

For $\mu$-almost every $x$ the finite derivatives satisfy $D_\mu\nu_s(x)=0$ and $D_\mu\nu_a(x)=D_\mu\nu(x)$. Thus for every Borel set $A$,

$$
\nu(A)=\int_A D_\mu\nu\,d\mu+\nu(A\setminus B).
$$

In the integral one may take the density to be zero on the $\mu$-null set where the finite common derivative is undefined.

## Depends on

- [Regular measure](../../measures/regular-measures/radon-measures/regular.md)
- [Euclidean space $\mathbb{R}^n$](../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Absolute continuity of a vector measure with respect to another](../../signed-vector-measures/absolute-continuity-and-decomposition-of-vector/absolute-continuity-of-measures/absolutely-continuous.md)
- [Mutually singular vector measures](../../signed-vector-measures/absolute-continuity-and-decomposition-of-vector/mutually-singular-measures/mutually-singular.md)
- [Lower Lebesgue integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Almost everywhere](../../measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on


- [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md): the lower derivative is Borel by Lemma 4.16, so both restrictions are to Borel sets. Theorem 4.19 makes $B^c$ null for $\mu$; the restriction to $B^c$ gives zero mass to $B$.
- [Countable subadditivity of a measure](../../measures/measures-and-countable-additivity/measures/measure-i-union-le.md): write $B=\bigcup_{i\ge1}\{\underline D_\mu\nu\le i\}$. For a $\mu$-null Borel set $A$, Theorem 4.17(1) bounds its $\nu$-mass on each such sublevel by $i$ times its $\mu$-mass there, hence by zero. The countable union then has zero $\nu$-mass.
- [Mutually singular vector measures](../../signed-vector-measures/absolute-continuity-and-decomposition-of-vector/mutually-singular-measures/mutually-singular.md): for $S_i=B\cap\{\overline D_\mu\nu_s\ge1/i\}$, Theorem 4.17(2) gives $\mu(S_i)/i\le\nu_s(S_i)=0$. Since $\mu(B^c)=0$, the upper derivative of $\nu_s$ vanishes $\mu$-almost everywhere, and so does the lower derivative.
- [Integrating against a Radon–Nikodym derivative](../radon-nikodym-theorem/lintegral-rn-deriv-mul.md): on the set of positive denominator balls and finite common limits, additivity on each ball now gives $D_\mu\nu_a=D_\mu\nu$. Theorem 4.23 identifies $D_\mu\nu_a$ as the integration density for $\nu_a\ll\mu$; add the restriction to $B^c$ to recover $\nu(A)$.
- [A bound on the lower ball derivative bounds the measure](lower-ball-derivative-comparison.md)
- [The upper ball derivative is Borel measurable](upper-ball-derivative-borel.md)

## Expansion

The lower comparison of Theorem 4.17(1) supplies the bound on each lower-derivative sublevel used to prove $\nu_a\ll\mu$. Supply lower-derivative Borel measurability from Lemma 4.16 to make $B$ and its sublevels Borel. Upper-derivative Borel measurability gives the Borel superlevels for $\nu_s$; supply the upper comparison of Theorem 4.17(2) to show that their intersections with $B$ have zero $\mu$-mass at each positive threshold. Supply the finite ratio limit of Theorem 4.19, which in particular gives $\mu(B^c)=0$, and the absolutely continuous case of Theorem 4.23, which gives $\nu_a(A)=\int_A D_\mu\nu_a\,d\mu$ for every Borel set $A$.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§4.4, Theorem 4.30 and proof, pp. 107–108](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=110); [Definition 4.14 and Lemma 4.16, pp. 97–98](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=100), [Theorems 4.17 and 4.19, pp. 98–101](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=101) and [Theorem 4.23, p. 103, applied to the absolutely continuous restriction](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=106).

## Related topics

- [Lebesgue decomposition theorem](have-lebesgue-decomposition-of-sigma-finite.md)
