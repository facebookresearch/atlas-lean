# Chern classes in a complex oriented theory

Let $E$ be a homotopy commutative ring spectrum with a complex orientation, and let $V$ be a rank $r>0$ complex vector bundle over a finite CW complex $X$. The projective bundle theorem characterizes the generalized classes $c_i^E(V)\in E^{2i}(X)$ for $0\leq i\leq r$, with $c_0^E(V)=1$. In the convention where $\mathbb P(V)$ parametrizes lines and $x$ is the first Chern class of the tautological line, they are the coefficients of the relation

$$
x^r-p^*c_1^E(V)x^{r-1}+\cdots+(-1)^rp^*c_r^E(V)=0.
$$

The relation is unique because $1,x,\ldots,x^{r-1}$ is a basis over the base.
Indeed, on $\mathbb P(V)$ the pulled-back bundle splits as $L\oplus Q$
with $Q$ of rank $r-1$. In the Whitney formula
$(1+xt)c_t^E(Q)=p^*c_t^E(V)$, the vanishing of the coefficient of $t^r$
in $c_t^E(Q)$ gives the displayed relation.

On a splitting space the classes are elementary symmetric polynomials in the first Chern classes of the line subquotients. Injectivity of pullback gives the Whitney sum formula $c_t^E(V\oplus W)=c_t^E(V)c_t^E(W)$ on the original base, where $c_t^E$ is the total Chern polynomial.

## Depends on

- [Complex orientation](complex-orientation.md)
- [Homotopy ring spectra](../stable-homotopy-theory/homotopy-ring-spectra.md)
- [Projective bundle formula in complex oriented cohomology](projective-bundles-and-leray-hirsch/projective-freeness-in-complex-oriented-cohomology.md)
- [Splitting principle on the complete flag bundle](projective-bundles-and-leray-hirsch/flag-bundle-splitting-principle.md)

## Sources

- R. M. Switzer, [*Algebraic Topology—Homotopy and Homology*](https://doi.org/10.1007/978-3-642-61923-6_17), Chapter 16, [publisher preview, p. 376](https://page-one.springer.com/pdf/preview/10.1007/978-3-642-61923-6_17), Theorem 16.2 and its proof, for the generalized Chern classes, Whitney formula, and tautological splitting.
- Jacob Lurie, [*Complex-Oriented Cohomology*](https://www.math.ias.edu/~lurie/252xnotes/Lecture4.pdf), Lecture 4, Example 8 and the final computation for $BU(r)$; [Lecture 5](https://www.math.ias.edu/~lurie/252xnotes/Lecture5.pdf), Proposition 6 and its following direct-sum formula.
