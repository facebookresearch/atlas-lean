# Kato's bound for potentials lifted from at most three coordinates

Let $d,N,s$ be positive integers with $d\le3$, and put $n=Nd$. On $L^2(\mathbb R^n;\mathbb C)$ with Lebesgue measure let $A=-\Delta$ have domain $H^2(\mathbb R^n;\mathbb C)$.

For each $k=1,\ldots,s$, let $y_k(x)$ consist of the first $d$ coordinates of $O_k x$, where $O_k$ is an orthogonal transformation of $\mathbb R^n$. Let $V_k$ on $\mathbb R^d$ be real-valued and the sum of a bounded Borel function tending to zero at infinity and a function in $L^2(\mathbb R^d)$. Write $M_k$ for multiplication by $V_k(y_k(x))$ on the domain of all $L^2$ functions for which the product belongs to $L^2$.

Each $M_k$ has relative operator bound zero with respect to $A$: its domain contains $D(A)$, and for every $a>0$ there is a $b\ge0$ such that

$$
\|M_k u\|_2\le a\|Au\|_2+b\|u\|_2\qquad(u\in D(A)).
$$

The operator $A+\sum_{k=1}^s M_k$ is self-adjoint on $H^2(\mathbb R^n;\mathbb C)$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Sobolev space $W^{k,p}(\mathbb R^n)$](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): $k=p=2$ for both real and imaginary parts.
- [Weak Laplacian on a set](../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-laplacian-on.md)
- [Fourier realization of the negative Laplacian](../../../Analysis/operator-theory/integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md)
- [Relative operator bound](../../../Analysis/operator-theory/compact-and-fredholm/compact-operators/relative-bounds-and-compact-resolvent-products/relative-operator-bound.md)
- [Densely defined Hilbert operators and their adjoints](../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Sum of two partial semilinear maps](../../../Analysis/operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/operator-sum-on-the-common-domain.md)

## Proof depends on

- [Decaying and square-integrable potential terms](../../../Analysis/operator-theory/compact-and-fredholm/compact-operators/potential-criteria-for-the-free-laplacian/decaying-and-square-integrable-potential-terms.md)
- [Relative compactness forces relative operator bound zero](../../../Analysis/operator-theory/compact-and-fredholm/compact-operators/relative-bounds-and-compact-resolvent-products/relative-compactness-forces-zero-relative-bound.md)
- [Change of variables on an injective differentiable image](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md)
- [Laplacian under a linear isometry](../../../Analysis/potential-theory/fundamental-solutions-of-the-laplacian/laplacian-comp-linear-isometry-equiv.md)
- [Product integral as an iterated integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Fourier realization of the negative Laplacian](../../../Analysis/operator-theory/integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md)
- [Smooth compactly supported functions are a core for the free Laplacian](../../../Analysis/operator-theory/integral-and-multiplication/free-laplacian/test-functions-are-a-core-for-the-free-laplacian.md)
- [Self-adjointness of the free Laplacian](../../../Analysis/operator-theory/integral-and-multiplication/free-laplacian/self-adjointness-of-the-free-laplacian.md)
- [Linear combinations of relatively bounded perturbations](../../../Analysis/operator-theory/linear-combinations-of-relatively-bounded-perturbations.md)
- [Kato–Rellich theorem for a self-adjoint sum](kato-rellich-self-adjoint-sum.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=289), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), author's online edition. In §11.1, Theorem 11.1, p. 277, the hypothesis allows the first $d$ coordinates of a unitary transformation of the **real** space $\mathbb R^n$ (an orthogonal transformation) for each $k$. The conclusion before (11.8) gives bound zero for each multiplier separately; (11.8) gives the domain and self-adjointness of the sum. The proof on the same page estimates a single multiplier.
- Teschl, same edition, [§6.1, (6.1) and the definition immediately following it, p. 157](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=169), for domain inclusion, the norm estimate and the infimum convention. See §2.2, (2.15), p. 66, for the multiplication domain, §7.3, (7.31)–(7.32), p. 198, for the free operator (Teschl's $H_0$, here $A$), and Lemma 7.21, pp. 200–201, for the bounded Borel summand vanishing at infinity.
