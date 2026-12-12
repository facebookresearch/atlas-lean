# Multiplicativity of the Berezinian and the Berezin change of variables

The Berezinian is multiplicative on even invertible supermatrices, $\operatorname{Ber}(MN)=\operatorname{Ber}(M)\operatorname{Ber}(N)$, and under an invertible odd change of Grassmann variables the Berezin integral transforms by the Berezinian of the Jacobian, which for purely odd variables is the inverse of its determinant.

**Setting.** Let $k$ be a field of characteristic $0$ and $\Lambda$ a [supercommutative](../../../../Algebra/graded-structures/superalgebras-and-parity-gradings/is-supercommutative.md) $k$-algebra, with even $(p|q)$ supermatrices, the Berezinian $\operatorname{Ber}$, the Grassmann algebra $\Lambda_n=\Lambda(\theta_1,\dots,\theta_n)$, the left derivatives $\partial_{\theta_i}$ and the Berezin integral $\int d\theta_n\cdots d\theta_1$ as defined on [Berezinian and the Berezin integral](berezinian-and-berezin-integral.md).

**Theorem.**

1. **Multiplicativity.** For even invertible $(p|q)$ supermatrices $M,N$ over $\Lambda$, $\operatorname{Ber}(MN)=\operatorname{Ber}(M)\operatorname{Ber}(N)$, and $\operatorname{Ber}(I)=1$; hence $\operatorname{Ber}$ is a group homomorphism from the even invertible $(p|q)$ supermatrices to the units of $\Lambda_{\bar0}$.
2. **Change of variables.** Let $n\ge1$, let $\eta_1,\dots,\eta_n$ be odd elements of $\Lambda_n$, and let $J$ be the $n\times n$ matrix with entries $J_{kl}=\partial_{\theta_l}\eta_k\in(\Lambda_n)_{\bar0}$; for odd $\eta_k$ left and right derivatives agree, and $\det J=\det J^{\mathsf T}$, so no ordering convention enters. Suppose the constant term of $\det J$ is nonzero, equivalently the matrix of linear parts of the $\eta_k$ is invertible. Then the algebra endomorphism $\varphi$ of $\Lambda_n$ with $\varphi(\theta_k)=\eta_k$ is an automorphism, $\det J$ is a unit, and for every $f\in\Lambda_n$, writing $f(\eta)=\varphi(f)$,

    $$
    \int d\theta_n\cdots d\theta_1\,f(\theta)=\int d\theta_n\cdots d\theta_1\,f(\eta)\,\operatorname{Ber}(J),\qquad \operatorname{Ber}(J)=\det(J)^{-1},
    $$

    where $J$ is read as an even $(0|n)$ supermatrix.
3. **Linear substitutions.** For $\eta=A\theta$ with $A\in GL_n(k)$, $\varphi(\theta_1\cdots\theta_n)=\det(A)\,\theta_1\cdots\theta_n$, so the Berezin measure scales by $\det(A)^{-1}$, the inverse of the Lebesgue rule.

## Depends on

- [Berezinian and the Berezin integral](berezinian-and-berezin-integral.md)
- [Is Supercommutative](../../../../Algebra/graded-structures/superalgebras-and-parity-gradings/is-supercommutative.md)

## Proof depends on

- [Berezinian and the Berezin integral](berezinian-and-berezin-integral.md)
- [Is Supercommutative](../../../../Algebra/graded-structures/superalgebras-and-parity-gradings/is-supercommutative.md)

## Sources

- F. A. Berezin, *Introduction to Superanalysis*, Mathematical Physics and Applied Mathematics 9, D. Reidel, Dordrecht, 1987.
- D. A. Leites, "Introduction to the theory of supermanifolds", *Russian Mathematical Surveys* 35:1 (1980), 1–64.
- P. Deligne and J. W. Morgan, "Notes on supersymmetry (following Joseph Bernstein)", in *Quantum Fields and Strings: A Course for Mathematicians*, Vol. 1, American Mathematical Society and Institute for Advanced Study, 1999.
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, Chapter 31, §31.3.
