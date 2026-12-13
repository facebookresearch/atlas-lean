# Waldschmidt constant and resurgences of independent points

Let $k$ be algebraically closed, let $n\ge 1$, and let $2\le s\le n+1$. Take points $P_1,\ldots,P_s$ in $\mathbb P^n_k$ represented by linearly independent vectors in $k^{n+1}$. In the standard graded ring $R=k[x_0,\ldots,x_n]$, let $I=\bigcap_{i=1}^s\mathfrak p_{P_i}$ be their reduced homogeneous ideal, where $\mathfrak p_{P_i}$ is the ideal of $P_i$.

Write $I^r$ for the ordinary product of $r$ copies of $I$. For these points the $m$th symbolic power is $I^{(m)}=\bigcap_{i=1}^s\mathfrak p_{P_i}^{\,m}$. For a nonzero homogeneous ideal $J$, put $\alpha(J)=\min\{d\ge 0:J_d\ne 0\}$. The **Waldschmidt constant** is

$$
\widehat\alpha(I)=\lim_{m\to\infty}\frac{\alpha(I^{(m)})}{m}.
$$

The **resurgence** $\rho(I)$ is the supremum of $m/r$ over positive integers $m,r$ for which $I^{(m)}\not\subseteq I^r$. For the **asymptotic resurgence** $\rho_a(I)$, take the supremum of $m/r$ over positive integers $m,r$ such that $I^{(m\ell)}\not\subseteq I^{r\ell}$ for every sufficiently large positive integer $\ell$.

For this configuration the values are

$$
\widehat\alpha(I)=
\begin{cases}
1 & s<n+1,\\
(n+1)/n & s=n+1,
\end{cases}
\qquad
\rho(I)=\rho_a(I)=\frac{2(s-1)}{s}.
$$

## Depends on

- [Projective space](../../../../AlgebraicGeometry/varieties-and-projective-geometry/b-zout-s-theorem/proj-space.md) and [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md) specify the points and the independence of their homogeneous coordinate vectors.
- [Point Ideal](../../../../AlgebraicGeometry/not-yet-classified/nagata-curve-degree-bound/point-ideal.md) gives each $\mathfrak p_{P_i}$; [Has Multiplicity At Least](../../../../AlgebraicGeometry/not-yet-classified/nagata-curve-degree-bound/has-multiplicity-at-least.md) describes the condition imposed at $P_i$ by its $m$th power.
- Bocci et al. use the least nonzero homogeneous degree and its limit on v2, p. 1, the symbolic-power convention on p. 5, and the two noncontainment suprema on p. 17.

## Proof depends on

- The coordinate-point form of the ideal in the proof of Theorem 7.2 (v2, p. 18) allows the linear program of Theorem 3.2 to compute the Waldschmidt constant.
- For the resurgences, the proof uses the comparison with initial degrees in Lemma 7.1, the containment bound for the coordinate points of their projective span, and Lemma 7.4 on extending a monomial ideal and adjoining a new variable to it (v2, pp. 17–19).

## Expansion

Formalize the point case of Theorem 7.2, with the ambient dimension in the Waldschmidt formula and the simultaneous dilations in the definition of asymptotic resurgence.

## Sources

- C. Bocci, S. Cooper, E. Guardo, B. Harbourne, M. Janssen, U. Nagel, A. Seceleanu, A. Van Tuyl and T. Vu, [*The Waldschmidt constant for squarefree monomial ideals*](https://doi.org/10.1007/s10801-016-0693-7), *Journal of Algebraic Combinatorics* **44** (2016), no. 4, 875–904. Locators for [arXiv:1508.00477v2](https://arxiv.org/pdf/1508.00477v2): definitions and field convention pp. 1, 3, 5, 17; Theorem 7.2 with $t=1$ and Remark 7.3 p. 17; proof pp. 18–19. The remark credits Bocci and Harbourne for the earlier point case.
- Related: [Resurgence of the point ideal of a hyperplane star configuration (#47027)](https://github.com/facebookresearch/atlas-lean/pull/47027). The $n$-fold intersections of $n+1$ general hyperplanes give the spanning point configuration here; the overlap is the ordinary resurgence.
