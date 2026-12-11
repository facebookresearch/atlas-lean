# Right-finite TASEP Fredholm formula

Consider rate-one right-jump TASEP with initial particle positions $X_0(k)$, labelled from the right, and $X_0(k)=+\infty$ for $k\le0$. Positions at infinity are inactive. Fix $t\ge0$, distinct positive integer labels $n_1,\ldots,n_m$, and real thresholds $a_1,\ldots,a_m$. Let $\overline\chi_a(n_j,z)=\mathbf1_{z\le a_j}$ act by multiplication on $\ell^2(\{n_1,\ldots,n_m\}\times\mathbb Z)$, with counting measure.

Let $Q(u,v)=2^{v-u}\mathbf1_{v<u}$ on $\mathbb Z\times\mathbb Z$, and let $B$ be the walk with this transition matrix, started at $B_0=u$. Put $\tau=\min\{k\ge0:B_k>X_0(k+1)\}$, with value $+\infty$ for no such $k$. For $n\ge1$ use the following kernels, where $\Gamma_0$ is a simple counterclockwise contour around $0$ not enclosing $1$, and $\mathrm i^2=-1$:

$$
S_{-t,-n}(u,v)=\frac{1}{2\pi\mathrm i}\oint_{\Gamma_0}\frac{(1-w)^n e^{t(w-1/2)}}{2^{v-u}w^{n+1+v-u}}\,dw,
$$

$$
\overline S_{-t,n}(u,v)=\frac{1}{2\pi\mathrm i}\oint_{\Gamma_0}\frac{(1-w)^{v-u+n-1}e^{t(w-1/2)}}{2^{u-v}w^n}\,dw,
$$

$$
\overline S^{\mathrm{epi}(X_0)}_{-t,n}(u,v)=\mathbb E_{B_0=u}\bigl[\overline S_{-t,n-\tau}(B_\tau,v)\mathbf1_{\tau<n}\bigr].
$$

The integrand in the last expectation is zero on $\{\tau\ge n\}$, without evaluating the kernel there. Write $K_t$ for the block kernel

$$
K_t(n_i,\cdot;n_j,\cdot)=-Q^{n_j-n_i}\mathbf1_{n_i<n_j}+(S_{-t,-n_i})^*\overline S^{\mathrm{epi}(X_0)}_{-t,n_j},
$$

where the first term is zero unless $n_i<n_j$, $*$ denotes the adjoint, and multiplication in the second term is summation over the integer intermediate position. Then the joint upper-tail probability is the Fredholm determinant

$$
\mathbb P\bigl(X_t(n_j)>a_j\text{ for all }j\bigr)=\det\bigl(I-\overline\chi_a K_t\overline\chi_a\bigr)_{\ell^2(\{n_1,\ldots,n_m\}\times\mathbb Z)}.
$$

Here the determinant is the counting-measure Fredholm series (A.1) for the negative of the cutoff kernel. The series is evaluated on the cutoff kernel, with the determinant-preserving conjugation used in Appendix D when needed for a trace-class operator.

## Depends on

- [TASEP as the rate-one right-jump exclusion process](../../interacting-particle-systems/asymmetric-simple-exclusion-process-definition.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Geometric trials distribution](../../../distributions/discrete/geometric-distribution/geometric-trials-pmf.md)
- [Expected value](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../Analysis/operator-theory/bounded-operators/hilbert-adjoint-operator.md)
- [Measurable characteristic function](../../../../MeasureTheory/measurable-spaces/pointwise-bounded-measurable-functions-and-unifo/indicator.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Trace-class operators](../../../../Analysis/operator-theory/spectral-theory/trace-class-operators.md)

## Proof depends on

None.

## Expansion

Link the biorthogonal formula of Theorem 2.1, Theorem 2.2’s solution of the biorthogonalization problem, Lemma 2.4’s strict epigraph hitting representation, and the discrete Fredholm determinant and operator estimates used for (2.30).

## Sources

- K. Matetski, J. Quastel and D. Remenik, *The KPZ fixed point*, Acta Math. 227 (2021), 115–203, [DOI](https://doi.org/10.4310/ACTA.2021.v227.n1.a3), [published PDF](https://par.nsf.gov/servlets/purl/10332314); §2, p. 120 for particle labels, (2.4), p. 121 for the multiplication operator, (2.6), p. 122 for $Q$, (2.24) and Lemma 2.4, p. 127, Theorem 2.6 and (2.27)–(2.31), p. 128; the Fredholm series (A.1), p. 168; and Theorem D.1 and the weighted estimates for (2.12) in Appendix D, pp. 194–195 and 198–200. Theorem 2.1 credits Borodin–Ferrari–Prähofer–Sasamoto (reference [10]); §2.1 also credits Sasamoto [54].
