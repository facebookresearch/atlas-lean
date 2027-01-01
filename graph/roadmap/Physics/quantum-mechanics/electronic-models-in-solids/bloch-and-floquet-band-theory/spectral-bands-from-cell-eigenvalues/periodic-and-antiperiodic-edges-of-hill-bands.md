# Periodic and antiperiodic edges of Hill bands

Let $a>0$ and let $V:\mathbb R\to\mathbb R$ be continuous and $a$-periodic. For $E\in\mathbb R$ let $\Delta(E)$ be the full trace of the matrix taking $(u(0),u'(0))$ to $(u(a),u'(a))$ for solutions of

$$
-\tfrac12 u''+Vu=Eu.
$$

Call $E$ a periodic or antiperiodic eigenvalue if there is a nonzero solution $u\in C^2([0,a],\mathbb C)$ with

$$
(u(a),u'(a))=\varepsilon (u(0),u'(0)),
$$

where $\varepsilon=1$ for the periodic problem and $\varepsilon=-1$ for the antiperiodic problem. The multiplicity is the complex dimension of the space of solutions satisfying that boundary condition.

Counted with multiplicity, the periodic and antiperiodic eigenvalues form infinite nondecreasing lists $P_1,P_2,\ldots$ and $A_1,A_2,\ldots$, respectively. For $n=1,2,\ldots$ define the left and right edges by

$$
(\ell_n,r_n)=
\begin{cases}
(P_n,A_n) & n\text{ odd},\\
(A_n,P_n) & n\text{ even}.
\end{cases}
$$

Then $\ell_n<r_n\le\ell_{n+1}$ for every $n$, $\ell_n\to+\infty$, and

$$
\{E\in\mathbb R:|\Delta(E)|\le 2\}=\bigcup_{n\ge 1}[\ell_n,r_n].
$$

On $[\ell_n,r_n]$ the trace runs continuously and strictly monotonically from $2$ to $-2$ for odd $n$ and from $-2$ to $2$ for even $n$.

## Depends on

- [Regular Sturm–Liouville equation](../../../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/regular-equation.md): $p=1/2$, $q=V$, $r=1$.
- [Floquet monodromy matrix and discriminant of a one-dimensional periodic Schrödinger equation](../periodic-schrodinger-floquet-monodromy.md): ordinary Cauchy data with $\hbar=m=1$ and no point interactions.
- [Eigenspace of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md): the eigenspaces of the complexified monodromy for the two signs.

## Proof depends on

- [One-dimensional Bloch–Floquet theorem and band criterion](../bloch-floquet-theorem-one-dimensional.md): the multipliers at trace $2$ and $-2$ and the distinction between one and two independent solutions at an edge.
- [Entire dependence of the principal matrix on the spectral parameter](../../../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/entire-principal-matrix.md): use an interval containing $[0,a]$ in its interior.
- [Lagrange identity on an interior subinterval](../../../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/boundary-data-for-sturm-liouville-operators/interior-lagrange-identity-in-quasi-derivatives.md): the Wronskian identity for two different energies in the calculation of the trace derivative.
- [Cauchy–Schwarz inequality in an inner product space](../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): the two canonical solutions in the second derivative test at a double edge.
- [Strict second-derivative test, maximum version](../../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/is-strict-local-max-of-deriv-deriv-neg.md): for $\varepsilon\Delta$ at a double eigenvalue of sign $\varepsilon$.
- [Intermediate value theorem](../../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Mean value theorem for real functions](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Expansion

Attach the discrete spectra tending to $+\infty$ for both boundary signs (Teschl, §5.6, Theorem 5.28 and Problem 5.33, pp. 177, 183). Also attach the low-energy trace bound and the derivative tests for $|\Delta|<2$ and for simple and double edges (Lemma 5.27 and Lemma 5.29 through Lemma 5.32, pp. 176–179).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=187), AMS Graduate Studies in Mathematics 140 (2012), author's preliminary version, §5.3, (5.43)–(5.46) and Lemma 5.7, p. 153; §5.6, (5.112)–(5.114), p. 176, Theorem 5.28 and the multiplicity discussion, p. 177, Corollary 5.31, Lemma 5.32 and the argument preceding Theorem 5.33, pp. 178–179, and Theorem 5.33, (5.127)–(5.130), pp. 179–180. With $p=1/2$ his state is $(u,u'/2)$ and his discriminant is $\Delta/2$. His edges $E_{2n-2},E_{2n-1}$ are $\ell_n,r_n$ here.
- Mathlib, [`norm_inner_eq_norm_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Basic.lean#L749-L757), for the equality case of Cauchy–Schwarz for two nonzero vectors.
