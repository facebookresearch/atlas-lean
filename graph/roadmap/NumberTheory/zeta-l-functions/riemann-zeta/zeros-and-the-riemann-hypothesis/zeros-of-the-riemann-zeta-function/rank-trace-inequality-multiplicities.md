# Rank–trace inequality with multiplicities

Let $n$ and $J$ be finite index sets, let $v_j\in\mathbb C^n$ for $j\in J$ be vectors with real weights $m_j\ge0$, and put $P=\sum_{j\in J}m_jv_jv_j^*$. Let $Q$ be a Hermitian $n\times n$ matrix with at most $b$ strictly positive eigenvalues, counted with multiplicity. For $c>0$ write $g_c(x)=x^2-cx-(\max\{x-c,0\})^2$ for $x\ge0$. Then

$$
c\operatorname{tr}P+\sum_{j\in J}g_c\bigl(m_j\|v_j\|^2\bigr)+2c\operatorname{tr}Q-c^2b\le\|P+Q\|_F^2,
$$

where $\|v_j\|$ is the Euclidean norm, $\|A\|_F^2=\sum_{i,k}|A_{ik}|^2$ is the squared Frobenius norm, and both traces are real.

## Depends on

- [Spectral theorem for Hermitian matrices](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md), for the eigenvalues counted with multiplicity

## Proof depends on

- [Convex functions at the weights of a sum of rank-one matrices](../../../../../LinearAlgebra/positive-definite-matrices/trace-and-eigenvalue-inequalities/convex-functions-at-the-weights-of-a-sum-of-rank-one-matrices.md), for the terms that belong to $P$
- [A Frobenius norm bound when one summand has few positive eigenvalues](../../../../../LinearAlgebra/positive-definite-matrices/trace-and-eigenvalue-inequalities/frobenius-bound-for-a-summand-with-few-positive-eigenvalues.md)
- A differentiable function with nondecreasing derivative is convex (Mathlib, `MonotoneOn.convexOn_of_deriv`), for $x\mapsto g_c(x)+cx$
- The trace of a rank-one matrix $vw^*$ is the scalar product of its factors (Mathlib, `Matrix.trace_vecMulVec`), for $\operatorname{tr}P$

## Expansion

What is left is to add the two inequalities under Proof depends on, for the convex function $x\mapsto g_c(x)+cx$, and to use $\operatorname{tr}P=\sum_jm_j\|v_j\|^2$.

## Sources

- Anthropic, *formal-math*, commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, `zeta23/Zeta23/ZeroSide/RankTraceMult.lean`, lines 275–286 (not read; unverified).
- E. A. Carlen, Trace inequalities and quantum entropy: an introductory course, lecture-notes draft of May 3, 2009 (published in Contemp. Math. 529, 2010), Theorem 2.9 in the numbering of that draft, for Peierls' inequality, used through the first page under Proof depends on.
- A. J. Hoffman and H. W. Wielandt, "The variation of the spectrum of a normal matrix", *Duke Mathematical Journal* 20 (1953), 37–39, doi:[10.1215/S0012-7094-53-02004-3](https://doi.org/10.1215/S0012-7094-53-02004-3), for the eigenvalue inequality used through the second page.

The inequality as stated is derived here.
