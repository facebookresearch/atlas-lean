# Möhle's lemma on Markov chains with two time scales

Let $\Pi_N$, $N\ge1$, be stochastic matrices on a finite set with

$$\Pi_N=A+N^{-1}B+o(N^{-1}) \qquad (N\to\infty),$$

where $A$ is stochastic and $P=\lim_{k\to\infty}A^k$ exists. Put $G=PBP$. Then for every $t>0$,

$$\lim_{N\to\infty}\Pi_N^{\lfloor Nt\rfloor}=P e^{tG}=P-I+e^{tG}.$$

The last two expressions agree because $P^2=P$ and $PG=GP=G$. At $t=0$ the left side is $I$, so the displayed identity at zero holds only if $P=I$.

## Depends on

- [Stochastic matrix](../kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md), with rows and columns indexed by any finite set.
- [Exponential of a complex square matrix](../../../../Analysis/complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md), for $e^{tG}$ with $G$ real.

## Proof depends on

- [Jordan normal form](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/exists-jordan-normal-form-of-splits.md): used after complexification to bound the powers of the transient matrix.
- [Exponential stability of linear difference equations](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/stability-of-linear-systems/asymptotic-stability-linear-difference-equations.md): a geometric bound on matrix powers that tend to $0$.
- [Telescoping estimate for differences of powers in a normed ring](../../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/norm-pow-sub-pow-le.md): a bound on the distance between the same power of two matrices.
- [Compound-interest limit for the exponential in a Banach algebra](../../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/tendsto-one-add-smul-pow.md): the exponential limit for a general vanishing step.

## Background

- [Compound-interest limit in a Banach algebra](../../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/tendsto-one-add-inv-smul-pow.md): the special case $A=P=I$.

## Sources

- M. Möhle, "A convergence theorem for Markov chains arising in population genetics and the coalescent with selfing", Advances in Applied Probability 30 (1998), 493–512, Lemma 1.
- I. Kaj, S. M. Krone and M. Lascoux, "Coalescent theory for seed bank models", Journal of Applied Probability 38 (2001), 285–300, <https://doi.org/10.1239/jap/996986745>; author preprint dated 22 September 2000, Section 3, equations (10)–(11), which apply the $O(N^{-2})$ form with $P=\lim_k A^k$ and $G=PBP$.
