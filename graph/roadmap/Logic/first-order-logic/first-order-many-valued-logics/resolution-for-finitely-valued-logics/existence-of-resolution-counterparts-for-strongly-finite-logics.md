# Existence of resolution counterparts for strongly finite logics

Given a finite family of finite matrices presenting it, every strongly finite propositional logic $\mathcal{L}$ over a finite signature $\Sigma$ admits an effectively constructible resolution counterpart $\mathrm{Rs} = (\mathcal{A}, \mathcal{F})$ with a finite algebra of verifiers $\mathcal{A}$.

Let $\mathcal{L}$ be determined by a finite family $\mathfrak{M} = \{(A_1, D_1), \dots, (A_k, D_k)\}$ of finite logical matrices over $\Sigma$ ($k \ge 1$). Use the product algebra $\mathcal A$, the sets $B_i$ and the uniform [translation $T$](resolution-counterparts-of-finite-logics.md) specified for this family. Let $\mathcal F$ consist of those subsets of the product contained in none of the $B_i$ with $D_i\ne A_i$. This family is upward closed. For every finite $X$ and formula $\varphi$,

$$X\vdash_{\mathcal L}\varphi\quad\Longleftrightarrow\quad\text{every input in }T(X,\varphi)\text{ is refutable in }(\mathcal A,\mathcal F).$$

To check this formulation, a nonempty proper $B_i$ is not contained in any other proper $B_j$: the two coordinates can be chosen independently. In the test for $i,s$, the constants in $B_i$ are already premises. The ground terms reduce to their values, so the test refutes exactly when some premise value lies outside $B_i$. Otherwise all derived constants remain in $B_i$, since there are no variables to resolve. Thus a failed test is precisely a valuation designating all premises but not the conclusion in coordinate $i$, and every such valuation lifts to a product assignment. A fully designated matrix has no counterexample. For empty designation the only counterexamples have no premises; the extra empty input then cannot refute, since $\varnothing\notin\mathcal F$.

Consequently, consequence checking for every strongly finite logic reduces uniformly to algebraic resolution refutation, and a terminating exhaustive strategy that preserves refutational completeness on finite verifier sets yields a decision procedure for $\mathcal{L}$. Refutational completeness alone is not enough: a fair enumeration of derivations need not stop when $X \nvdash_{\mathcal{L}} \varphi$.

## Depends on

- [Strongly finite logics and logical matrices](strongly-finite-logics-and-logical-matrices.md)
- [Resolution counterparts of finite logics](resolution-counterparts-of-finite-logics.md)

## Proof depends on

- [Strongly finite logics and logical matrices](strongly-finite-logics-and-logical-matrices.md)
- [Resolution counterparts of finite logics](resolution-counterparts-of-finite-logics.md)

## Sources

- Z. Stachniak, *Resolution Proof Systems: An Algebraic Theory*, Kluwer Academic Publishers, 1996, [DOI 10.1007/978-94-015-8622-1](https://doi.org/10.1007/978-94-015-8622-1), Chapter 3, Main Representation Theorem. The ground translation and its verification above are given here for this formulation.
