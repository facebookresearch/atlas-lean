# Norm as a product over the embeddings of a separable extension

Let $L/K$ be a finite separable extension and $E$ an algebraically closed field extension of $K$. Write $\iota$ for the inclusion of $K$ into $E$. For each $a\in L$,

$$
\iota(N_{L/K}(a))=\prod_{\sigma:L\hookrightarrow E\ \text{over }K}\sigma(a).
$$

The factors are indexed by the embeddings $\sigma$ restricting to $\iota$, rather than by their distinct values on $a$.

## Sources

- J. S. Milne, *Fields and Galois Theory*, v5.10 (September 2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>, Chapter 5, Remark 5.47, p. 84, product formula for separable extensions with an algebraic closure as target, not the full comparison-field generality.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Algebra.norm_eq_prod_embeddings](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Norm/Transitivity.lean#L260 "Algebra.norm_eq_prod_embeddings").
