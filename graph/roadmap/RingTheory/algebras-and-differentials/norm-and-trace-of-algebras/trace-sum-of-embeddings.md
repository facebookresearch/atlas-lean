# Trace as a sum over the embeddings of a separable extension

Let $L/K$ be a finite separable field extension. Let $E$ be any algebraically closed field equipped with an embedding $\iota:K\to E$. For $a\in L$ one has

$$
\iota(\operatorname{Tr}_{L/K}(a))=\sum_{\sigma:L\hookrightarrow E\ \text{over }K}\sigma(a).
$$

There is one term for each homomorphism whose restriction to $K$ is $\iota$, whether or not two such homomorphisms have the same value on $a$.

## Sources

- J. S. Milne, *Fields and Galois Theory*, v5.10 (September 2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>, Chapter 5, Remark 5.47, p. 84, separable case with an algebraic closure of $K$ as target; the general target may be algebraically closed without being algebraic over $K$.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [trace_eq_sum_embeddings](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Basic.lean#L249 "trace_eq_sum_embeddings").
