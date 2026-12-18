# Undecidable conjugacy, factor and subsystem problems in one dimension

Fix $\mathbb M=\mathbb N$ or $\mathbb M=\mathbb Z$. Given two cellular automata $F,G:A^{\mathbb M}\to A^{\mathbb M}$ by finite local rules over a finite alphabet $A$, each of the following questions is undecidable:

1. Are $F$ and $G$ conjugate?
2. Is $F$ a factor of $G$ (is there a factor map from $G$ onto $F$)?
3. Is $F$ a subsystem of $G$ (is there an embedding of $F$ into $G$)?

Each question is also undecidable when the homomorphism is required to commute with the spatial shift. The two choices of $\mathbb M$ are separate decision problems.

## Depends on

- [Homomorphisms of cellular automata](homomorphisms.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Local rules on the one-sided full shift](one-sided-local-rules.md)
- [Cellular automata on $\mathbb{Z}^d$](../cellular-automata-on-z-d.md)

## Proof depends on

- [Entropy gap and zero-entropy conjugacy on the one-sided shift](one-sided-entropy-inseparability.md)
- [Entropy gap and zero-entropy conjugacy on the two-sided shift](two-sided-entropy-inseparability.md)
- [Entropy of a factor or subsystem](entropy-of-factors-and-subsystems.md)

## Sources

- J. Jalonen and J. Kari, “On the conjugacy problem of cellular automata,” *Information and Computation* 274 (2020), 104531, [doi:10.1016/j.ic.2020.104531](https://doi.org/10.1016/j.ic.2020.104531). Numbering in [arXiv:1906.00796v1](https://arxiv.org/abs/1906.00796v1): §4.1, Corollary 1 and the passage from the one-sided Theorem 2 to its two-sided variant; §6, opening paragraph, for the two-sided inseparability statement.
- J. Jalonen and J. Kari, “Conjugacy of One-Dimensional One-Sided Cellular Automata is Undecidable,” *SOFSEM 2018*, LNCS 10706, pp. 227–238, [doi:10.1007/978-3-319-73117-9_16](https://doi.org/10.1007/978-3-319-73117-9_16). [arXiv:1710.08111v1](https://arxiv.org/abs/1710.08111v1), §2, “Symbolic dynamics”: the directions of factor maps and embeddings.
