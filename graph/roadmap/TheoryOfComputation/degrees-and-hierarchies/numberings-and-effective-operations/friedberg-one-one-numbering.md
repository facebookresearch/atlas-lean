# Friedberg's one-one numbering theorem

There is a computable numbering of all partial computable functions in which every function occurs exactly once.

**Theorem (Friedberg, 1958).** There is a sequence $(\psi_e)_{e \in \mathbb{N}}$ of partial functions $\mathbb{N} \rightharpoonup \mathbb{N}$ such that $(e, n) \mapsto \psi_e(n)$ is partial computable, every partial computable function equals $\psi_e$ for some $e$, and $\psi_e \ne \psi_{e'}$ whenever $e \ne e'$. The same holds for numberings of the c.e. sets.

## Expansion

The numbering is built by a priority construction from a standard numbering $(\varphi_e)$: each $\varphi_e$ is followed by a sequence of candidate copies, and a copy is cancelled (and made to differ from all others by giving it a fresh finite function that is used nowhere else) whenever it is discovered to duplicate a function already represented by a higher-priority index. Each partial computable function keeps exactly one surviving copy because only finitely many higher-priority indices can interfere, and cancelled copies become distinct finite functions, each of which is itself represented exactly once.

Key unstated prerequisites needed before this node is ready for formalization:

- Uniform enumerations of graphs of partial computable functions
- Finite-injury priority arguments
- Bookkeeping that keeps cancelled copies pairwise distinct and still represented once

## Depends on

- [Rogers's fixed-point theorem for acceptable numberings](../../computability/rice-s-theorem-for-acceptable-numberings/acceptable-numbering-fixed-point.md)
- [Σ₁ is the class of recursively enumerable predicates](../arithmetical-hierarchy/sigma-one-eq-re.md)

## Proof depends on

- [Rogers's fixed-point theorem for acceptable numberings](../../computability/rice-s-theorem-for-acceptable-numberings/acceptable-numbering-fixed-point.md)
- [Σ₁ is the class of recursively enumerable predicates](../arithmetical-hierarchy/sigma-one-eq-re.md)

## Sources

- R. M. Friedberg, "Three theorems on recursive enumeration. I. Decomposition. II. Maximal set. III. Enumeration without duplication", *Journal of Symbolic Logic* 23 (1958), 309–316, [https://doi.org/10.2307/2964290](https://doi.org/10.2307/2964290) (Theorem III).
