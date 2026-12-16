# Consistency of a finite set of GPT transformations is undecidable

No algorithm decides whether a given finite set of rational normalization-preserving linear maps can be added as transformations to some generalized probabilistic theory without producing negative probabilities.

**Theorem (Massar).** The following problem is undecidable: given $d \ge 0$, a rational unit effect $u \in \mathbb{Q}^{d+1}$ and a finite set $\mathcal{T}_0 = \{T_1, \dots, T_K\}$ of rational $(d+1) \times (d+1)$ matrices with $u^\top T_i = u^\top$ for every $i$, decide whether $\mathcal{T}_0$ is [consistent](generalized-probabilistic-theories.md), that is, whether some single-party GPT $(\mathcal{S}_0, \mathcal{E}_0)$ with full-dimensional state and effect spaces makes $(\mathcal{S}_0, \mathcal{E}_0, \mathcal{T}_0)$ consistent (Theorem 3 of the source, whose proof uses $u = (1, 0, \dots, 0)^\top$ in the dimension that the matrices set). The dimension is part of the input: for $d = 0$ every instance is consistent, so the problem for one fixed small dimension can be decidable.

The source remarks that if unboundedness of matrix products is undecidable for $k$ matrices of dimension $d$, the theorem holds already for $K = k + 1$ transformations on $\mathbb{R}^{d+1}$. It also proves that, given in addition a finitely described single-party GPT $(\mathcal{S}_0, \mathcal{E}_0)$ and promised that $\mathcal{T}_0$ is consistent, it is undecidable whether the triple $(\mathcal{S}_0, \mathcal{E}_0, \mathcal{T}_0)$ is consistent (Theorem 4), and it proves analogous statements for translation-invariant multipartite theories (Theorems 5 and 6).

## Depends on

- [Generalized probabilistic theories and consistency of transformations](generalized-probabilistic-theories.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Interior balls in GPT state and effect spaces](interior-balls-of-gpt-state-spaces.md)
- [Bounded block transformations admit hypersphere completions](hypersphere-completion.md)

## Expansion

- Prove that given integers $k, d \ge 1$ and rational $d \times d$ matrices $M_1, \dots, M_k$, it is undecidable whether there is $\Lambda > 0$ with $\|M_w\| \le \Lambda$ for every word $w$, where $M_w = M_{i_L} \cdots M_{i_1}$ for $w = i_1, \dots, i_L$ and $\|\cdot\|$ is the spectral norm (used without proof in Massar, 2026, Theorem 2, citing V. D. Blondel and J. N. Tsitsiklis, *The boundedness of all products of a pair of matrices is undecidable*, 2000).

## Sources

- Serge Massar, "Undecidability of consistency of generalized probabilistic theories", *Physical Review A* 114(4):042201, 2026, doi:[10.1103/42zl-6wmw](https://doi.org/10.1103/42zl-6wmw). Numbering of the version read, arXiv:2603.07002v4: Theorem 3, Theorem 4, Theorems 5 and 6, Theorem 2 and Section IV.B.
