# Consistency of a generating set of transformations for fixed unit effect is undecidable

Let $u = (1, 0, \dots, 0)^\top \in \mathbb{Q}^{d+1}$ be fixed, with $d$ such that unboundedness of products of rational $d \times d$ matrices is undecidable. Let $\mathcal{T}_0 = \{T_1, \dots, T_K\}$ be a finite set of rational $(d+1) \times (d+1)$ matrices with $u^\top T_i = u^\top$ for each $i$. Then the problem, given $\mathcal{T}_0$, of deciding whether $\mathcal{T}_0$ is [consistent](generalized-probabilistic-theories.md) is undecidable. If unboundedness holds for $k$ matrices of dimension $d$, this holds with $K = k+1$ transformations on $\mathbb{R}^{d+1}$.

## Depends on

- [Generalized probabilistic theories and consistency of transformations](generalized-probabilistic-theories.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Bounded block transformations admit hypersphere completions](hypersphere-completion.md)
- [Interior balls in GPT state and effect spaces](interior-balls-of-gpt-state-spaces.md)

## Expansion

- Prove that given $k$ rational $d \times d$ matrices $M_1, \dots, M_k$, it is undecidable whether there is $\Lambda > 0$ with $\|M_w\| \le \Lambda$ for every word $w$, where $M_w = M_{i_L} \cdots M_{i_1}$ for $w = i_1, \dots, i_L$ and $\|\cdot\|$ is the spectral norm (used without proof in Massar, Section 3, citing Blondel and Tsitsiklis).

## Sources

- Serge Massar, "Undecidability of consistency of generalized probabilistic theories", *Physical Review A* 114(4):042201, 2026, doi:[10.1103/42zl-6wmw](https://doi.org/10.1103/42zl-6wmw). Numbering of the version read, arXiv:2603.07002v4: Theorem 3.
