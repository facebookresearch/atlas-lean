# First-order modal logics of (ℕ, ≤) and (ℕ, <) are Π¹₁-hard with two variables

The first-order modal logics of the natural numbers with $\leq$ or $<$, with expanding or constant domains, are $\Pi^1_1$-hard and therefore not recursively enumerable, already for formulas with two individual variables, one monadic predicate letter and one proposition letter.

**Theorem (Rybakov and Shkatov).** Consider [first-order modal logics of single frames](first-order-modal-logics-of-linear-frames.md) in the language with two individual variables, one monadic predicate letter and one proposition letter.

1. Let $R$ be a binary relation on $\mathbb{N}$ with $< \;\subseteq R \subseteq\; \leq$, and let $L$ be a logic with $\mathbf{L}(\mathbb{N}, R) \subseteq L \subseteq \mathbf{L}_c(\mathbb{N}, R)$. Then satisfiability for $L$ is $\Sigma^1_1$-hard (Theorem 4.2); in particular this holds for $\mathbf{L}(\mathbb{N}, \leq)$ (Theorem 3.4) and for $\mathbf{L}_c(\mathbb{N}, \leq)$, $\mathbf{L}(\mathbb{N}, <)$ and $\mathbf{L}_c(\mathbb{N}, <)$ (Corollary 4.3).
2. Let $\alpha = \omega \cdot m + k$ with $1 \leq m < \omega$ and $k < \omega$, and let $R$ be a relation on $\alpha$ between $<$ and $\leq$. Then satisfiability for $\mathbf{L}(\alpha, R)$ is $\Sigma^1_1$-hard (Theorem 4.4).

Since $\varphi$ is satisfiable exactly when $\neg\varphi \notin L$, each such logic is $\Pi^1_1$-hard, hence not recursively enumerable.

## Depends on

- [First-order modal logics of single Kripke frames](first-order-modal-logics-of-linear-frames.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Recurrent tiling problem](recurrent-tiling-problem.md)
- [Recurrent tilings reduce to satisfiability over omega](recurrent-tilings-reduce-to-satisfiability-over-omega.md)

## Expansion

- Prove that the [recurrent tiling problem](recurrent-tiling-problem.md) is $\Sigma^1_1$-complete (used without proof in Rybakov and Shkatov, 2021, arXiv:2105.11811v1, Section 3.1, citing D. Harel, *Effective transformations on infinite trees, with applications to high undecidability, dominoes, and fairness*, 1986, Theorem 6.4).
- Prove that there is a formula $A'$, computable from $T$ and $t_0$, with two individual variables, monadic predicate letters and one proposition letter and no binary predicate letter, such that a recurrent tiling satisfying ($T_1$) through ($T_3$) exists if and only if $A'$ is satisfiable in a model over $\langle \mathbb N, \leq \rangle$ (Rybakov and Shkatov, 2021, arXiv:2105.11811v1, Lemma 3.2).
- Prove that there is a formula $A^\ast$, computable from $T$ and $t_0$, with two individual variables, one monadic predicate letter and one proposition letter, such that a recurrent tiling satisfying ($T_1$) through ($T_3$) exists if and only if $A^\ast$ is satisfiable in a model over $\langle \mathbb N, \leq \rangle$ (Rybakov and Shkatov, 2021, arXiv:2105.11811v1, Lemma 3.3).
- Prove that, for every binary relation $R$ on $\mathbb N$ with $< \;\subseteq R \subseteq\; \leq$, there is a formula $A^+$, computable from $T$ and $t_0$, with two individual variables, one monadic predicate letter and one proposition letter, such that a recurrent tiling satisfying ($T_1$) through ($T_3$) exists if and only if $A^+$ is satisfiable in a model over $\langle \mathbb N, R \rangle$, and such that if a recurrent tiling satisfying ($T_1$) through ($T_3$) exists then $A^+$ is satisfiable in a constant-domain model over $\langle \mathbb N, R \rangle$ (stated without proof in Rybakov and Shkatov, 2021, arXiv:2105.11811v1, Lemma 4.1).
- Prove that, for $\alpha = \omega \cdot m + k$ with $1 \leq m < \omega$ and $k < \omega$ and every binary relation $R$ on $\alpha$ with $< \;\subseteq R \subseteq\; \leq$, there is a formula $A^\bullet$, computable from $T$ and $t_0$, with two individual variables, one monadic predicate letter and one proposition letter, such that a recurrent tiling satisfying ($T_1$) through ($T_3$) exists if and only if $A^\bullet$ is satisfiable in a model over $\langle \alpha, R \rangle$ (stated without proof in Rybakov and Shkatov, 2021, arXiv:2105.11811v1, proof of Theorem 4.4).

## Sources

- M. Rybakov and D. Shkatov, "Algorithmic properties of first-order modal logics of linear Kripke frames in restricted languages", *Journal of Logic and Computation* 31(5):1266–1288, 2021, doi:10.1093/logcom/exab030; read as arXiv:2105.11811v1, <https://arxiv.org/abs/2105.11811v1>, whose numbering is used here: Theorems 3.4, 4.2 and 4.4, Corollary 4.3, and Sections 3 and 4.
- D. Harel, "Effective transformations on infinite trees, with applications to high undecidability, dominoes, and fairness", *Journal of the ACM* 33(1), pp. 224–248, 1986, Theorem 6.4.
- arXiv:2105.11811v1 (2021), read; published as M. Rybakov and D. Shkatov, *Journal of Logic and Computation* 31(5), pp. 1266–1288, 2021.
