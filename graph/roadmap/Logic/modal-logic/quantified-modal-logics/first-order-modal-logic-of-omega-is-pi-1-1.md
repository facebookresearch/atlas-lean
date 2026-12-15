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

- [Recurrent tilings reduce to satisfiability over omega](recurrent-tilings-reduce-to-satisfiability-over-omega.md)

## Expansion

- Prove that the recurrent $\mathbb N \times \mathbb N$ tiling problem is $\Sigma^1_1$-complete (used without proof in Rybakov-Shkatov, Section 3.1, citing Harel86 Theorem 6.4).
- Prove that there exists a recurrent tiling of $\mathbb N \times \mathbb N$ satisfying ($T_1$) through ($T_3$) if and only if $\langle \mathbb N, \leq \rangle \not\models \neg A'$ (Rybakov-Shkatov, Lemma 3.2).
- Prove that there exists a recurrent tiling of $\mathbb N \times \mathbb N$ satisfying ($T_1$) through ($T_3$) if and only if $\langle \mathbb N, \leq \rangle \not\models \neg A^*$ (Rybakov-Shkatov, Lemma 3.3).
- Prove that, for $R$ between $<$ and $\leq$ on $\mathbb N$, a recurrent tiling satisfying ($T_1$) through ($T_3$) exists if and only if $\langle \mathbb N, R \rangle \not\models \neg A^+$ (Rybakov-Shkatov, Lemma 4.1).

## Sources

- M. Rybakov and D. Shkatov, "Algorithmic properties of first-order modal logics of linear Kripke frames in restricted languages", *Journal of Logic and Computation* 31(5):1266–1288, 2021, doi:10.1093/logcom/exab030; read as arXiv:2105.11811v1, <https://arxiv.org/abs/2105.11811v1>, whose numbering is used here: Theorems 3.4, 4.2 and 4.4, Corollary 4.3, and Sections 3 and 4.
