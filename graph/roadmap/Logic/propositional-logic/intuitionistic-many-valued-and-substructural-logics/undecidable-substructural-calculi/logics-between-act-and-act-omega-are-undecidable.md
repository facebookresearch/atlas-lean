# Logics between action logic and infinitary action logic are undecidable

Every set of sequents that contains all theorems of action logic and is contained in infinitary action logic is undecidable. In particular action logic, the inequational theory of residuated Kleene lattices, is undecidable, which answers a question of Kozen.

**Theorem (Kuznetsov).** Let $\mathcal{L}$ be a set of sequents in the language of [action logic](action-logic-and-infinitary-action-logic.md) such that $\mathbf{ACT} \subseteq \mathcal{L} \subseteq \mathbf{ACT}_\omega$. Then membership in $\mathcal{L}$ is undecidable. In particular $\mathbf{ACT}$ itself is undecidable (Corollary 1 of the source).

The source also proves the same for the fragments without $\wedge$ and without $\vee$ (Theorems 6 and 7) and for every logic between $\mathbf{ACT}$ and the distributive version of $\mathbf{ACT}_\omega$ (Theorem 9); these are separate statements. Without the Kleene star the logic, the multiplicative-additive Lambek calculus, is decidable and PSPACE-complete, and the logic of Kleene algebras (with $\cdot$, $\vee$ and ${}^*$ only) is PSPACE-complete; these boundaries are recalled in the source from other work.

## Depends on

- [Action logic and infinitary action logic](action-logic-and-infinitary-action-logic.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Recursive inseparability](../../../model-theory/undecidable-theories/recursively-inseparable.md): disjointness and the absence of a decidable separator for two sets of natural numbers.
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md): closure of decidability under computable preimages for types with primitive recursive encodings.
- [Syntactic inclusion of ACT in ACTω](act-subset-omega.md): the upper bound $\mathbf{ACT} \subseteq \mathbf{ACT}_\omega$ for the corollary.

## Expansion

Two results remain for a common coding of deterministic Turing machine–input pairs $(M, x)$ by natural numbers:

- Recursive inseparability of $\mathcal{C}$, the set of codes for which $M$ enters a fixed trivial cycle on $x$, and $\mathcal{H}$, the set of codes for which $M$ halts on $x$.
- A computable map from pair codes to sequents $S(M, x)$ such that $S(M, x)$ is derivable in $\mathbf{ACT}$ whenever $M$ enters the fixed trivial cycle on $x$, and $S(M, x)$ is not derivable in $\mathbf{ACT}_\omega$ whenever $M$ halts on $x$.

## Sources

- S. Kuznetsov, "Action logic is undecidable", *ACM Transactions on Computational Logic* 22(2):1–26, 2021, doi:10.1145/3445810; read as arXiv:1912.11273v1, <https://arxiv.org/abs/1912.11273v1>: Theorem 2 and Corollary 1 of arXiv:1912.11273v1 and their proof in Section 2.
