# Recursively enumerable logics between action logic and infinitary action logic are Σ⁰₁-complete

If a set of sequents lies between action logic and infinitary action logic and is recursively enumerable, it is $\Sigma^0_1$-complete. In particular action logic is $\Sigma^0_1$-complete.

**Theorem (Kuznetsov).** Let $\mathcal{L}$ be a set of sequents in the language of [action logic](action-logic-and-infinitary-action-logic.md) with $\mathbf{ACT} \subseteq \mathcal{L} \subseteq \mathbf{ACT}_\omega$. If $\mathcal{L}$ is recursively enumerable, then $\mathcal{L}$ is [$\Sigma^0_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)-complete: every recursively enumerable set many-one reduces to it. In particular $\mathbf{ACT}$ is $\Sigma^0_1$-complete.

Since $\mathbf{ACT}_\omega$ is $\Pi^0_1$-complete (Buszkowski and Palka), the hypothesis that $\mathcal{L}$ is recursively enumerable cannot be dropped.

## Depends on

- [Action logic and infinitary action logic](action-logic-and-infinitary-action-logic.md)
- [The arithmetical class $\Sigma_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Logics between action logic and infinitary action logic are undecidable](logics-between-act-and-act-omega-are-undecidable.md)
- [Myhill's characterization of creative sets](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/myhill-s-characterization-of-creative-sets.md)
- [Effectively inseparable sets](commutative-action-logic/effectively-inseparable-sets.md): the definition for sets of natural numbers, with recursively enumerable supersets indexed by 3-counter machines.
- [Completeness of recursively enumerable separators](commutative-action-logic/re-set-between-effectively-inseparable-sets-is-sigma-0-1-complete.md): many-one completeness of every recursively enumerable separator of two recursively enumerable, effectively inseparable sets.

## Expansion

A good expansion still needs the following results:

- Recursive enumerability and effective inseparability of two sets of codes of deterministic Turing machine–input pairs: $\mathcal{C}$ for entry into the fixed trivial cycle and $\mathcal{H}$ for halting.
- Existence of a total computable map $S$ from $\mathbb{N}$ to sequents with $S(\mathcal{C}) \subseteq \mathbf{ACT}$ and $S(\mathcal{H}) \cap \mathbf{ACT}_\omega = \varnothing$.
- Recursive enumerability of $\mathbf{ACT}$.

## Sources

- S. Kuznetsov, "Action logic is undecidable", *ACM Transactions on Computational Logic* 22(2):1–26, 2021, doi:10.1145/3445810; read as arXiv:1912.11273v1, <https://arxiv.org/abs/1912.11273v1>: Theorem 4 of arXiv:1912.11273v1 and Section 3.
