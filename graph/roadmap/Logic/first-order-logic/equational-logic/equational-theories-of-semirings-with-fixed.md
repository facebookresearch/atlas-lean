# Equational theories of semirings with fixed points are Σ⁰₁-complete

Every recursively enumerable equational theory of semirings with a fixed-point operator that extends a few basic axioms and is sound for the model of languages is $\Sigma^0_1$-complete; this covers Conway and Park μ-semirings and Chomsky algebras.

**μ-expressions.** Over a finite alphabet $\Sigma$ and a countable set of variables, μ-expressions are $e ::= 0 \mid 1 \mid a \mid x \mid e + f \mid e \cdot f \mid \mu x\, e$ with $a \in \Sigma$. In the *language model* $\mathcal{L}$, closed expressions denote languages over $\Sigma$: $0$, $1$, $a$ denote $\emptyset$, $\{\epsilon\}$, $\{a\}$, $+$ is union, $\cdot$ is concatenation, and $\mu x\, e(x)$ denotes the least fixed point $\bigcap\{A : e(A) \subseteq A\}$; these are exactly the context-free languages.

**Theories.** The equational theory $\mu\mathsf{S}$ consists of the semiring axioms for $(0, 1, +, \cdot)$ (associativity and commutativity of $+$ with unit $0$, associativity of $\cdot$ with unit $1$, $0$ absorbing, distributivity on both sides) and the fixed-point axiom $\mu x\, e(x) = e(\mu x\, e(x))$; it does not require least fixed points nor the congruence rule for $\mu$. $\mu\mathsf{S}_{\not 1}$ is the same without $1$ and the axioms mentioning it, and $\mathsf{idem}$ is the axiom $e + e = e$. A theory $\mathsf{U}$ is *sound for $\mathcal{L}$* if every equation it proves holds in $\mathcal{L}$ for all closed instances, with the usual equational reasoning of the [equational calculus](equational-calculus.md).

**Theorem (Das, De and Kuznetsov).**

1. Every recursively enumerable extension of $\mu\mathsf{S} + \mathsf{idem}$ that is sound for $\mathcal{L}$ is $\Sigma^0_1$-complete (Theorem 24).
2. Every recursively enumerable extension of $\mu\mathsf{S}_{\not 1}$ that is sound for $\mathcal{L}$ is $\Sigma^0_1$-complete (Theorem 37).

By the theorem, the equational theories of idempotent Conway μ-semirings, idempotent Park μ-semirings and Chomsky algebras are $\Sigma^0_1$-complete (Corollary 28), since all these theories are recursively enumerable and modelled by $\mathcal L$, and so are those of Conway μ-semirings and Park μ-semirings, also in their identity-free versions (Corollary 38, from Theorem 37).

The alphabet $\Sigma$ is the source's fixed finite alphabet, in which its reduction writes the configurations of Turing machines, so the theorem concerns an alphabet with at least two letters; over a one-letter alphabet every context-free language is regular and the source's reduction does not apply.

## Depends on

- [μ-expressions and their language model](mu-expressions-and-the-language-model.md)
- [Equational calculus](equational-calculus.md)
- [Context-free languages](../../../TheoryOfComputation/automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md)
- [The arithmetical class $\Sigma_n$](../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Many-one completeness for the recursively enumerable sets](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-complete.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [A recursively enumerable separator of an effectively inseparable pair of r.e. sets is $\Sigma^0_1$-complete](../../propositional-logic/intuitionistic-many-valued-and-substructural-logics/undecidable-substructural-calculi/commutative-action-logic/re-set-between-effectively-inseparable-sets-is-sigma-0-1-complete.md)
- [Recognizability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-recognizable-of-many-one-reducible.md)
- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)
- [$\Sigma_1$ is the class of recursively enumerable predicates](../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)

## Expansion

The proof uses effective inseparability. Productive context-free grammars have solutions in the basic theories, expressed by μ-expressions (via Bekić's lemma). For productive grammars, the set $\mathbf{R}$ of *regularly total* grammars (which contain productions $S \Rightarrow aYT$, $T \Rightarrow a$, $T \Rightarrow aT$ for all letters $a$, and for some $n > 0$ generate from $S$ all nonempty words of length at most $n+1$ and from $Y$ all words of length $n$) and the set of grammars that do not generate all nonempty words form an effectively inseparable pair (Theorem 20), by reduction from halting and looping of Turing machines, and any r.e. set separating an effectively inseparable pair is $\Sigma^0_1$-complete (Theorem 18). For a theory $\mathsf{U}$ as in the theorem, the productive grammars $G$ for which $\mathsf{U}$ proves that the solution $e^G_S$ of the start symbol contains all nonempty words separate the pair, since $\mathsf{U}$ is sound for $\mathcal{L}$ and contains the basic axioms; hence $\mathsf{U}$ is $\Sigma^0_1$-complete. Without idempotency, the expression $\mu x(e + \mu y(x + y))$ serves as an idempotent upper bound and interprets the idempotent argument. Inclusion of context-free languages is $\Pi^0_1$-complete, so no such theory proves all true inclusions.

Still to be stated and linked:

- Bekić-type solutions of the equations of productive context-free grammars by μ-expressions in the basic theories.
- Effective inseparability of regularly total and non-total productive context-free grammars (Theorem 20).
- For Theorem 24, a computable assignment of equations to grammars $G$ expressing that the start solution $e^G_S$ contains all nonempty words, with provability in $\mathsf U$ separating the regularly total grammars from the non-total ones.
- For Theorem 37, the idempotent upper bound $\mu x(e + \mu y(x + y))$ and the interpretation of the idempotent theory without a multiplicative identity.
- Recursive enumerability and soundness for the theories in Corollaries 28 and 38.
- The $\Pi^0_1$-completeness of context-free language inclusion beyond the [co-recognizability bound](../../../TheoryOfComputation/undecidable-problems/undecidable-problems-for-context-free-grammars/tm2-co-recognizable-language-le.md), and the failure of these theories to prove all true inclusions.

## Sources

- A. Das, A. De and S. L. Kuznetsov, "Undecidability for semirings with fixed points", in *11th International Conference on Formal Structures for Computation and Deduction (FSCD 2026)*, Leibniz International Proceedings in Informatics, Schloss Dagstuhl, 2026, article 15, doi:10.4230/LIPIcs.FSCD.2026.15; read as arXiv:2512.19401v1 ("Undecidability of theories of semirings with fixed points"), <https://arxiv.org/abs/2512.19401v1>: Section 2 (μ-expressions, the language model and the theories), Theorems 18, 20, 24 and 37, Corollaries 28 and 38 of arXiv:2512.19401v1.
