# Modified Kleene sets restricted to a column-hitting RE set are effectively inseparable

Let $\mathsf{Km}_0$ and $\mathsf{Km}_1$ be the [modified Kleene inseparable sets](kleene-modified-inseparable-sets.md), with pairing bijection $\langle \cdot, \cdot \rangle$. Suppose $\mathcal{Z} \subseteq \mathbb{N}$ is a recursively enumerable set (its membership predicate is [recognizable by a multi-stack machine](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)) such that for every $m \in \mathbb{N}$ there exists $n \in \mathbb{N}$ with $\langle n, m \rangle \in \mathcal{Z}$. Then $\mathsf{Km}_0 \cap \mathcal{Z}$ and $\mathsf{Km}_1 \cap \mathcal{Z}$ are [effectively inseparable sets](../../../../../propositional-logic/intuitionistic-many-valued-and-substructural-logics/undecidable-substructural-calculi/commutative-action-logic/effectively-inseparable-sets.md) (with respect to the enumeration $(W_u)_{u \in \mathbb{N}}$ fixed on that page).

In particular, the statement includes the case $\mathcal{Z} = \mathbb{N}$.

## Depends on

- [Modified Kleene inseparable sets](kleene-modified-inseparable-sets.md)
- [Effectively inseparable sets](../../../../../propositional-logic/intuitionistic-many-valued-and-substructural-logics/undecidable-substructural-calculi/commutative-action-logic/effectively-inseparable-sets.md)
- [Recognizability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Parametrized s-m-n theorem](../../../../../../TheoryOfComputation/computability/exists-computable-code.md)

## Informally uses

- [Modified Kleene sets diagonalize every recursive set](kleene-modified-sets-diagonalize-recursive-sets.md)

## Sources

- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, <https://doi.org/10.1007/s00153-024-00911-y>; read in the publisher's open-access PDF, with its page numbers: Section 7, Lemma 43 and its proof, p. 557.
