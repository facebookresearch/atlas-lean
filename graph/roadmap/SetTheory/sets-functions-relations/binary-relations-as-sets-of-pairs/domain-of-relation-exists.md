# For every relation R, the collection {x : ∃y ((x, y) ∈ R)} is a set, a subset of ⋃⋃R given by separation

Let $R$ be a relation, that is, a set of ordered pairs $(x, y) = \{\{x\}, \{x, y\}\}$. Then there is exactly one set $D$ such that, for every $x$, $x \in D$ iff $(x, y) \in R$ for some $y$. Moreover $D \subseteq \bigcup\bigcup R$.

## Proof sketch

Suppose $(x, y) \in R$. By the Kuratowski definition of the ordered pair, $\{x\} \in (x, y)$, so $\{x\} \in \bigcup R$ by the union axiom. Since $x \in \{x\}$, the union axiom again gives $x \in \bigcup\bigcup R$. The subset axioms then supply the set $D = \{x \in \bigcup\bigcup R : \exists y\,((x, y) \in R)\}$, which has exactly the required members. The extensionality axiom shows that $D$ is unique.

## Expansion

A good expansion of this node links each result it uses: Axiom of union: for every set A there is a set ⋃A whose members are exactly the members of members of A; Axiom of extensionality: two sets with exactly the same members are equal; Axiom schema of separation.

## Depends on

- [Ordered pair of sets](../../axiomatic-set-theory/ordered-pair.md)
- [Binary relation as a set of ordered pairs](binary-relation.md)

## Sources

- Herbert B. Enderton, Elements of Set Theory, Academic Press, 1977.
