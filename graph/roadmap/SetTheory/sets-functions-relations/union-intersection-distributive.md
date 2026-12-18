# Distributive laws for sets: A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) and A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C)

For all sets $A$, $B$, $C$: $A \cap (B \cup C) = (A \cap B) \cup (A \cap C)$ and $A \cup (B \cap C) = (A \cup B) \cap (A \cup C)$.

## Proof sketch

By the axiom of extensionality, it suffices to show that each pair of sides has the same members. By the definitions of union and intersection, $x \in A \cap (B \cup C)$ says that $x \in A$ and ($x \in B$ or $x \in C$). This is equivalent to ($x \in A$ and $x \in B$) or ($x \in A$ and $x \in C$), which says $x \in (A \cap B) \cup (A \cap C)$. The second law follows the same way, using distributivity of "or" over "and".

## Expansion

A good expansion of this node links each result it uses: Axiom of extensionality: two sets with exactly the same members are equal; Intersection ⋂A of a nonempty set A of sets: the set, given by separation, of all elements belonging to every member of A.

## Depends on

- [Union A ∪ B of two sets: the set whose members are exactly the members of A or of B](union-of-two-sets.md)

## Sources

- Herbert B. Enderton, Elements of Set Theory, Academic Press, 1977.
