# The power set of a set X is a Boolean algebra under union, intersection and complement relative to X, with 0 = ∅ and 1 = X

Let $X$ be a set and order $\mathcal P(X)$ by inclusion. Then $(\mathcal P(X); \cup, \cap, X \setminus -, \emptyset, X)$ is a Boolean algebra. In it, the join of $A$ and $B$ is $A \cup B$ and their meet is $A \cap B$. The least element is $\emptyset$, the greatest element is $X$, and the complement of $A$ is $X \setminus A$.

## Proof sketch

Under inclusion, $A \cup B$ is the least subset of $X$ containing both $A$ and $B$, and $A \cap B$ is the greatest subset contained in both. So $\mathcal P(X)$ is a lattice with these as join and meet. It is a bounded lattice with bounds $\emptyset$ and $X$, and it is a distributive lattice by the distributive laws for union and intersection of sets. Since $A \cap (X \setminus A) = \emptyset$ and $A \cup (X \setminus A) = X$, the set $X \setminus A$ is a complement of $A$. By uniqueness of complements in a bounded distributive lattice, it is the complement $A'$.

## Expansion

A good expansion of this node links each result it uses: Intersection ⋂A of a nonempty set A of sets: the set, given by separation, of all elements belonging to every member of A.

## Depends on

- [Boolean algebra](boolean-algebra.md)
- [Power set of a subset of a fixed set](../../SetTheory/sets-functions-relations/power-set.md)
- [Union A ∪ B of two sets: the set whose members are exactly the members of A or of B](../../SetTheory/sets-functions-relations/union-of-two-sets.md)

## Proof depends on

- [Bounded lattice: a lattice with a least element 0 and a greatest element 1](bounded-lattice.md)
- [Distributive lattice: a lattice in which x ∧ (y ∨ z) = (x ∧ y) ∨ (x ∧ z) for all x, y, z](distributive-lattice.md)
- [Complements in a bounded distributive lattice are unique](distributive-lattice-complement-unique.md)
- [Complement of an element a in a bounded lattice: an element b with a ∧ b = 0 and a ∨ b = 1](lattice-complement.md)
- [Lattice: an ordered set in which every two elements have a join and a meet](lattice-order.md)
- [Distributive laws for sets: A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) and A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C)](../../SetTheory/sets-functions-relations/union-intersection-distributive.md)

## Sources

- B. A. Davey and H. A. Priestley, Introduction to Lattices and Order, 2nd edition, Cambridge University Press, 2002.
