# Oligomorphic relational structures

Let $M$ be a relational structure on a set $A$. Each relation symbol of arity $k\ge 0$ is interpreted as a subset of $A^k$. The automorphisms of $M$ are the permutations of $A$ that preserve and reflect every such relation.

The structure $M$ is *oligomorphic* if, for every integer $n\ge 0$, the action of its automorphism group on $A^n$ has finitely many [orbits](../../../../../../GroupTheory/permutation-groups/group-actions/orbits-stabilizers-and-blocks/the-orbit-equivalence-relation/same-orbit.md). Two tuples are in the same orbit when a single automorphism sends each coordinate of one to the corresponding coordinate of the other.

For $n=0$ there is just the empty tuple, even when $A$ is empty. For $n>0$ an empty $A$ gives no tuples.

## Sources

- B. Klin, S. Lasota and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies Deterministic, for Data Languages* (FoSSaCS 2021), §2.
