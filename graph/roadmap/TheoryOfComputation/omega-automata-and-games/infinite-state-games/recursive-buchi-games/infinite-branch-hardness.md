# Testing for a branch in a nonempty recursive tree is Σ¹₁-hard under computable many-one reductions

For every lightface $\Sigma^1_1$ set $A\subseteq\mathbb N$ there is a total computable function taking $x$ to a presentation of a **nonempty** recursive tree $T_x$ such that $x\in A$ if and only if $T_x$ has an infinite branch. The empty sequence is the root on every input, including when $T_x$ has no infinite branch. A presentation gives machines for the nodes and the child relation. Neither the branching nor the branch is restricted: the tree need not be finitely branching and the branch need not be computable. The reduction need not be injective.

## Depends on

- [Branches of recursive trees](recursive-tree-branches.md)
- [Analytical hierarchy](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

None.

## Sources

- W. Dean, [“Recursive Functions”](https://plato.stanford.edu/archives/win2023/entries/recursive-functions/#AnalHier), *Stanford Encyclopedia of Philosophy*, Winter 2023, §3.6.2, Propositions 3.11–3.12 and the tree constructed between them. For the $\Pi^1_1$ complement of $A$, a string belongs to the tree when every **proper** prefix fails the computable test. This includes the empty sequence. An infinite path witnesses nonmembership in the complement.
- M. Hutagalung, N. Hundeshagen, D. Kuske, M. Lange and É. Lozes, [“Multi-Buffer Simulations for Trace Language Inclusion”](https://doi.org/10.4204/EPTCS.226.15), *EPTCS* **226** (2016), §4, p. 218, first sentence of the proof of Theorem 6, crediting S. C. Kleene, [“Recursive predicates and quantifiers”](https://doi.org/10.1090/S0002-9947-1943-0007371-8), *Transactions of the AMS* **53** (1943), 41–73.
- A. W. Miller, [*Lecture Notes in Recursion Theory*](https://people.math.wisc.edu/~awmille1/old/m773-07/recthy.pdf), December 3, 2008, §44, Definition 44.1 (the recursive-predicate normal form with a number parameter) and Definition 44.6 (branches).
