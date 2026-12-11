# Branches of recursive trees

A tree on $\mathbb N$ is a prefix-closed set $T\subseteq\mathbb N^{<\mathbb N}$ of finite sequences of natural numbers. It is recursive if membership in $T$ is decidable on codes of finite sequences. In a nonempty tree the root is the empty sequence; the children of a node are its one-term extensions in $T$. Branching is not required to be finite.

An infinite branch is a function $b:\mathbb N\to\mathbb N$ with $b\mathbin{\upharpoonright}n\in T$ for every $n\in\mathbb N$, where $b\mathbin{\upharpoonright}n$ denotes the first $n$ entries of $b$. A tree is well-founded if it has no infinite branch. The decision problem asks about the existence of a branch, not the existence of a computable branch.

## Depends on

- [Decidability by Turing machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- A. W. Miller, [*Lecture Notes in Recursion Theory*](https://people.math.wisc.edu/~awmille1/old/m773-07/recthy.pdf), December 3, 2008, §44, Definitions 44.1, 44.6 and 44.13 (recursive predicates on finite sequences, branches and well-founded trees).
- M. Hutagalung, N. Hundeshagen, D. Kuske, M. Lange and É. Lozes, [“Multi-Buffer Simulations for Trace Language Inclusion”](https://doi.org/10.4204/EPTCS.226.15), *EPTCS* **226** (2016), §4, proof of Theorem 6, p. 218 (recursive trees presented by their nodes and edges).
