# Binding inequalities of a polyhedron

Let $d$ be a nonnegative integer and $K$ a finite set of row indices. For $a_k \in \mathbb R^d$ and $b_k \in \mathbb R$ indexed by $k \in K$, put

$$
C = \{z \in \mathbb R^d : a_k^\top z \le b_k \text{ for all } k \in K\}.
$$

The *binding subsystem* at $z \in C$ is the set of labels

$$
\beta(z) = \{k \in K : a_k^\top z = b_k\}.
$$

Labels index the given inequalities, not distinct faces. With no rows the label set is empty at every point; if $C$ is empty there is no point to label.

## Depends on

- [H-polyhedron](../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/h-polyhedron.md)

## Proof depends on

None (definition).

## Sources

- David Pritchard, [*The Lemke-Howson Algorithm*](https://ints.io/daveagp/co456/lemke-howson.pdf), CO 456 Game Theory, Notes 3, University of Waterloo, Fall 2008, §1, p. 2 (binding subsystem) and p. 3 (labels after Theorem 2).
- Michel X. Goemans, [*Linear Programming and Polyhedral Combinatorics*](https://math.mit.edu/~goemans/18433S09/polyhedral.pdf), MIT 18.433, Handout 6, February 20, 2009, Definition 3.2 and the index set in the proof of Theorem 3.6 (pp. 1, 7).
