# Shapley's orientation of Lemke–Howson paths

In the Lemke–Howson graph of two nondegenerate bounded systems, the two half-edges at every degree-two node carry opposite signs, so the signs orient every path consistently. Hence the two endpoints of every Lemke–Howson path have opposite Shapley indices. For a nondegenerate bimatrix game with positive payoffs, the artificial equilibrium $(0, 0)$ is the endpoint of one path, the remaining equilibria are matched by paths in pairs of opposite index, and the number of equilibria of index $+1$ exceeds those of index $-1$ by one.

## Proof sketch

Pivoting in or out of a basis changes one column of one basis matrix; a determinant expansion shows that the sign flips exactly compensate the change of the leaving label, so consecutive half-edges along a path have opposite signs.

## Depends on

- [Shapley's index of a Lemke–Howson half-edge](shapleys-index-of-a-lemke-howson-half-edge.md)
- [Nash equilibria as completely labelled pairs of best response regions](completely-labelled-vertex-pairs-are-exactly-the-nash-equilibria.md)

## Proof depends on

- [Degree structure of the Lemke–Howson graph](degree-structure-of-the-lemke-howson-graph.md)

## Sources

- Lloyd S. Shapley, "A Note on the Lemke–Howson Algorithm", Pivoting and Extensions, Springer Berlin Heidelberg, 1974.
- Bernhard von Stengel, "Equilibrium Computation for Two-Player Games in Strategic and Extensive Form", Algorithmic Game Theory, Cambridge University Press, 2007.
