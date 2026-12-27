# Analytically locally compact spaces

Let $X$ be a topological space, let $\beta=(\beta_i)_{i\in\mathbb N}$ be a sequence of open subsets whose range contains the empty set and from which every open subset is a union, and let $K=(K_i)_{i\in\mathbb N}$ be a sequence of compact subsets of $X$. Here compact means that every cover by open subsets of $X$ has a finite subcover. Write $D_j$ for the finite set of positions of the $1$ digits in the binary expansion of $j$, starting at position $0$ at the least significant digit. The triple $(X,\beta,K)$ is analytically locally compact if each $\beta_i$ is a union of members of $K$ and the relation on $i,j\in\mathbb N$ given by

$$
K_i\subseteq\bigcup_{k\in D_j}\beta_k
$$

is definable without parameters in second-order arithmetic. This means definability by a formula with number variables over the nonnegative integers, set variables over all subsets of the nonnegative integers, and the usual addition, multiplication, equality, and number-in-set membership.

## Depends on

- [Topological space](../../../../Topology/topological-spaces/topological-space.md)

## Proof depends on

None.

## Sources

- O. Kudinov and V. Selivanov, "First Order Theories of Some Lattices of Open Sets", Logical Methods in Computer Science 13(3), paper 16 (2017), doi:10.23638/LMCS-13(3:16)2017, arXiv:1705.04564v3, Section 3.1, p. 7.
