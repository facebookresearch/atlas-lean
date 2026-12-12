# Averaging onto compactly supported functions on the quotient

Let $G$ be a locally compact Hausdorff group with a countable basis of open sets, $H$ a closed subgroup with a right Haar measure $dh$, and $H\backslash G$ the space of right cosets $Hg$ with the quotient topology. For $f \in C_c(G)$ the function

$$
\alpha(f)(Hg) = \int_H f(hg)\, dh
$$

is well defined on $H\backslash G$, continuous and compactly supported, and the averaging map $\alpha : C_c(G) \to C_c(H\backslash G)$ is onto: every continuous compactly supported function on $H\backslash G$ is $\alpha(F)$ for some $F \in C_c(G)$.

## Depends on

- [Haar measure](is-haar-measure.md), for the right Haar measure $dh$

## Proof depends on

- [Existence of Haar measure](existence-and-uniqueness-of-haar-measure/is-haar-measure-haar-measure.md), for the right Haar measure on $H$

## Sources

- P. Garrett, "Unitary representations of topological groups", notes, 3 August 2014, <https://www-users.cse.umn.edu/~garrett/m/repns/notes_2014-15/06a_unitary_of_top.pdf>: §4, the definition of the averaging map before Lemma [4.0.5] and Lemma [4.0.5], p. 7, for locally compact Hausdorff countably based groups (standing assumption, p. 1 and p. 5). The proof lifts a compact set of cosets to a compact set of $G$ and divides by the average of a cutoff function equal to $1$ near it.
