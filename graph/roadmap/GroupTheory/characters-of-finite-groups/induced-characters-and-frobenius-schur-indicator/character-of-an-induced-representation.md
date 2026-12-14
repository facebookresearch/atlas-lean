# Character of an induced representation

Let $G$ be a finite group, $H$ a subgroup, $k$ a field and $W$ a finite-dimensional representation of $H$ over $k$ with character $\chi_W$. Then for every $g \in G$ the character of the induced representation $\operatorname{Ind}_H^G W$ is

$$
\chi_{\operatorname{Ind}_H^G W}(g) = \sum_{\sigma \in H \backslash G,\ x_\sigma g x_\sigma^{-1} \in H} \chi_W(x_\sigma g x_\sigma^{-1}),
$$

where $x_\sigma$ represents the right coset $\sigma$. When $k$ is algebraically closed of characteristic $0$, the right side is the [induced class function](induced-class-function.md) of $\chi_W$. Etingof calls this the Mackey formula; that name is also used for the double-coset formula for restricting an induced representation, which is a different statement.

## Depends on

- [Coinduced (induced) representation](induced-representation.md), for $\operatorname{Ind}_H^G W$
- [Induced class function](induced-class-function.md), for the induced class function
- [Character of a representation](../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md), for characters
- [Characters are class functions](../irreducible-characters-and-class-functions/character-is-class-function.md), so that the induced class function of $\chi_W$ is defined

## Proof depends on

- [Coinduced (induced) representation](induced-representation.md), for the decomposition of $\operatorname{Ind}_H^G W$ into the subspaces of functions supported on single right cosets, which $g$ permutes

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, version of January 10, 2011, <https://math.mit.edu/~etingof/replect.pdf>, Theorem 4.32 (the Mackey formula) and its proof, pp. 55–56. (not read; unverified)
