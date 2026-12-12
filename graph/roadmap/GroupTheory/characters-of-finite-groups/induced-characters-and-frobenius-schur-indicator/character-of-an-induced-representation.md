# Character of an induced representation

Let $G$ be a group, $H$ a subgroup of finite index, $k$ a field and $W$ a finite-dimensional representation of $H$ over $k$ with [character](../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md) $\chi_W$. Write $\operatorname{Ind}_H^G W = k[G] \otimes_{k[H]} W$ for Mathlib's tensor-product induced representation, `Representation.ind` along the inclusion $H \to G$. Then for every $g \in G$,

$$
\chi_{\operatorname{Ind}_H^G W}(g) = \sum_{\sigma \in H \backslash G,\ x_\sigma g x_\sigma^{-1} \in H} \chi_W(x_\sigma g x_\sigma^{-1}),
$$

where $\sigma$ is a [right coset](../brauer-s-splitting-field-theorem/right-cosets.md) $Hx_\sigma$ and $x_\sigma$ is its [chosen representative](../brauer-s-splitting-field-theorem/coset-rep.md).

## Remarks

For finite-index $H$, the tensor-product induced representation is [isomorphic to the coinduced function model](../brauer-s-splitting-field-theorem/ind-equiv-coind.md).

When $G$ is finite and $k$ is algebraically closed of characteristic $0$, the right side is the [induced class function](induced-class-function.md) of $\chi_W$. Etingof calls this the Mackey formula; that name is also used for the double-coset formula for restricting an induced representation, which is a different statement.

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, version of January 10, 2011, <https://math.mit.edu/~etingof/replect.pdf>, Theorem 4.32 (the Mackey formula) and its proof, pp. 55–56.
