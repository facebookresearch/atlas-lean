# The Schur functor attached to a symmetric-group representation

Let $n$ be a nonnegative integer and $\pi$ a representation of $S_n$ over a field $k$. The **Schur functor** associated to $\pi$ is the functor from $k$-vector spaces to $k$-vector spaces given by

$$
V\longmapsto \operatorname{Hom}_{S_n}(\pi,V^{\otimes n}).
$$

The Hom space consists of the $k$-linear maps intertwining the given action on $\pi$ with permutation of the tensor factors.

*Formalization note.* The declaration also fixes the functor on maps: a linear map $f : V \to W$ goes to $\varphi \mapsto f^{\otimes n} \circ \varphi$, from $\operatorname{Hom}_{S_n}(\pi, V^{\otimes n})$ to $\operatorname{Hom}_{S_n}(\pi, W^{\otimes n})$.

## Expansion

Statement prerequisites:

- [Functor](../../../CategoryTheory/categories-and-functors/functor.md)
- [Linear map](../../../Algebra/modules/linear-map.md)
- [Permutation action of the symmetric group on tensor powers](sym-action.md)

## Sources

- P. Etingof et al., [*Introduction to Representation Theory*](https://math.mit.edu/~etingof/reprbook.pdf), authors’ book copy, §7.2, Example 7.2.2(8), p. 184.
