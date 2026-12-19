# Computable Polish spaces

A computable Polish space consists of a complete separable metric space $(S,d)$ and an enumeration $(s_i)_{i\in\mathbb N}$ of a dense subset, the *ideal points*. The distances $d(s_i,s_j)$ must be computable uniformly in $i,j$: a single program given $i,j,k$ approximates the distance by a rational to within $2^{-k}$. The *ideal balls* are the open balls with ideal center and positive rational radius, enumerated using the enumerations of ideal points and rationals.

## Depends on

- [Represented spaces, problems and realizers](../../degrees-and-hierarchies/weihrauch-reducibility/represented-spaces-and-realizers.md)
- [Complete uniform space](../../../Topology/uniform-spaces/complete-space.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)

## Proof depends on

None.

## Sources

- N. L. Ackerman, C. E. Freer and D. M. Roy, [*On the Computability of Conditional Probability*](https://doi.org/10.1145/3321699), *Journal of the ACM* 66(3), Article 23 (2019); [arXiv:1005.3014v4](https://arxiv.org/abs/1005.3014v4), §§2.1–2.2, Definition 2.1.
