# Isomorphism as an orbit decision problem

An instance is a pair of strings $x=(x_0,x_1)$ specifying a universe $\Omega_x$ and a group $H_x$ acting on it. Write $\omega(z)$ for the object encoded by $z$; both $\omega(x_0)$ and $\omega(x_1)$ belong to $\Omega_x$. Write $h(w)$ for the image of $w$ under the permutation induced by $h$. The instance is a yes-instance exactly when some $h\in H_x$ sends $\omega(x_0)$ to $\omega(x_1)$. The inputs represent objects, not orbits: distinct objects can lie in the same orbit.

## Depends on

- [Action of a monoid or a group on a set](../../../../GroupTheory/permutation-groups/group-actions/group-action.md)
- [Orbit of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/orbit.md)

## Proof depends on

None.

## Sources

- E. Allender, J. A. Grochow, D. van Melkebeek, C. Moore and A. Morgan, [“Minimum Circuit Size, Graph Isomorphism, and Related Problems”](https://doi.org/10.1137/17M1157970), *SIAM Journal on Computing* 47(4), 2018, Definition 1.1 and §2.3 (Definition 1 in [arXiv v1](https://arxiv.org/abs/1710.09806v1)).
