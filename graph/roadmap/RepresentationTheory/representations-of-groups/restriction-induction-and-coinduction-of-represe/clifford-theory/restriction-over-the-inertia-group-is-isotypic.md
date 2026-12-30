# A simple inertia-group module restricts to copies of the fixed constituent

Let $N$ be a normal subgroup of a group $G$, let $k$ be a field, and let $W$ be a simple $k[N]$-module with [inertia group](inertia-group.md) $T = I_G(W)$. Let $S$ be a simple $k[T]$-module whose restriction to $N$ contains a submodule isomorphic to $W$. Then the restriction of $S$ to $N$ is a sum of submodules isomorphic to $W$, and every simple $k[N]$-submodule of $S$ is isomorphic to $W$.

## Depends on

- [Normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md)
- [Simple module over a ring](../../../../Algebra/modules/simple-module.md)
- [Inertia group of a module](inertia-group.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Submodule](../../../../Algebra/modules/submodule.md)

## Proof depends on

- [Sum of translates is completely reducible](sum-of-translates-completely-reducible.md)
- [A translate is isomorphic to the twisted module](translate-isomorphic-to-twist.md)

## Expansion

A good expansion first compares the statement with the proof of Theorem 3.3 of the paper of Szechtman cited below (§3, p. 5). It then states separately that $N$ is contained in $T$, that the $T$-translates of a copy of $W$ in $S$ are isomorphic to $W$ and add up to $S$, and that every simple submodule of a sum of copies of $W$ is isomorphic to $W$.

## Sources

- The main result is derived here.
- Fernando Szechtman, *Clifford theory for infinite dimensional modules*, [Communications in Algebra 45 (2017), 943–953](https://doi.org/10.1080/00927872.2016.1172604), author's version [arXiv:1504.07319v3](https://arxiv.org/abs/1504.07319v3), §3, proof of Theorem 3.3, p. 5 (not read; unverified).
