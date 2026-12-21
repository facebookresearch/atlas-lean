# Keys of a dependent pair list

In a dependent pair $(k,v)$, the first component $k$ is the key and the type of the value $v$ may depend on $k$. The keys of a list of such pairs are obtained by taking the first component of each pair, retaining the order and multiplicities of the keys.

## Sources

- Mathlib, [`List.keys`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/List/Sigma.lean#L47 "List.keys").
