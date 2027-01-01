# Diagonal differences span the multiplication kernel

Let $A\to B$ be a unital homomorphism of commutative rings. Give $B\otimes_A B$ the $B$-module structure from the first factor, so $c\cdot(u\otimes v)=cu\otimes v$ for $c,u,v\in B$. The kernel of the multiplication map $\mu:B\otimes_A B\to B$, $u\otimes v\mapsto uv$, is the following $B$-submodule:

$$
\operatorname{span}_B\{1\otimes b-b\otimes 1\mid b\in B\}=\ker\mu.
$$

## Sources

- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`KaehlerDifferential.submodule_span_range_eq_ideal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/Basic.lean#L103-L126).
