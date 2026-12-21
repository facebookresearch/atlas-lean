# Maps from a root adjunction are determined by the coefficients and the root

Let $R$ be a commutative ring with identity, $p\in R[X]$ and $T$ a semiring with identity, not necessarily commutative. Write $j:R\to R[X]/(p)$ for the map taking each element to the class of its constant polynomial, and $u$ for the class of $X$.

If two unital homomorphisms $g,h:R[X]/(p)\to T$ satisfy $g\circ j=h\circ j$ and $g(u)=h(u)$, then $g=h$.

## Sources

- Mathlib, [equality of homomorphisms from a root adjunction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdjoinRoot.lean#L179 "AdjoinRoot.ringHom_ext").
