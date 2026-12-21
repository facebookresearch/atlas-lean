# Tensoring a flat algebra map on the left

Let $R\to S\to T$ be unital maps of commutative rings, with the $R$-algebra structure on $T$ given by their composite. Let $B,D$ be commutative unital $R$-algebras and $f:B\to D$ an $R$-algebra map. If $D$ is flat over $B$ via $f$, then the $S$-algebra map

$$
\mathrm{id}_T\otimes_R f:T\otimes_R B\longrightarrow T\otimes_R D,\qquad t\otimes b\longmapsto t\otimes f(b)
$$

is flat as a ring homomorphism. Both $S$-actions use the first factor. There is no flatness assumption on $T$ over $R$.

## Sources

- The Mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`RingHom.Flat.lTensor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RingHom/Flat.lean#L142) in `Mathlib.RingTheory.RingHom.Flat`.
