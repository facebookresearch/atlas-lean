# Kassabov's uniform bounded-degree expanders for alternating and symmetric groups

There exist absolute constants $k \in \mathbb{N}$ and $\varepsilon > 0$ such that every alternating group $A_n$ and symmetric group $S_n$ ($n \ge 5$) admits a symmetric generating set of size at most $k$ with Kazhdan constant at least $\varepsilon$.

There exist universal constants $k \in \mathbb{N}$ and $\varepsilon > 0$ (independent of $n$) such that for every integer $n \ge 5$, each of the alternating group $A_n$ and the symmetric group $S_n$ possesses a symmetric generating set $T \subseteq G \setminus \{1\}$ of cardinality $|T| \le k$ whose Kazhdan constant satisfies

$$\kappa(G, T) \ge \varepsilon.$$

## Depends on

- [Kazhdan constant of a finite group with respect to a subset](kazhdan-constant-of-a-finite-group.md)
- [Alternating group on a finite set](../../permutation-groups/symmetric-groups/alternating-group.md)

## Proof depends on


- [Kazhdan constant of a finite group with respect to a subset](kazhdan-constant-of-a-finite-group.md)
- [Two-sided equivalence between Kazhdan constant and Cayley spectral gap](kazhdan-constant-spectral-gap-equivalence.md)
- [Alternating group on a finite set](../../permutation-groups/symmetric-groups/alternating-group.md)
- [The alternating group on a finite set with at least five elements is simple](../../permutation-groups/symmetric-groups/simplicity-of-alternating-groups/alternating-group-simple.md)
- [Bounded ring generation for Kassabov's product of matrix rings](kassabov-cube-product-ring-generators.md)
- [Kassabov's coordinate-line embeddings into an alternating group](kassabov-cube-line-embeddings.md)
- [Passing a Kazhdan bound from the alternating group to the symmetric group](kazhdan-bound-adjoining-transposition.md)

## Expansion

1. **Elementary linear groups.** The product-ring generator bound controls the number of coefficients needed for the elementary generators. Separate the construction of the bounded generating set of involutions from the uniform Kazhdan estimate for the finite groups $\mathrm{EL}_3(R)$, which uses relative property $(T)$ and bounded elementary generation. Distinguish this estimate from Kazhdan bounds for $\mathrm{EL}_d(R)$ over finitely generated rings more generally. A property $(\tau)$ bound for $\mathrm{SL}_d(\mathbb F_q[x_1,\ldots,x_m])$ requires a separate argument: Kassabov's commutative universal-lattice theorem states its estimate over integer polynomial rings.
2. **Cube degrees.** For an integer $s>6$, put $K=2^{3s}-1$. In Kassabov's construction each of the six coordinate directions gives an embedding of $\mathrm{SL}_{3s}(\mathbb F_2)^{K^5}$ into $A_{K^6}$. The action of $\mathrm{SL}_3(\mathbb F_{2^s})$ on the nonzero vectors of $\mathbb F_{2^s}^3$ uses a different line group; a cube-degree Kazhdan estimate with those factors needs a separate argument. For Kassabov's choice of factors, isolate the cyclic line-shift subgroups, the uniform Kazhdan bound for the union of their six images (including the character and tuple-mixing estimates), and the transfer of that bound to a bounded generating set of $A_{K^6}$.
3. **General degrees.** State the bounded-overlap factorization of $A_n$ into embedded copies of a nearby $A_{K^6}$, quantify the number of factors, and use the uniform product length to transfer the Kazhdan bound to the union of the embedded generating sets. Treat the finitely many smaller degrees separately and take the minimum of their positive constants and the uniform large-degree bound.

## Sources

- M. Kassabov, *Symmetric groups and expander graphs*, Invent. Math. 170(2) (2007), 327–354, Theorem 1, [DOI: 10.1007/s00222-007-0065-y](https://doi.org/10.1007/s00222-007-0065-y).
- M. Kassabov, *Universal lattices and unbounded rank expanders*, Invent. Math. 170(2) (2007), 297–326, [DOI: 10.1007/s00222-007-0064-z](https://doi.org/10.1007/s00222-007-0064-z).
