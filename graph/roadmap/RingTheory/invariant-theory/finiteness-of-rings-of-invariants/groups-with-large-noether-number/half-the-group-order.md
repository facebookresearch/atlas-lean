# When the Noether number reaches half the group order

Let $G$ be a finite group. Let $F$ be a field of characteristic zero or of prime characteristic not dividing $|G|$. For a finite-dimensional $F$-representation $V$ of $G$, let $F[V]^G$ be the ring of invariant polynomials in $F[V]=\operatorname{Sym}_F(V^*)$. Write $\beta_F(G,V)$ for the least nonnegative integer $d$ such that the homogeneous invariants of degree at most $d$ generate this ring as an $F$-algebra. The Noether number $\beta_F(G)$ is the supremum of these bounds over all finite-dimensional $F$-representations of $G$.

The inequality

$$\beta_F(G)\ge \frac{|G|}{2}$$

holds if and only if at least one of the following conditions holds:

- There is a cyclic subgroup $H\le G$ with $[G:H]\le 2$.
- The group $G$ is isomorphic to $C_3\times C_3$, $C_2\times C_2\times C_2$, $A_4$, or $\widetilde A_4$.

Here $C_r$ denotes a cyclic group of order $r$, $A_4$ the alternating group on four letters, and $\widetilde A_4$ the binary tetrahedral group. Index one includes the case in which $G$ itself is cyclic.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md) and [Finitely generated algebra](../../../algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md), for generation over the fixed coefficient field.
- [Undergraduate ring theory: a reading guide](../../../commutative-rings/undergraduate-ring-theory-reading-guide.md), §1, for the characteristic of $F$ in the condition on $|G|$.
- [Semisimple representation](../../../../RepresentationTheory/representations-of-groups/semisimple-representations/semisimple-representation.md), for the underlying definition of a group representation $G\to\mathrm{GL}(V)$ over $F$; no semisimplicity hypothesis is imposed on $V$ here.
- [Fixed points of an action](../../../../GroupTheory/permutation-groups/group-actions/fixed-points-of-an-action.md), applied to the induced action on $F[V]$: the elements of $F[V]^G$ are the polynomials fixed by every $g\in G$.
- [Direct product of two groups](../../../../GroupTheory/group-basics/products-and-standard-examples/direct-product-of-groups.md), iterated for the three factors in $C_2\times C_2\times C_2$ and applied to the two factors in $C_3\times C_3$.
- [Cyclic group](../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md) and [Index of a subgroup](../../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md), for the index condition.
- [Alternating group on a finite set](../../../../GroupTheory/permutation-groups/symmetric-groups/alternating-group.md), on four letters for $A_4$.
- Cziszter–Domokos, §1.2 (v5, pp. 2–4), for the induced action on the symmetric algebra of the dual and the distinction between representation and group Noether numbers.

## Proof depends on

- The field-extension invariance recalled from Knop in §1.2 (v5, p. 4) allows the proof to use an algebraically closed field of the given characteristic.
- The proof uses the subgroup lower bound recalled from Schmid in §1.1, the subquotient and index estimates in §§1.2–1.3, and the bounds and computations in §§1.4–3, including those for the four exceptional groups.
- Theorem 4.1 (v5, p. 25) provides the group-theoretic alternatives to which these degree bounds are applied in the proof of Theorem 1.1.

## Expansion

Follow the cases in the proof of Theorem 1.1 (v5, pp. 28–29), distinguishing equality at the threshold from a strict upper bound below it.

## Related results

- [Invariant polynomial of a matrix group](../is-invariant.md), for polynomial invariance over the complex numbers.

## Sources

- K. Cziszter and M. Domokos, [*Groups with large Noether bound*](https://doi.org/10.5802/aif.2868), *Annales de l’Institut Fourier* **64** (2014), no. 3, 909–944. Locators are for the authors’ [arXiv:1105.0679v5](https://arxiv.org/pdf/1105.0679v5): Theorem 1.1, p. 2, proof pp. 28–29; the degree bounds are defined on pp. 1 and 3–4.
