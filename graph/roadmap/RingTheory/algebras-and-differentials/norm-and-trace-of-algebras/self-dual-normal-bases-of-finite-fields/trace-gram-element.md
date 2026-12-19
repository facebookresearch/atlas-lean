# The trace Gram element of a normal generator

Let $\alpha$ generate a normal basis of $L=\mathbb F_{q^n}$ over $k=\mathbb F_q$, and let $G=\langle\phi\rangle$ with $\phi(x)=x^q$. Define

$$R_\alpha=\sum_{g\in G}\operatorname{Tr}_{L/k}\!\bigl(\alpha g(\alpha)\bigr)g\ \in k[G].$$

Then $C_{R_\alpha}$ is the Gram matrix with entry $\operatorname{Tr}_{L/k}(\phi^i(\alpha)\phi^j(\alpha))$ in row $i$, column $j$. This matrix is invertible, so $R_\alpha$ is a unit. Self-duality of the starting normal basis is **not** needed.

## Depends on

- [Normal basis theorem for finite fields](../../../../Combinatorics/elementary-enumeration/necklaces-over-a-group-with-identity-product/exists-normal-basis-finite-field.md)
- [The Frobenius group algebra and its involution](frobenius-algebra-action.md)
- [Cyclic coefficient multiplication and transposition](circulants-and-involution.md)
- [The trace form is invariant under algebra isomorphisms](../../tale-algebras-and-the-trace-form/trace-form-apply-of-alg-equiv.md)
- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Proof depends on

- [The trace form is invariant under algebra isomorphisms](../../tale-algebras-and-the-trace-form/trace-form-apply-of-alg-equiv.md)
- [Cyclic coefficient multiplication and transposition](circulants-and-involution.md)
- [Discriminant and nondegeneracy of the trace form](../../tale-algebras-and-the-trace-form/discr-ne-zero-iff-trace-form-nondegenera.md), for the relation between the trace Gram determinant and nondegeneracy of the trace form.
- [Four equivalent characterizations of finite Galois extensions](../../../../FieldTheory/galois-theory/galois-extension-characterization.md)

## Expansion

Apply invariance of the trace form under $\phi^{-i}$ to read the $(j-i)$th coefficient. Use separability of the finite field extension and the nondegenerate trace form in the given basis. The circulant correspondence transfers matrix invertibility to the group algebra.

## Related results

- [Separability, a nonzero trace and nondegeneracy of the trace pairing](https://github.com/facebookresearch/atlas-lean/blob/da074641828462a2cf90a1c2109a50bbebe4dfac/graph/roadmap/RingTheory/algebras-and-differentials/norm-and-trace-of-algebras/separability-and-the-trace-pairing.md), for the general separable-extension trace-form result.

## Sources

- F. Arnault, E. J. Pickett and S. Vinatier, [*Construction of self-dual normal bases and their complexity*](https://arxiv.org/pdf/1007.4899v2), arXiv:1007.4899v2 (6 May 2011), Theorem 2, p. 4, definition of its element $R$; §1.1, p. 5, identification and invertibility of its circulant. Published in *Finite Fields and Their Applications* 18 (2012), 458–472.
