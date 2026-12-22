# The first division stage gives the least Euclidean norm

Let $R$ be a commutative integral domain. A Euclidean norm here assigns an ordinal $\varphi(d)$ to each $d\ne0$. For every $n\in R$ and nonzero $d\in R$ with $d\nmid n$, there must be a $q\in R$ with $\varphi(n-qd)<\varphi(d)$. When $d\mid n$ there is no comparison to make. The **Euclidean order type** of a domain admitting such a norm is the least ordinal $\rho$ for which some Euclidean norm takes all its values strictly below $\rho$.

Define subsets $S_\gamma\subseteq R$ recursively for ordinal indices $\gamma$. Put $d$ in $S_\gamma$ precisely when, for each $n\in R$, either $d\mid n$ or there exist $q\in R$ and $\beta<\gamma$ with $n-qd\in S_\beta$. In particular, $S_0$ consists of the units.

Some stage is all of $R$ if and only if $R$ admits a Euclidean norm. When that holds, define, for each $d\ne0$,

$$\tau(d)=\min\{\gamma:d\in S_\gamma\}.$$

This is a Euclidean norm, and $\tau(d)\leq\varphi(d)$ for every Euclidean norm $\varphi$ and every nonzero $d$. Its image is the ordinal $\rho$ itself: it attains every ordinal below $\rho$, and no others. The element $0$ belongs to $S_\gamma$ exactly when $\gamma\geq\rho$; this does not give $\tau$ a value at zero.

## Depends on


- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../Algebra/rings-and-fields/domain.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Prime elements in a commutative monoid with zero](../../../../Algebra/divisibility-and-gcd/prime-elements.md), for the relation $d\mid n$, not a primality condition.
- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [For ordinals, inclusion is membership or equality](../../../../SetTheory/axiomatic-set-theory/transitive-sets-and-von-neumann-ordinals/ordinal-subset-iff-member-or-equal.md), for the membership ordering of ordinals and the interpretation of an ordinal as its set of predecessors.
- [Ordinal-valued Euclidean norm](ordinal-valued-euclidean-norm.md)
- [Euclidean order type](euclidean-order-type.md)
- [Ordinal division stages](ordinal-division-stages.md)
- [The first-entry function on nonzero elements](division-stage-first-entry.md)

## Proof depends on

- [Well-founded induction](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/well-founded-induction.md)

The recursion tests each nonzero residue class modulo $d$ for a representative at an earlier stage. For a given norm $\varphi$, induction on $\varphi(d)$ bounds the stage at which each nonzero $d$ must have appeared. Conversely, at the first stage containing $d$, the defining test supplies the smaller remainder whenever the division is not exact.

## Expansion

Derive from (3.1) that $S_0$ consists of the units. Establish the assertions of Proposition 3.2 (arXiv:1703.02631v2, §3, p. 3): some stage equals $R$ if and only if $R$ admits a Euclidean norm; under these equivalent conditions the first-entry function $\tau$ is a Euclidean norm and $\tau(d)\le\varphi(d)$ for every Euclidean norm $\varphi$ and every nonzero $d$. Show that $\tau$ attains every ordinal below the Euclidean order type $\rho$ and no others, and that $0\in S_\gamma$ if and only if $\gamma\ge\rho$. Keep the norm undefined at zero.

## Related results

- [A natural-number Euclidean function on an integral domain](../euclidean-division.md), for a natural-number convention with a separate multiplicative monotonicity axiom.
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Sources

- Chris J. Conidis, Pace P. Nielsen and Vandy Tombs, [*Transfinitely valued Euclidean domains have arbitrary indecomposable order type*](https://arxiv.org/pdf/1703.02631v2), *Communications in Algebra* 47 (2019), no. 3, 1105–1113. Locators in the authors’ arXiv:1703.02631v2: Definition 1.1 and the definition of Euclidean order type, §1, p. 1; (3.1) and Proposition 3.2, §3, p. 3.
- Th. Motzkin, *The Euclidean algorithm*, and P. Samuel, *About Euclidean rings*, as recalled by Conidis–Nielsen–Tombs in the paragraph introducing Proposition 3.2 (arXiv:1703.02631v2, p. 3).
- P. L. Clark, *A note on Euclidean order types*, as followed for the definition of order type by Conidis–Nielsen–Tombs, arXiv:1703.02631v2, §1, p. 1.
