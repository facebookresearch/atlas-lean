# The discriminant algebra records the two orientations

Let $R$ be a connected commutative ring. Choose a map $R\to K$ to an algebraically closed field, and write $\pi_R$ for the étale fundamental group of $\operatorname{Spec}R$ at this geometric point. Suppose $A$ has constant rank $n\ge2$ over $R$ and is finite étale. Put $X=\operatorname{Hom}_{R\text{-alg}}(A,K)$. This is an $n$-element set with a continuous $\pi_R$-action.

Write $T=A^{\otimes_R n}$, with $S_n$ permuting its tensor factors. The Ferrand homomorphism $\Phi_{A/R}:T^{S_n}\to R$ represents the norm: after any scalar extension $R\to R'$, the induced map on symmetric tensors sends $a^{\otimes n}$ to $\operatorname{Nm}_{A'/R'}(a)$ for every $a\in A'=R'\otimes_R A$. Biesel and Gioia define

$$\Delta_{A/R}=T^{\operatorname{Alt}_n}\otimes_{T^{S_n}}R,$$

using the inclusion of fixed subrings on the left and $\Phi_{A/R}$ on the right (Definitions 2.6–2.7).

**Theorem (Biesel–Gioia, 4; restated as 6.8).** The algebra $\Delta_{A/R}$ is finite étale over $R$. There is a $\pi_R$-equivariant bijection

$$\operatorname{Hom}_{R\text{-alg}}(\Delta_{A/R},K)\ \cong\ \operatorname{Bij}(\{1,\ldots,n\},X)/\operatorname{Alt}_n.$$

A bijection is a labeling of $X$; precomposing it with an even permutation does not change its class. There are two classes. For $g\in\pi_R$, the class of a labeling $b$ is sent to that of $i\mapsto g\cdot b(i)$. The two-element set is not assumed to have trivial action.

## Depends on

- Connectedness means $0$ and $1$ are the only idempotents of $R$, and constant rank $n$ means that the module is locally free of rank $n$. The affine geometric fiber is computed by $R$-algebra maps to $K$: [Finite étale schemes over a separably closed field](../../../../../AlgebraicGeometry/grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/galois-category-of-finite-etale-coverings/finite-etale-schemes-over-a-separably-closed-field.md) identifies the split geometric fiber with its finite set of points.
- [The geometric fibre functor on finite étale coverings](../../../../../AlgebraicGeometry/grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/galois-category-of-finite-etale-coverings/geometric-fibre-functor-on-finite-etale-coverings.md) gives the fiber functor at the geometric point $\operatorname{Spec}K\to\operatorname{Spec}R$, which sends a finite étale $R$-algebra $A$ to $\operatorname{Hom}_{R\text{-alg}}(A,K)$. [Arithmetic Fundamental Group](../../../../../AlgebraicGeometry/grothendieck-topologies/etale-site-and-fundamental-group/etale-fibre-frobenius/arithmetic-fundamental-group.md) and [The arithmetic fundamental group is the automorphism group of the fibre functor](../../../../../AlgebraicGeometry/grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/galois-category-of-finite-etale-coverings/arithmetic-fundamental-group-is-aut-of-the-fibre-functor.md) give $\pi_R$ as the automorphism group of this functor, with its profinite topology.
- [A Galois category is equivalent to finite continuous Aut(F)-sets](../../../../../AlgebraicGeometry/grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/galois-category-of-finite-etale-coverings/galois-category-equivalence.md) gives the continuous action of $\pi_R$ on each fiber, such as $X$.
- [The fixed subring of a group action](../../../../invariant-theory/invariants-of-finite-groups/fixed-subring.md) gives the meaning of both superscripts on $T$. The norm in $\Phi_{A/R}$ is the determinant of multiplication by $a$ on the locally free module; [The norm commutes with base change](../../norm-and-trace-of-algebras/norm-base-change.md) describes this compatibility on free charts.
- [Alternating group on a finite set](../../../../../GroupTheory/permutation-groups/symmetric-groups/alternating-group.md) identifies $\operatorname{Alt}_n$ with the even relabelings; this action on the labels commutes with the $\pi_R$-action on their values.

## Proof depends on

- The shared nondegenerate discriminant form gives étaleness of $\Delta_{A/R}$ (p. 24), and the anti-equivalence of Theorem 6.4 carries its defining tensor pushout to the pullback of $X^n/\operatorname{Alt}_n\to X^n/S_n$ along a map from a singleton (Remark 6.6).
- Proposition 6.7 identifies that map: the Ferrand homomorphism selects the orbit in $X^n/S_n$ consisting of the bijective labelings, as seen by splitting the algebra over the geometric point.
- The fiber over this orbit consists precisely of the classes of bijections modulo even permutations and inherits the action on their values; [The alternating group of a finite set with at least two elements has index two in the symmetric group](../../../../../GroupTheory/permutation-groups/symmetric-groups/order-of-alternating-group.md) gives its cardinality.

## Expansion

Identify the geometric fiber of the discriminant algebra with the orientation classes by an equivariant bijection, keeping the action as well as the cardinality.

## Related results

- [Trace form criterion for étale algebras](../trace-form-nondegenerate-iff-etale.md) detects étaleness of a finite-dimensional commutative algebra over a field; it does not identify the action on the two orientations over a connected ring.

## Sources

- Owen Biesel and Alberto Gioia, [*A new discriminant algebra construction*](https://doi.org/10.4171/DM/552), *Documenta Mathematica* **21** (2016), 1051–1088. Locators for [arXiv:1503.05318v3](https://arxiv.org/abs/1503.05318v3): Theorem 4 p. 3; rank and norm p. 5; Definitions 2.6–2.7 pp. 6–7; Theorem 6.4 and Remark 6.6 pp. 24–25; Proposition 6.7 pp. 25–26; Theorem 6.8 and its proof p. 26.
