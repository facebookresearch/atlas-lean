# Shifting big Witt coordinates along multiples is additive

Fix a positive integer $n$, a divisor-closed set $S$ of positive integers and a commutative ring $A$ with identity. Write $S/n=\{d\geq1:nd\in S\}$. For $a\in W_{S/n}(A)$ define $V_n(a)\in W_S(A)$ coordinate by coordinate:

$$ (V_n(a))_m=\begin{cases} a_{m/n} & n\mid m,\\ 0 & n\nmid m.\end{cases} $$

The map $V_n$ is a homomorphism for Witt addition.

## Depends on


- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Multiplication-preserving maps and group homomorphisms](../../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)
- [The big Witt ring determined by its ghost polynomials](../binomial-rings-and-integer-valued-polynomials/big-witt-ring-and-ghost-components.md)

## Proof depends on


- [Torsion-free abelian group](../../../../GroupTheory/abelian-groups/direct-sum-cancellation-for-torsion-free-abelian/is-torsion-free-add-group.md)
- [Big Witt ghost coordinates determine the vector over a torsion-free ring](ghost-injectivity.md)
- [Verschiebung shifts and scales the ghost components](verschiebung-ghost-formula.md)
- [Every pair of big Witt vectors is a polynomial specialization](polynomial-specialization-of-witt-pairs.md)
- [Verschiebung commutes with maps of coefficient rings](verschiebung-coefficient-naturality.md)

## Sources

- Lars Hesselholt, *The big de Rham–Witt complex*, *Acta Mathematica* **214** (2015), no. 1, 135–207, DOI `10.1007/s11511-015-0124-y`. Locators in [arXiv:1006.3125v3](https://arxiv.org/pdf/1006.3125v3): §1, p. 7 for the coordinates and Lemma 1.3, p. 8, for additivity.
