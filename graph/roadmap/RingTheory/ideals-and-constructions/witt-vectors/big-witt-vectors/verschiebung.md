# Shifting big Witt coordinates along multiples is additive

Fix a positive integer $n$, a divisor-closed set $S$ of positive integers and a commutative ring $A$ with identity. Write $S/n=\{d\geq1:nd\in S\}$. For $a\in W_{S/n}(A)$ define $V_n(a)\in W_S(A)$ coordinate by coordinate:

$$ (V_n(a))_m=\begin{cases} a_{m/n} & n\mid m,\\ 0 & n\nmid m.\end{cases} $$

The map $V_n$ is a homomorphism for Witt addition.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Multiplication-preserving maps and group homomorphisms](../../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)

## Proof depends on

- [Torsion-free abelian group](../../../../GroupTheory/abelian-groups/direct-sum-cancellation-for-torsion-free-abelian/is-torsion-free-add-group.md)

## Expansion

The proof needs the big ghost map, its injectivity over torsion-free rings, and passage from a torsion-free polynomial ring to a general coefficient ring.

## Related results

- [The big Witt ring determined by its ghost polynomials](https://github.com/facebookresearch/atlas-lean/blob/671d2a87932e902d49d399a99905116451732395/graph/roadmap/RingTheory/ideals-and-constructions/witt-vectors/binomial-rings-and-integer-valued-polynomials/big-witt-ring-and-ghost-components.md)

## Sources

- Lars Hesselholt, [*The big de Rham-Witt complex*](https://arxiv.org/pdf/1006.3125v1), arXiv:1006.3125v1 (2010), §1, Lemma 1.3, pp. 6–7.
