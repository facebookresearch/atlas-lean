# The big Witt ring determined by its ghost polynomials

Fix a subset $S$ of the positive integers closed under taking positive divisors. For a commutative ring $A$ with identity, use $A^S$ as the set of Witt coordinates, with maps of coefficient rings acting coordinate by coordinate. There is exactly one functorial choice of ring structures $W_S(A)$ on these sets for which the ghost map to the componentwise ring $A^S$ is a natural ring homomorphism. Its $m$th component is

$$
w_m(a)=\sum_{d\mid m}d\,a_d^{m/d}\qquad(m\in S).
$$

The untruncated big Witt ring $W(A)$ uses all positive integers for $S$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Natural transformation](../../../../CategoryTheory/categories-and-functors/natural-transformation.md)

## Proof depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Torsion-free abelian group](../../../../GroupTheory/abelian-groups/direct-sum-cancellation-for-torsion-free-abelian/is-torsion-free-add-group.md)
- [Natural transformation](../../../../CategoryTheory/categories-and-functors/natural-transformation.md)

## Expansion

- Prove that if, for every [prime](../../../../NumberTheory/primes-primality/prime-number.md) $p\in S$, a ring homomorphism $\varphi_p:A\to A$ satisfies $\varphi_p(a)\equiv a^p$ modulo $pA$ for all $a\in A$, then a sequence $x=(x_n)_{n\in S}$ in $A^S$ is the ghost image $w(a)$ of some $a\in A^S$ if and only if $x_n\equiv\varphi_p(x_{n/p})$ modulo $p^{v_p(n)}A$ for every prime $p\in S$ and every $n\in S$ with $v_p(n)\ge1$, where $v_p$ is the $p$-adic valuation (Hesselholt, 2015, §1, Lemma 1.1).
- Prove that the ghost map $A^S\to A^S$, $a\mapsto(w_m(a))_{m\in S}$, is injective when the additive group of $A$ is torsion-free (used without proof in Hesselholt, 2015, §1, proof of Proposition 1.2).
- Prove that on the polynomial ring $\mathbb Z[a_n,b_n\mid n\in S]$ the ring homomorphism with $a_n\mapsto a_n^p$ and $b_n\mapsto b_n^p$ is congruent to the $p$th power map modulo $p$ (used without proof in Hesselholt, 2015, §1, proof of Proposition 1.2).
- Prove that there are unique sequences of integer polynomials $s_n,p_n,i_n$ in the variables $a_e,b_e$ ($e\in S$) whose ghost components are $w_m(a)+w_m(b)$, $w_m(a)\,w_m(b)$ and $-w_m(a)$ for every $m\in S$ (Hesselholt, 2015, §1, proof of Proposition 1.2).
- Prove that the operations on $A^S$ obtained by substituting the coordinates of two Witt vectors into $s_n,p_n,i_n$ satisfy the axioms of a commutative ring with identity, for every commutative ring $A$ with identity (Hesselholt, 2015, §1, proof of Proposition 1.2).

## Related results

- [Ghost data compatible with a Frobenius lift come from a Witt vector](../exists-forall-ghost-component-eq-of-sub.md)

## Sources

- L. Hesselholt, *The big de Rham–Witt complex*, *Acta Math.* **214** (2015), 135–207, DOI `10.1007/s11511-015-0124-y`, §1, Lemma 1.1 and Proposition 1.2; [arXiv:1006.3125v3](https://arxiv.org/pdf/1006.3125v3), pp. 5–7, for the truncation set, ghost map and unique natural ring operations.
