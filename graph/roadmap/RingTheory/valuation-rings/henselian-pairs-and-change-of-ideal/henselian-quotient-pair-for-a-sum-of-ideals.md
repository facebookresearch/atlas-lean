# Henselianity of the quotient pair for a sum of ideals

**Lemma (Stacks Project, proof of Lemma 15.11.10).** Let $A$ be a commutative ring with identity, and let $I,J$ be ideals of $A$ such that $(A,I)$ and $(A,J)$ are Henselian pairs. Then $(A/I,(I+J)/I)$ is a Henselian pair.

## Depends on

- [A ring Henselian at an ideal](henselian-at-an-ideal.md)
- [Sum, intersection and product of two ideals](../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/sum-intersection-product-of-ideals.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../commutative-rings/ideals-and-ideal-operations/ideal.md)

## Proof depends on

- [A Henselian pair ascends along an integral ring map](integral-extension.md)
- [Integral algebra over a commutative ring: every element is a root of a monic polynomial](../../integral-extensions/integral-extension.md)

## Proof

Let $\pi:A\to A/I$ be the quotient map. Each element $a+I$ of $A/I$ is a root of the monic polynomial $X-a\in A[X]$ after its coefficients are mapped along $\pi$, so $\pi$ is integral. Since $\pi$ is surjective, $\pi(J)$ is an ideal and thus equals the extended ideal $J(A/I)$. Since $\ker\pi=I$, every class in $(I+J)/I$ has a representative in $J$, and every class from $J$ lies in $(I+J)/I$. Hence $\pi(J)=(I+J)/I$.

Apply integral ascent to $(A,J)$ along $\pi$, as in the application of Lemma 15.11.8 in the proof of Stacks Project Lemma 15.11.10.

## Sources

- The Stacks Project, *More on Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Lemma 15.11.10 (Tag 0G1R), proof, application of Lemma 15.11.8.
