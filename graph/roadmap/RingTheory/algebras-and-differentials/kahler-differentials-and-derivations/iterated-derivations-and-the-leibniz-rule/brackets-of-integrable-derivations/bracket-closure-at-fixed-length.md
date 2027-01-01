# Closure under Lie brackets at a fixed Hasse–Schmidt length

Fix a commutative ring $k$, a commutative $k$-algebra $A$, and a length $m$ that is either a positive integer or $\infty$. A $k$-derivation $\delta:A\to A$ is **$m$-integrable** if there are $k$-linear maps $D_i:A\to A$ indexed by the integers $0\le i\le m$ (all nonnegative integers for $m=\infty$) such that $D_0=\mathrm{id}_A$, $D_1=\delta$, and

$$
D_i(ab)=\sum_{j=0}^{i}D_j(a)D_{i-j}(b)\qquad(a,b\in A).
$$

Such a sequence is a Hasse–Schmidt derivation and is called an $m$-integral of $\delta$. Write $\operatorname{IDer}_k(A;m)$ for the set of its possible first components. In the infinite case the maps must satisfy these identities together in one sequence, not just in a separately chosen sequence for each finite length.

**Narváez Macarro–Tirado Hernández, Corollary 3.7.** If $\delta,\varepsilon\in\operatorname{IDer}_k(A;m)$, then

$$
[\delta,\varepsilon]=\delta\circ\varepsilon-\varepsilon\circ\delta\ \in\ \operatorname{IDer}_k(A;m).
$$

Thus the conclusion is not just that the bracket satisfies the ordinary Leibniz rule: it has a Hasse–Schmidt integral of the same length as the two given integrals.

## Depends on

- The base $k$ is a [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md); the multiplication in the coefficient identity is that of its commutative algebra $A$.
- Each $D_i$ is a [Linear map](../../../../../Algebra/modules/linear-map.md) over $k$, not necessarily over $A$. The identity for $i=1$ reads $D_1(ab)=aD_1(b)+D_1(a)b$.
- The coefficient identity says that $a\mapsto\sum_i D_i(a)t^i$ preserves products. At finite length the target is $A[t]/(t^{m+1})$, a [Quotient ring of a commutative ring by an ideal](../../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md); at infinite length it is the formal series ring $A[[t]]$.

## Proof depends on

- Given integrals $D,E$ for $\delta,\varepsilon$, the authors form their group commutator in two separate parameters (with the convention of [Commutator subgroup of a group](../../../../../GroupTheory/commutators-and-engel-conditions/commutator-subgroup.md)): in external-product notation $F=(D\boxtimes E)\circ(D^*\boxtimes E^*)$, where the stars denote inverses, and the coefficients satisfy $F_{(0,1)}=0$ and $F_{(1,1)}=[\delta,\varepsilon]$.
- Corollary 3.5 factors this bivariate Hasse–Schmidt derivation by directions; the vanishing at $(0,1)$ identifies the first component of the length-$m$ factor for direction $(1,1)$ with $F_{(1,1)}$.
- [External product of Hasse–Schmidt derivations](external-product-of-hasse-schmidt-derivations.md)
- [Mixed coefficient of the two-parameter commutator](mixed-coefficient-of-the-two-parameter-commutator.md)
- [Ordered factorization by bivariate directions](ordered-factorization-by-bivariate-directions.md)

## Expansion


The external product and mixed-coefficient calculation give the two-parameter commutator. The ordered factorization identifies its diagonal factor as a length-$m$ integral of the bracket, with compatible truncations giving a single integral when $m=\infty$. What remains is to prove the finite factorization: show that removing the earlier directions leaves a Hasse–Schmidt sequence along the next direction and that the resulting ordered factors are unique.

## Related results

- [Extending a fixed sequence and integrating a derivation](https://github.com/facebookresearch/atlas-lean/blob/b22c147934a564b9d7f5bd497ceb4980fea9ce2e/graph/roadmap/RingTheory/algebras-and-differentials/iterated-derivations-and-the-leibniz-rule/hasse-schmidt-integrability-and-leaps/integrals-of-sequences.md) distinguishes choosing an integral of a first component from extending a particular sequence already chosen.
- [Polynomial base change for integrable derivations](https://github.com/facebookresearch/atlas-lean/blob/58c7b119b11a19c703473a5e37a623da2797e5a5/graph/roadmap/RingTheory/algebras-and-differentials/iterated-derivations-and-the-leibniz-rule/polynomial-base-change-for-integrable-derivations.md) concerns extension of scalars; the bracket here is formed over the original base ring.

## Sources

- Luis Narváez Macarro and María de la Paz Tirado Hernández, *On the bracket of integrable derivations*, *Journal of Algebra* **574** (2021), 70–91. DOI: `10.1016/j.jalgebra.2021.01.014`. Locators for [arXiv:1912.11635v2](https://arxiv.org/pdf/1912.11635v2): external products and the motivating question, pp. 1–2; Definitions 1.4–1.5 and composition, pp. 3–4; the factorization in Corollary 3.5, p. 11; Corollary 3.7 and its proof, p. 12.
