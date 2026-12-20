# An Artin–Rees bound for ideals whose quotient images have regular principal reductions

Suppose the commutative unital ring $A$ is Noetherian and contains $\mathbb Q$. Fix an ideal $\mathfrak a$ in $A$ and set $B=A/\mathfrak a$. Form the total quotient ring of $B$ by inverting its nonzerodivisors. Write $\overline B$ for the elements of this ring integral over $B$. For $u\in\overline B$ let $\operatorname{id}_B(u)$ be the least integer $m\ge1$ such that $u$ satisfies a monic equation of degree $m$ over $B$. Assume the **integral degree of the quotient** is finite:

$$d=\sup_{u\in\overline B}\operatorname{id}_B(u)<\infty.$$

**Giral–Planas-Vilanova, Theorem 8.3.** Let $I$ be an ideal of $A$ and $H=IB=(I+\mathfrak a)/\mathfrak a$ its image in $B$. Suppose there is a nonzerodivisor $z\in H$ such that $H^{r+1}=zH^r$ for some $r\ge0$. Then for every integer $n\ge d$,

$$ I^n\cap\mathfrak a=I^{n-d}\bigl(I^d\cap\mathfrak a\bigr). $$

The powers, intersection and ideal product in the conclusion are in $A$. It is $H$, not necessarily $I$, that has the regular principal reduction $(z)$ in $B$. For fixed $A$ and $\mathfrak a$ the index $d$ does not change with the choice of a qualifying $I$; the theorem does not assert that this is the least possible index.

## Depends on

- [Noetherian ring](../../../../../noetherian-and-artinian-rings/noetherian-ring.md) gives the chain condition on $A$; [Quotient ring of a commutative ring by an ideal](../../../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md) gives $B$. Under [Extension and contraction of ideals along a ring homomorphism](../../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/extension-and-contraction-of-ideals.md), the ideal extended by the quotient map is $H$.
- [Total Quotient](../../../../../../Algebra/not-yet-classified/perfect-torsion-determinants/total-quotient.md) uses all nonzerodivisors as denominators, including when $B$ has zero divisors. The monic-equation condition in [Integral algebra over a commutative ring: every element is a root of a monic polynomial](../../../../../integral-extensions/integral-extension.md) specifies which elements of the total quotient ring enter the supremum. This is integrality over the **ring** $B$, not integral dependence over the ideal $H$.
- [Reduction of an ideal](../../../../../integral-extensions/integral-closure-and-reductions-of-ideals/reduction.md) applies inside $B$; regularity of $z$ means multiplication by $z$ is injective on $B$. [Sum, intersection and product of two ideals](../../../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/sum-intersection-product-of-ideals.md) gives the operations in the formula, with $I^0=A$.

## Proof depends on

- Proposition 3.3 and Remark 3.1 bound the index in the [Artin–Rees lemma for modules over a commutative Noetherian ring](../../../artin-rees-lemma.md), applied to $\mathfrak a\subseteq A$ and $I$, by the relation type of $H$ over $B$ (pp. 5–6, 16).
- For the regular principal reduction $(z)$, Theorem 5.3 bounds that relation type (the degree bound on defining equations for the Rees algebra described in [The Rees module of an ideal filtration](../rees-module.md)) by $r_{(z)}(H)+1$, where $r_{(z)}(H)$ is the least $r$ in the reduction identity (pp. 10–11, 16).
- Applying Theorem 7.1 in $B$ gives $r_{(z)}(H)\le d-1$, so $d$ bounds the Artin–Rees index and hence gives the stated equality throughout $n\ge d$ (pp. 14, 16).

## Expansion

Define the integral degree using the total quotient ring, then use the regular principal reduction in the quotient to bound the Artin–Rees index for the inclusion $\mathfrak a\subseteq A$.

## Related results

- [One Artin–Rees index for all ideals](https://github.com/facebookresearch/atlas-lean/blob/7be8e0a2c8aab0baaddd581c6fdc6fc39a1f8e33/graph/roadmap/RingTheory/local-rings/adic-completion/artin-rees-and-krull-intersection/one-artin-rees-index-for-all-ideals.md) obtains a uniform index by a condition on the support of a module quotient and a $J$-2 hypothesis; it does not supply this quotient-degree bound.
- [Effective Rees equations and the reduction number](https://github.com/facebookresearch/atlas-lean/blob/05b15887e01dfb6f4ee8f20b8305128a83889ac2/graph/roadmap/RingTheory/integral-extensions/integral-closure-and-reductions-of-ideals/top-equations-of-rees-algebras/effective-equations-and-the-reduction-number.md) describes new equations in a different setting with regular-sequence hypotheses.

## Sources

- José M. Giral and Francesc Planas-Vilanova, *Integral degree of a ring, reduction numbers and uniform Artin-Rees numbers*, *Journal of Algebra* **319** (2008), no. 8, 3398–3418. DOI `10.1016/j.jalgebra.2007.10.007`; Zbl 1168.13003. Locators for [arXiv:0706.3381v1](https://arxiv.org/abs/0706.3381v1), titled *Integral degree of a ring and reduction numbers*: integral degree and Theorem 7.1 in the introduction, p. 1; the introduction’s statement of the ideal-theoretic application, Theorem 8.3, p. 2; Artin–Rees index, pp. 3–4; Remark 3.1, p. 5, and Proposition 3.3, p. 6; Theorem 5.3, pp. 10–11; Theorem 7.1, p. 14; Theorem 8.3, p. 15 and its proof, p. 16.
