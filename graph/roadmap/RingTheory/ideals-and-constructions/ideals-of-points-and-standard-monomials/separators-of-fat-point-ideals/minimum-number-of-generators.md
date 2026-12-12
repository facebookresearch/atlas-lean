# Minimal generators after lowering one point multiplicity

Fix an algebraically closed field $k$ of characteristic zero and the standard grading on $R=k[x_0,\ldots,x_n]$, where $n\ge1$. Take distinct points $P_1,\ldots,P_s$ of $\mathbb P^n_k$ with positive integer multiplicities $m_1,\ldots,m_s$. Write $I(P_j)$ for the homogeneous ideal of $P_j$. The fat point scheme $Z=\sum_j m_jP_j$ has ideal

$$I_Z=\bigcap_{j=1}^s I(P_j)^{m_j},$$

with ordinary powers. Choose $i$ and form $Z'$ by replacing $m_i$ by $m_i-1$, leaving all other multiplicities fixed. When $m_i=1$, omit $P_i$ from $Z'$; an empty intersection of ideals is $R$. A *separator* for this change is a homogeneous $F\in I_{Z'}\setminus I_Z$. It belongs to $I(P_i)^{m_i-1}$ but not to $I(P_i)^{m_i}$, and belongs to $I(P_j)^{m_j}$ for every $j\ne i$.

There are homogeneous separators $F_1,\ldots,F_\nu$ whose residue classes generate the ideal $I_{Z'}/I_Z$ in $R/I_Z$, where

$$\nu=\deg Z-\deg Z'=\binom{m_i+n-2}{n-1}.$$

No generating set of that ideal has fewer than $\nu$ elements. Here $\deg Z=\sum_{j=1}^s\binom{m_j+n-1}{n}$. A *minimal set of separators* consists of separator forms whose classes attain this minimum. This counts generators of the quotient ideal, not generators of $I_{Z'}$ in $R$.

## Depends on

- [Projective Space](../../../../AlgebraicGeometry/schemes-and-morphisms/projective-schemes-and-adic-thickenings/projective-space/projective-space.md) and [Point Ideal](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/nagata-curve-degree-bound/point-ideal.md), for the ambient projective space and the homogeneous point ideals.
- [Quotient Grading](../../../commutative-rings/homogeneous-ideals-and-their-radicals/quotient-grading.md), for the grading on the coordinate ring $R/I_Z$ and on its ideal $I_{Z'}/I_Z$.
- Guardo–Marino–Van Tuyl, §2 (p. 3), Convention 3.1 and Definition 3.2 (p. 4), for the degree of a fat point scheme, the single change of multiplicity and its separators.

## Proof depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md), applied to the quotient of the polynomial ring; the proof of Theorem 3.3 (pp. 5–6) works with homogeneous generators of the quotient ideal.
- [Primary ideals and their specified radicals](../../../noetherian-and-artinian-rings/primary-decomposition/primary-ideal.md) and Lemma 2.2(a) (p. 4): each $I(P_j)^{m_j}$ is primary to $I(P_j)$. The proof chooses coordinates with $P_i=[1:0:\cdots:0]$ and $x_0$ nonvanishing at every support point, so multiplication by $x_0$ is injective on $R/I_Z$.
- Lemma 2.1 (p. 3) and the degreewise exact sequence on p. 5 give the eventual dimension of $(I_{Z'}/I_Z)_t$. In the argument on pp. 5–6, $I(P_i)$ annihilates the separator classes; in large degree the appropriate powers of $x_0$ times the minimal classes span and are linearly independent.

## Expansion

Formalize Theorem 3.3 (pp. 4–6) in the graded quotient ring and identify the number of classes using Remark 3.4 (p. 6).

## Sources

- Elena Guardo, Lucia Marino and Adam Van Tuyl, [*Separators of fat points in $\mathbb P^n$*](https://doi.org/10.1016/j.jalgebra.2010.07.008), *Journal of Algebra* **324** (2010), no. 7, 1492–1512. Locators refer to [arXiv:0902.3030v2](https://arxiv.org/pdf/0902.3030v2): §1, p. 1 (ground field); §2, pp. 3–4; Convention 3.1 and Definition 3.2, p. 4; Theorem 3.3, pp. 4–6; Remark 3.4 and Definition 3.5, p. 6.
