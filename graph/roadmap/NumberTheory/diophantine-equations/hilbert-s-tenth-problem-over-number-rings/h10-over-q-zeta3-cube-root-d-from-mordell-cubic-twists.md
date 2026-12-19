# Hilbert's tenth problem over Q(ζ3, ∛D) is undecidable when exactly one of a Mordell curve and its two cubic twists has positive rank

Let $a$ be a nonzero integer and $D$ a cube-free integer, let $\zeta_3$ be a primitive cube root of unity, and let $L = \mathbb{Q}(\zeta_3, \sqrt[3]{D})$, with ring of integers $\mathcal{O}_L$. For a nonzero integer $b$ write $E_b$ for the [elliptic curve](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md) $y^2 = x^3 + b$ over $\mathbb{Q}$.

If exactly one of the three curves $E_a$, $E_{aD^2}$ and $E_{aD^4}$ has positive [Mordell–Weil rank](../../arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md) over $\mathbb{Q}$, then [Hilbert's tenth problem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md) over [$\mathcal{O}_L$](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md) is undecidable.

## Depends on

- [Elliptic curve in Weierstrass form over a field of characteristic not 2 or 3: the projective curve y^2 = x^3 + ax + b with 4a^3 + 27b^2 ≠ 0, with its point at infinity](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md)
- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Mordell–Weil rank of an elliptic curve](../../arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md)

## Proof depends on

- [An elliptic curve that keeps its positive rank makes a ring of integers Diophantine in a larger one](rank-preserving-elliptic-curve-gives-diophantine.md)
- [Hilbert's tenth problem is undecidable over every infinite finitely generated ring](h10-over-every-finitely-generated-ring.md)

## Expansion

- Prove that for every nonzero integer $b$, $\operatorname{rk} E_b(\mathbb{Q}(\zeta_3)) = 2 \operatorname{rk} E_b(\mathbb{Q})$ (stated without proof in Jha, Kundu and Majumdar, *Hilbert's 10th problem via Mordell curves*, arXiv:2412.04253v2, §2.1).
- Prove that $E_a$, $E_{aD^2}$ and $E_{aD^4}$ become isomorphic over $\mathbb{Q}(\sqrt[3]{D})$ (stated without proof in Jha, Kundu and Majumdar, *Hilbert's 10th problem via Mordell curves*, arXiv:2412.04253v2, §2.1).
- Prove that $\operatorname{rk} E_a(L) = \operatorname{rk} E_a(\mathbb{Q}(\zeta_3)) + \operatorname{rk} E_{aD^2}(\mathbb{Q}(\zeta_3)) + \operatorname{rk} E_{aD^4}(\mathbb{Q}(\zeta_3))$ (stated without proof in Jha, Kundu and Majumdar, *Hilbert's 10th problem via Mordell curves*, arXiv:2412.04253v2, §2.1, (2.1)).

## Sources

- Somnath Jha, Debanjana Kundu and Dipramit Majumdar, *Hilbert's 10th problem via Mordell curves*, Canad. Math. Bull. 68 (2025), no. 3, 939–949, https://doi.org/10.4153/s0008439525000219; arXiv:2412.04253v2, https://arxiv.org/abs/2412.04253v2: §2.1 and Lemma 2.1.
