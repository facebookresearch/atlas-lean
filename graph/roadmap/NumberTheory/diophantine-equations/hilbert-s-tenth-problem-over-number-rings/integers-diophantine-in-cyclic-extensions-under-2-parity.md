# Under the 2-parity conjecture the ring of integers of a number field is Diophantine in that of every cyclic extension

Let $L/K$ be a cyclic extension of number fields, with [rings of integers](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md) $\mathcal{O}_K \subseteq \mathcal{O}_L$. For a number field $F$, Conjecture $\mathrm{ST}_2(F)$ is the statement that $\dim_{\mathbb{F}_2} Ш(E/F)[2]$ is even for every [elliptic curve](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md) $E$ over $F$, where $Ш(E/F)$ is the [Shafarevich–Tate group](../../arithmetic-geometry/cassels-tate-pairing/elliptic-tate-shafarevich.md) of $E$ over $F$.

If Conjecture $\mathrm{ST}_2(F)$ holds for every subfield $F$ of $L$, then $\mathcal{O}_K$ is a [Diophantine subset](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/is-diophantine-set.md) of $\mathcal{O}_L$.

## Depends on

- [Elliptic curve in Weierstrass form over a field of characteristic not 2 or 3: the projective curve y^2 = x^3 + ax + b with 4a^3 + 27b^2 ≠ 0, with its point at infinity](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md)
- [The Shafarevich–Tate group of an elliptic curve over a number field](../../arithmetic-geometry/cassels-tate-pairing/elliptic-tate-shafarevich.md)
- [Diophantine subsets of a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/is-diophantine-set.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)

## Proof depends on

- [Over a cyclic extension of number fields of prime degree some elliptic curve keeps its rank, of rank one under the 2-parity conjecture](cyclic-prime-degree-rank-stability-under-2-parity.md)
- [Hilbert's tenth problem over a ring of integers is undecidable given a rank-one elliptic curve](h10-undecidable-given-a-rank-one-elliptic-curve.md)

## Expansion

- Define cyclic extensions of number fields (used without definition in Mazur and Rubin, *Ranks of twists of elliptic curves and Hilbert's tenth problem*, arXiv:0904.3709v3, Corollary 8.4).
- Prove that every cyclic extension $L/K$ of number fields is a tower $K = K_0 \subset K_1 \subset \cdots \subset K_n = L$ in which each $K_{i+1}/K_i$ is cyclic of prime degree (stated without proof in Mazur and Rubin, *Ranks of twists of elliptic curves and Hilbert's tenth problem*, arXiv:0904.3709v3, proof of Corollary 8.4).
- Prove that for number fields $K \subseteq L$, if $D \subseteq \mathcal{O}_K$ is Diophantine over $\mathcal{O}_K$ and $\mathcal{O}_K$ is Diophantine over $\mathcal{O}_L$, then $D$ is Diophantine over $\mathcal{O}_L$ (used without proof in Mazur and Rubin, *Ranks of twists of elliptic curves and Hilbert's tenth problem*, arXiv:0904.3709v3, Lemma 8.3 (ii), citing Denef and Lipshitz, Proposition 1).

## Sources

- Barry Mazur and Karl Rubin, *Ranks of twists of elliptic curves and Hilbert's tenth problem*, Invent. Math. 181 (2010), no. 3, 541–575, https://doi.org/10.1007/s00222-010-0252-0; arXiv:0904.3709v3, https://arxiv.org/abs/0904.3709v3: Lemma 8.3 and Corollary 8.4.
