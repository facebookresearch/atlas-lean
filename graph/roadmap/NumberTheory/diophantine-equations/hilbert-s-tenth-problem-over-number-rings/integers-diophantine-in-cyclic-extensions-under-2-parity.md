# Under the 2-parity conjecture the ring of integers of a number field is Diophantine in that of every cyclic extension

Let $L/K$ be a cyclic extension of number fields, that is, a finite [Galois extension](../../../FieldTheory/galois-theory/finite-galois-extensions/galois-extension-characterization.md) whose Galois group is [cyclic](../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md), with [rings of integers](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md) $\mathcal{O}_K \subseteq \mathcal{O}_L$. For a number field $F$, Conjecture $\mathrm{ST}_2(F)$, which the source writes $Ш\mathrm{T}_2(F)$, is the statement that $\dim_{\mathbb{F}_2} Ш(E/F)[2]$ is even for every [elliptic curve](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md) $E$ over $F$, where $Ш(E/F)$ is the [Shafarevich–Tate group](../../arithmetic-geometry/cassels-tate-pairing/elliptic-tate-shafarevich.md) of $E$ over $F$.

If Conjecture $\mathrm{ST}_2(F)$ holds for every [subfield](../../../Algebra/rings-and-fields/subfield.md) $F$ of $L$, then $\mathcal{O}_K$ is a [Diophantine subset](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/is-diophantine-set.md) of $\mathcal{O}_L$.

## Depends on

- [Elliptic curve in Weierstrass form over a field of characteristic not 2 or 3: the projective curve y^2 = x^3 + ax + b with 4a^3 + 27b^2 ≠ 0, with its point at infinity](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md)
- [The Shafarevich–Tate group of an elliptic curve over a number field](../../arithmetic-geometry/cassels-tate-pairing/elliptic-tate-shafarevich.md)
- [Diophantine subsets of a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/is-diophantine-set.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Subfield](../../../Algebra/rings-and-fields/subfield.md)
- [Four equivalent characterizations of finite Galois extensions](../../../FieldTheory/galois-theory/finite-galois-extensions/galois-extension-characterization.md)
- [Cyclic group](../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)

## Proof depends on

- [Over a cyclic extension of number fields of prime degree some elliptic curve keeps its rank, of rank one under the 2-parity conjecture](cyclic-prime-degree-rank-stability-under-2-parity.md)
- [Hilbert's tenth problem over a ring of integers is undecidable given a rank-one elliptic curve](h10-undecidable-given-a-rank-one-elliptic-curve.md)
- [Prime number](../../primes-primality/prime-number.md)

## Expansion

- Prove that every cyclic extension $L/K$ of number fields is a tower $K = K_0 \subset K_1 \subset \cdots \subset K_n = L$ in which each $K_{i+1}/K_i$ is cyclic of [prime](../../primes-primality/prime-number.md) degree (stated without proof in Mazur and Rubin, 2010, proof of Corollary 8.4, p. 571).
- Prove that if Conjecture $\mathrm{ST}_2(K_i)$ holds, there is an elliptic curve $E$ over $K_i$ with $\operatorname{rk} E(K_{i+1}) = \operatorname{rk} E(K_i) = 1$ ([Over a cyclic extension of number fields of prime degree some elliptic curve keeps its rank, of rank one under the 2-parity conjecture](cyclic-prime-degree-rank-stability-under-2-parity.md)) (Mazur and Rubin, 2010, proof of Corollary 8.4, p. 571).
- Prove that $\mathcal{O}_{K_i}$ is Diophantine over $\mathcal{O}_{K_{i+1}}$ for each $i$ ([Hilbert's tenth problem over a ring of integers is undecidable given a rank-one elliptic curve](h10-undecidable-given-a-rank-one-elliptic-curve.md)) (Mazur and Rubin, 2010, proof of Corollary 8.4, p. 571).

## Sources

- Barry Mazur and Karl Rubin, *Ranks of twists of elliptic curves and Hilbert's tenth problem*, Invent. Math. 181 (2010), no. 3, 541–575, https://doi.org/10.1007/s00222-010-0252-0: Lemma 8.3 and Corollary 8.4 with its proof, pp. 570–571.
- Version read: the published article, open access at SpringerLink, <https://link.springer.com/content/pdf/10.1007/s00222-010-0252-0.pdf> (PDF, SHA-256 85d7637378036e9353c6e9ab2bda0d7057340ed5c03cfb78931cd049a26fdcfa); its numbering matches arXiv:0904.3709v3.
