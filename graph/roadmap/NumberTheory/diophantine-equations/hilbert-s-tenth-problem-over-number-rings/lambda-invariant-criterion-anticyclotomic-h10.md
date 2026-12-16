# Lambda-invariant criterion for Hilbert's tenth problem over anticyclotomic layers

Let $K$ be an imaginary quadratic [field](../../../Algebra/rings-and-fields/field.md) and $p$ an odd [prime](../../primes-primality/prime-number.md) that splits in $K$. Let $\mathfrak{p}$ and $\mathfrak{p}^*$ be the primes of $K$ above $p$. A [$\mathbb{Z}_p$](../../p-adic-numbers/p-adic-integers.md)-extension of $K$ is an infinite Galois extension $K_\infty / K$ with a topological isomorphism $\operatorname{Gal}(K_\infty / K) \cong \mathbb{Z}_p$; its $n$-th layer is the [subfield](../../../Algebra/rings-and-fields/subfield.md) $K_n$ with $\operatorname{Gal}(K_n / K) \cong \mathbb{Z}/p^n\mathbb{Z}$, and $K_0 = K$. Let $K_{\mathrm{ac}}$ be the anticyclotomic $\mathbb{Z}_p$-extension of $K$, the unique $\mathbb{Z}_p$-extension of $K$ that is Galois over $\mathbb{Q}$ with non-abelian pro-dihedral Galois group over $\mathbb{Q}$, and for $n \ge 0$ let $K_n$ be its $n$-th layer. Its Iwasawa algebra is $\Lambda = \mathbb{Z}_p[[\Gamma]] = \varprojlim_n \mathbb{Z}_p[\Gamma/\Gamma^{p^n}]$ with $\Gamma = \operatorname{Gal}(K_{\mathrm{ac}}/K)$; a topological generator $\gamma$ of $\Gamma$ gives $\Lambda \cong \mathbb{Z}_p[[T]]$ with $\gamma \mapsto T + 1$.

For an elliptic curve $E$ over $K$ and a number field $F \supseteq K$, the $p$-primary Selmer group $\operatorname{Sel}_{p^\infty}(E/F)$ is the kernel of the map $H^1(\bar F/F, E[p^\infty]) \to \prod_v \bigoplus_{w \mid v} H^1(F_w, E)[p^\infty]$ given by restriction to the completions $F_w$, over all primes $v$ of $K$; $\operatorname{Sel}_{p^\infty}(E/K_{\mathrm{ac}})$ is the direct limit of the $\operatorname{Sel}_{p^\infty}(E/K_n)$ under the restriction maps, a $\Lambda$-module through the action of $\Gamma$. For a $\Lambda$-module $M$, its Pontryagin dual is $M^\vee = \operatorname{Hom}_{\mathrm{cont}}(M, \mathbb{Q}_p/\mathbb{Z}_p)$, and $M$ is cotorsion over $\Lambda$ when $M^\vee$ is a [finitely generated](../../../RingTheory/modules/finitely-generated-module.md) torsion $\Lambda$-module. When $M^\vee$ is pseudo-isomorphic, that is through a map with finite kernel and cokernel, to $\bigoplus_{i=1}^{s} \Lambda/(p^{n_i}) \oplus \bigoplus_{j=1}^{t} \Lambda/(f_j(T)^{m_j})$ with each $f_j$ an irreducible monic polynomial whose non-leading coefficients are divisible by $p$, the $\mu$- and $\lambda$-invariants of $M$ are $\mu = \sum_i n_i$ and $\lambda = \sum_j m_j \deg f_j$; for $M = \operatorname{Sel}_{p^\infty}(E/K_{\mathrm{ac}})$ they are written $\mu_p(E/K_{\mathrm{ac}})$ and $\lambda_p(E/K_{\mathrm{ac}})$. An elliptic curve over $K$ has good ordinary reduction at a prime $\mathfrak{q}$ of $K$ above $p$ when it has a Weierstrass model over the local ring at $\mathfrak{q}$ whose reduction modulo $\mathfrak{q}$ is nonsingular and that reduction has a point of order $p$ over an algebraic closure of the [residue field](../../../RingTheory/local-rings/local-rings-and-residue-fields/residue-field-local-ring.md).

Suppose there is an [elliptic curve](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md) $E$ over $K$ such that $E$ has good ordinary reduction at $\mathfrak{p}$ and $\mathfrak{p}^*$, the $p$-primary Selmer group $\operatorname{Sel}_{p^\infty}(E / K_{\mathrm{ac}})$ is cotorsion over the Iwasawa algebra $\Lambda$ with $\mu$-invariant $\mu_p(E / K_{\mathrm{ac}}) = 0$, the [rank](../../arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md) of the Mordell-Weil group $E(K)$ is positive, and the $\lambda$-invariant satisfies $\lambda_p(E / K_{\mathrm{ac}}) = \operatorname{rank} E(K)$. Then for every $n \ge 0$, [Hilbert's tenth problem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md) over the [ring of integers](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md) $\mathcal{O}_{K_n}$ has a negative answer.

## Depends on

- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [The ring of p-adic integers](../../p-adic-numbers/p-adic-integers.md)
- [Elliptic curve in Weierstrass form over a field of characteristic not 2 or 3: the projective curve y^2 = x^3 + ax + b with 4a^3 + 27b^2 ≠ 0, with its point at infinity](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md)
- [Mordell–Weil rank of an elliptic curve](../../arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md)
- [Prime number](../../primes-primality/prime-number.md)
- [Subfield](../../../Algebra/rings-and-fields/subfield.md)
- [Finitely generated module](../../../RingTheory/modules/finitely-generated-module.md)
- [Residue field of a local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)

## Proof depends on

- [An elliptic curve that keeps its positive rank makes a ring of integers Diophantine in a larger one](rank-preserving-elliptic-curve-gives-diophantine.md)

## Expansion

- Prove that if $\operatorname{Sel}_{p^\infty}(E / K_{\mathrm{ac}})$ is cotorsion over $\Lambda$ with $\mu_p(E / K_{\mathrm{ac}}) = 0$, then its Pontryagin dual is a [finitely generated](../../../RingTheory/modules/finitely-generated-module.md) $\mathbb{Z}_p$-module of $\mathbb{Z}_p$-rank $\lambda_p(E / K_{\mathrm{ac}})$ (stated without proof in Ray and Weston, proof of Theorem 4.1).
- Prove that the kernel of the natural restriction map $\operatorname{Sel}_{p^\infty}(E / K_n) \to \operatorname{Sel}_{p^\infty}(E / K_{\mathrm{ac}})$ is finite (used without proof in Ray and Weston, proof of Theorem 4.1, citing R. Greenberg, *Introduction to Iwasawa theory for elliptic curves*, 2001, Theorem 4.1).
- Prove that the $p$-primary Selmer group over $K_n$ fits into the short exact sequence $0 \to E(K_n) \otimes \mathbb{Q}_p / \mathbb{Z}_p \to \operatorname{Sel}_{p^\infty}(E / K_n) \to \operatorname{Sha}(E / K_n)[p^\infty] \to 0$ (stated without proof in Ray and Weston, proof of Theorem 4.1).
- Prove that $\mathbb{Z}$ is [Diophantine](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/is-diophantine-set.md) over $\mathcal{O}_K$ when $K$ is imaginary quadratic (used without proof in Ray and Weston, proof of Theorem 4.1).

## Sources

- Anwesh Ray and Tom Weston, *Hilbert's tenth problem in anticyclotomic towers of number fields*, Trans. Amer. Math. Soc. 377 (2024), 3577–3597, https://doi.org/10.1090/tran/9147, arXiv:2302.04157v2, Theorem 4.1 and its proof.
