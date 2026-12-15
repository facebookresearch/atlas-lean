# Lambda-invariant criterion for Hilbert's tenth problem over anticyclotomic layers

Let $K$ be an imaginary quadratic field and $p$ an odd prime that splits in $K$. Let $\mathfrak{p}$ and $\mathfrak{p}^*$ be the primes of $K$ above $p$. Let $K_{\mathrm{ac}}$ be the anticyclotomic $\mathbb{Z}_p$-extension of $K$, and for $n \ge 0$ let $K_n$ be its $n$-th layer, with $K_0 = K$.

Suppose there is an elliptic curve $E$ over $K$ such that $E$ has good ordinary reduction at $\mathfrak{p}$ and $\mathfrak{p}^*$, the $p$-primary Selmer group $\operatorname{Sel}_{p^\infty}(E / K_{\mathrm{ac}})$ is cotorsion over the Iwasawa algebra $\Lambda$ with $\mu$-invariant $\mu_p(E / K_{\mathrm{ac}}) = 0$, the rank of the Mordell-Weil group $E(K)$ is positive, and the $\lambda$-invariant satisfies $\lambda_p(E / K_{\mathrm{ac}}) = \operatorname{rank} E(K)$. Then for every $n \ge 0$, Hilbert's tenth problem over the ring of integers $\mathcal{O}_{K_n}$ has a negative answer.

## Depends on

- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [The ring of p-adic integers](../../p-adic-numbers/p-adic-integers.md)

## Proof depends on

- [An elliptic curve that keeps its positive rank makes a ring of integers Diophantine in a larger one](rank-preserving-elliptic-curve-gives-diophantine.md)

## Expansion

- Define the $p$-primary Selmer group of an elliptic curve over the anticyclotomic $\mathbb{Z}_p$-extension (Ray and Weston, Section 2).
- Define the Iwasawa algebra $\Lambda$ of the anticyclotomic $\mathbb{Z}_p$-extension (Ray and Weston, Section 2).
- Define the $\mu$-invariant of the Selmer group over the anticyclotomic $\mathbb{Z}_p$-extension (Ray and Weston, Section 2).
- Define the $\lambda$-invariant of the Selmer group over the anticyclotomic $\mathbb{Z}_p$-extension (Ray and Weston, Section 2).
- Prove that the kernel of the natural restriction map $\operatorname{Sel}_{p^\infty}(E / K_n) \to \operatorname{Sel}_{p^\infty}(E / K_{\mathrm{ac}})$ is finite (used without proof in Ray and Weston, Theorem 4.1, citing Greenberg).
- Prove that the $p$-primary Selmer group over $K_n$ fits into the short exact sequence $0 \to E(K_n) \otimes \mathbb{Q}_p / \mathbb{Z}_p \to \operatorname{Sel}_{p^\infty}(E / K_n) \to \operatorname{Sha}(E / K_n)[p^\infty] \to 0$ (Ray and Weston, Theorem 4.1).
- Prove that $\mathbb{Z}$ is Diophantine over $\mathcal{O}_K$ when $K$ is imaginary quadratic (used without proof in Ray and Weston, Theorem 4.1, citing Denef).

## Sources

- Anwesh Ray and Tom Weston, *Hilbert's tenth problem in anticyclotomic towers of number fields*, Trans. Amer. Math. Soc. 377 (2024), 3577–3597, https://doi.org/10.1090/tran/9147, read in the copy arXiv:2302.04157v2: the statement and proof are Theorem 4.1 there.
