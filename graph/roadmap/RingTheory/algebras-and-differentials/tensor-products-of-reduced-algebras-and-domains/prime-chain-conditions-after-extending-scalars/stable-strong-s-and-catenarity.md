# Stable strong S-property and universal catenarity under field extension

Let $k$ be a field and $A$ a nonzero commutative $k$-algebra with identity. Assume that $A$ is **locally finite-dimensional**: each prime of $A$ has finite height. Let $K/k$ be a field extension and set $T=K\otimes_k A$. For $A$ not necessarily a domain, use

$$
\operatorname{trdeg}_k A=\sup_{\mathfrak p\in\operatorname{Spec}A}\operatorname{trdeg}_k\operatorname{Frac}(A/\mathfrak p).
$$

Require at least one of $\operatorname{trdeg}_k A$ and $\operatorname{trdeg}_k K$ to be finite. Choose a transcendence basis $B$ for $K/k$. Inside $K$, let $L$ be the field of elements separable algebraic over $k(B)$, and assume $[L:k(B)]<\infty$. It is the degree of this intermediate field, not the degree of $K$ over $k(B)$, that is required to be finite.

The prime-chain terminology in the theorem has the following meanings:

- A domain $D$ is an *S-domain* if each prime $\mathfrak q$ of height one in $D$ extends to a prime of height one in $D[X]$. A ring $R$ is a *strong S-ring* if the domain $R/\mathfrak p$ is an S-domain for every prime $\mathfrak p$ of $R$. It is *stably strong* if $R[X_1,\ldots,X_n]$ is a strong S-ring for every integer $n\ge1$.
- Use *catenarian* in the authors’ sense for a ring $R$: distinct minimal primes of $R$ are comaximal, every prime has finite height, and $\operatorname{ht}(Q)=\operatorname{ht}(P)+1$ for each inclusion $P\subsetneq Q$ of primes with no prime strictly between them. *Universally catenarian* means that the polynomial rings $R[X_1,\ldots,X_n]$ are catenarian for all $n\ge1$.

**Bouchiba–Dobbs–Kabbaj, Theorem 4.13.** With the field and finiteness hypotheses above:

1. If $A$ is a stably strong S-ring, so is $T$.
2. If $A$ is universally catenarian and $P+Q=T$ for every two distinct minimal primes $P,Q$ of $T$, then $T$ is universally catenarian.

Only the second implication assumes pairwise comaximality of the minimal primes of the tensor product.

## Depends on

- [Transcendence basis](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/transcendence-basis.md) specifies the family $B$ used to form $k(B)$; [Transcendence degree](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/transcendence-degree.md) applies to $K/k$ and to the fraction fields in the supremum above.
- [Height of a prime ideal](../../../local-rings/krull-dimension/height-of-prime-ideal.md) gives the local finiteness and adjacent-height conditions; no common finite bound on all prime heights is assumed.
- [Comaximal ideals](../../../commutative-rings/operations-on-ideals/comaximal-ideals.md) specifies the sum condition in the tensor ring in the second branch.

## Proof depends on

- Proposition 4.14 gives the required ascent from $A$ to $k(B)\otimes_k A$ for the purely transcendental step.
- In the finite separable step the proof presents $L\otimes_k A$ as a quotient of a polynomial algebra over $k(B)\otimes_k A$, retaining the comaximality requirement in the catenarity argument.
- The final extension $K/L$ is purely inseparable, so Proposition 4.5 transfers the relevant prime-chain property from $L\otimes_k A$ to $T$ (see [Purely inseparable extensions](../../../../FieldTheory/extensions-and-closure/purely-inseparable-extensions-basics/README.md)).

## Expansion

Distinguish the prime-quotient and polynomial-extension tests, and organize scalar extension along $k\subseteq k(B)\subseteq L\subseteq K$ with the minimal-prime hypothesis recorded only for the catenarity implication.

## Sources

- Samir Bouchiba, David E. Dobbs and Salah-Eddine Kabbaj, *On the prime ideal structure of tensor products of algebras*, *Journal of Pure and Applied Algebra* **176** (2002), nos. 2–3, 89–112, DOI `10.1016/S0022-4049(02)00067-1`, Zbl 1056.13010. Locators for [arXiv:math/0606689v1](https://arxiv.org/pdf/math/0606689v1): conventions and main result in the introduction, pp. 1–3; catenarity and minimal primes, pp. 4–5; Proposition 4.5, p. 16; Theorem 4.13, pp. 18–19; Proposition 4.14 and the proof of Theorem 4.13, pp. 19–21.
