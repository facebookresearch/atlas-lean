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

- [Transcendence basis](../../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/transcendence-basis.md) specifies the family $B$ used to form $k(B)$; [Transcendence degree](../../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/transcendence-degree.md) applies to $K/k$ and to the fraction fields in the supremum above.
- [Height of a prime ideal](../../../../local-rings/krull-dimension/height-of-prime-ideal.md) gives the local finiteness and adjacent-height conditions; no common finite bound on all prime heights is assumed.
- [Comaximal ideals](../../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/comaximal-ideals.md) specifies the sum condition in the tensor ring in the second branch.
- [Scalar extension and restriction of commutative algebras](../../../../../Algebra/categories-of-algebraic-structures/rings-and-algebras/extend-restrict-scalars-adj.md) gives the construction $T=K\otimes_k A$; [Degree of a field extension](../../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-a-field-extension.md) supplies the degree used in the hypothesis on $L$.
- [An ideal is prime if and only if its quotient ring is an integral domain](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal-iff-quotient-domain.md) explains the domains used in the transcendence-degree convention and the strong S-ring test.
- [Stably strong S-ring](stably-strong-s-ring.md)

## Proof depends on

- Proposition 4.14 handles the scalar extension from $k$ to $k(B)$, a [Purely transcendental extension](../../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/purely-transcendental-extension.md), under the stipulated transcendence-degree bound (pp. 19–21).
- Since $L/k(B)$ is finite separable, the proof writes $S=L\otimes_k A$ as a quotient of a polynomial ring over $k(B)\otimes_k A$: stable strong S passes to this quotient, and in (2) its prime quotients after adjoining variables inherit catenarity while comaximality of minimal primes descends from $T$ to $S$ as in the proof of Proposition 4.5 (pp. 5, 16, 21).
- Applying [The unique separable intermediate field with purely inseparable top extension](../../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/purely-inseparable-extensions-basics/separable-intermediate-field.md) to $K/k(B)$ identifies $K/L$ as purely inseparable, so Proposition 4.5 passes the property from $L\otimes_k A$ to $K\otimes_k A$ (pp. 16, 21).
- [Primes descend to finite stages of a purely transcendental base change](primes-descend-to-finite-variable-stages.md)
- [Polynomial quotient presentation of finite separable base change](finite-separable-base-change-quotient.md)
- [Purely inseparable scalar extension preserves the order of prime ideals](purely-inseparable-prime-order.md)

## Expansion

Keep the tests separate: strong S tests every prime quotient of a fixed ring, stable strong S repeats that test in every polynomial ring in a positive finite number of variables, and universal catenarity instead tests catenarity in each of those polynomial rings. For the strong S transfer, relate the prime-quotient test to preservation of adjacent prime pairs on adjoining one variable.

- For $k\subseteq k(B)$, complete Proposition 4.14: identify the finite-variable stages as localizations of polynomial rings and establish local finite-dimensionality under the transcendence-degree bound. Use finite-stage prime descent to compare adjacency and heights with those at the finite stages. In the catenarity branch, account for extension of minimal primes and their comaximality. Repeat the transfer after adjoining finitely many variables.
- For $k(B)\subseteq L$, use the polynomial quotient presentation. Establish that stable strong S passes to the quotient. For catenarity, show that the minimal-prime quotients after adjoining variables are catenarian, descend pairwise comaximality of minimal primes from $T$ to $L\otimes_k A$, and carry that comaximality to its polynomial rings.
- For $L\subseteq K$, use the purely inseparable top extension and the prime-order isomorphisms. Complete the strong S argument by checking compatibility with extension of prime ideals on adjoining a variable. Complete the catenarity argument by accounting for finite heights, adjacency, and preservation of minimal-prime comaximality. Pairwise comaximality of the minimal primes of $T$ is an assumption only in the universal catenarity implication.

## Sources

- Samir Bouchiba, David E. Dobbs and Salah-Eddine Kabbaj, *On the prime ideal structure of tensor products of algebras*, *Journal of Pure and Applied Algebra* **176** (2002), nos. 2–3, 89–112, DOI `10.1016/S0022-4049(02)00067-1`, Zbl 1056.13010. Locators for [arXiv:math/0606689v1](https://arxiv.org/pdf/math/0606689v1): conventions and main result in the introduction, pp. 1–3; catenarity and minimal primes, pp. 4–5; Proposition 4.5, p. 16; Theorem 4.13, pp. 18–19; Proposition 4.14 and the proof of Theorem 4.13, pp. 19–21.
