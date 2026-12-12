# Associativity formula for multiplicities

Let $(R, \mathfrak m)$ be a Noetherian local ring, $I$ an $\mathfrak m$-primary ideal and $M$ a
finitely generated $R$-module. Then

$$
e(I; M) = \sum_{\mathfrak p} e(I; R/\mathfrak p)\, \ell_{R_{\mathfrak p}}(M_{\mathfrak p}),
$$

the sum running over the finitely many primes $\mathfrak p$ of $R$ with
$\dim R/\mathfrak p = \dim R$, where $e$ is the
[Hilbert–Samuel multiplicity](hilbert-samuel-multiplicity.md) and $\ell$ is length.

## Proof sketch

Choose a prime filtration $0 = M_0 \subseteq \cdots \subseteq M_s = M$ with
$M_{i+1}/M_i \cong R/\mathfrak p_i$. Multiplicity is additive on short exact sequences, so
$e(I; M) = \sum_i e(I; R/\mathfrak p_i)$, and only the $\mathfrak p_i$ with
$\dim R/\mathfrak p_i = \dim R$ contribute. Such a $\mathfrak p$ is minimal, so localizing the
filtration at $\mathfrak p$ gives a composition series of $M_{\mathfrak p}$ whose length counts
the occurrences of $\mathfrak p$ among the $\mathfrak p_i$.

## Expansion

A good expansion of this node links, under Depends on, each notion its statement is built from that has no page of its own: prime ideals; localization of a ring at a prime ideal. It also links, under Proof depends on, the results its proof uses that have no page of their own: additivity of $e(I; -)$ on short exact sequences of finitely generated modules.

## Depends on

- [Hilbert–Samuel multiplicity](hilbert-samuel-multiplicity.md)
- [Length of a module](module-length.md)

## Proof depends on

- [Prime filtration of a finitely generated module over a Noetherian commutative ring](../../../noetherian-and-artinian-rings/associated-primes-of-modules/prime-filtration-existence.md)

## Sources

- C. Huneke, *Commutative Algebra III*, lecture notes taken by A. Banerjee, A. De Stefani and B. Stone, University of Kansas, 2011, Chapter 1 (Hilbert Functions and Multiplicities), Section 2 (Multiplicities), <https://home.adelphi.edu/~bstone/commalg-notes/commalg-3/algebra-notes-iii.pdf>, Theorem 10 (Associativity formula).
