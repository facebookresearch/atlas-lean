# van Lambalgen's theorem

The join of two sequences is Martin-Löf random exactly when the first is random and the second is random relative to the first.

**Theorem (van Lambalgen, 1990).** Let $\mu$ be the uniform (fair-coin) measure on Cantor space $2^{\mathbb{N}}$, write $X \upharpoonright n$ for the first $n$ bits of $X \in 2^{\mathbb{N}}$, and call $X$ *Martin-Löf random* if $X \notin \bigcap_m [U_m]$ for every Martin-Löf test $(U_m)$, where $[U]$ is the set of sequences with a prefix in $U$. For $A, B \in 2^{\mathbb{N}}$ let $A \oplus B$ be the sequence with $(A \oplus B)(2n) = A(n)$ and $(A \oplus B)(2n+1) = B(n)$, and call $B$ Martin-Löf random relative to $A$ if it passes every Martin-Löf test whose enumeration uses $A$ as an oracle. Then $A \oplus B$ is Martin-Löf random if and only if $A$ is Martin-Löf random and $B$ is Martin-Löf random relative to $A$.

## Expansion

The map $(A, B) \mapsto A \oplus B$ is a measure-preserving homeomorphism $2^{\mathbb{N}} \times 2^{\mathbb{N}} \to 2^{\mathbb{N}}$, and effectively open sets and their measures correspond under it, so tests may be described on the product.

*If $A$ is not random, neither is $A \oplus B$:* pull a test $(U_m)$ capturing $A$ back to the cylinders $\{A' \oplus B' : A' \in [U_m]\}$, which have the same measure.

*If $B$ is not random relative to $A$, then $A \oplus B$ is not random.* A test relative to $A$ is given by an oracle enumeration $Z \mapsto (V^Z_m)$ whose measure bound $\mu([V^A_m]) \le 2^{-m}$ is only guaranteed at the oracle $A$; for other oracles the same enumeration may cover the whole space, so it cannot be integrated directly. First trim it uniformly: let $\widehat{V}^Z_m$ consist of the strings enumerated into $V^Z_m$ whose addition keeps the measure of the current union at most $2^{-m}$. Then $\mu([\widehat{V}^Z_m]) \le 2^{-m}$ for every oracle $Z$, the trimmed enumeration is still uniformly c.e. relative to $Z$, and $\widehat{V}^A_m = V^A_m$ because nothing is discarded at the valid oracle $A$. The set $W_m = \{(Z, Y) : Y \in [\widehat{V}^Z_m]\}$ is effectively open in the product (each enumeration step uses a finite part of $Z$), and by Fubini's theorem $\mu \otimes \mu(W_m) = \int \mu([\widehat{V}^Z_m])\, dZ \le 2^{-m}$. So $(W_m)$ is a Martin-Löf test on the product containing $(A, B)$.

*If $A$ is random and $B$ is random relative to $A$, then $A \oplus B$ is random.* Suppose $(U_m)$ is a test with $A \oplus B \in \bigcap_m [U_m]$. For each $m$ let $S_m(Z) = \{Y : Z \oplus Y \in [U_{2m}]\}$. The function $Z \mapsto \mu(S_m(Z))$ is lower semicomputable uniformly in $m$, and its integral is $\mu([U_{2m}]) \le 2^{-2m}$. Hence $G_m = \{Z : \mu(S_m(Z)) \gt 2^{-m}\}$ is effectively open, uniformly in $m$, with $\mu(G_m) \le 2^{-m}$ by Markov's inequality. Since $\sum_m \mu(G_m) \lt \infty$, $(G_m)$ is a Solovay test, and the random $A$ lies in only finitely many $G_m$: there is $m_0$ with $A \notin G_m$ for all $m \ge m_0$. Discarding the finitely many levels below $m_0$, for a string $\rho$ write $\rho_{\mathrm{ev}}$ and $\rho_{\mathrm{od}}$ for its subsequences of even and odd positions, so that $Z \oplus Y \in [\rho]$ if and only if $Z \in [\rho_{\mathrm{ev}}]$ and $Y \in [\rho_{\mathrm{od}}]$. The sets $V^A_j = \{\rho_{\mathrm{od}} : \rho \in U_{2(j + m_0)},\ \rho_{\mathrm{ev}} \text{ is a prefix of } A\}$ satisfy $[V^A_j] = S_{j+m_0}(A)$, are uniformly c.e. in $A$ with $\mu([V^A_j]) \le 2^{-(j + m_0)} \le 2^{-j}$; they form a Martin-Löf test relative to $A$, and $B$ lies in all of them because $A \oplus B \in [U_{2m}]$ for every $m$. This contradicts the randomness of $B$ relative to $A$.

Key unstated prerequisites needed before this node is ready for formalization:

- Relativized Martin-Löf tests as oracle enumerations, and uniform trimming of an oracle test so that its measure bound holds at every oracle while the test at the given oracle is unchanged.
- Fubini's theorem for effectively open subsets of the product of Cantor spaces, and lower semicomputability (uniformly in the oracle) of section measures of effectively open sets.
- Solovay tests: a Martin-Löf random sequence lies in only finitely many members of a uniformly effectively open sequence with summable measures.
- Markov's inequality for nonnegative measurable functions.

## Depends on

- [Martin-Löf random binary sequences](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-random.md)
- [Martin-Löf tests](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-test.md)
- [Turing reducibility of predicates](../../degrees-and-hierarchies/turing-degrees-and-the-turing-jump/turing-reducible-pred.md)

## Proof depends on

- [Martin-Löf random binary sequences](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-random.md)
- [Martin-Löf tests](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-test.md)
- [Turing reducibility of predicates](../../degrees-and-hierarchies/turing-degrees-and-the-turing-jump/turing-reducible-pred.md)
- [Existence of a universal Martin-Löf test](universal-martin-lof-test.md)

## Sources

- M. van Lambalgen, "The axiomatization of randomness", *Journal of Symbolic Logic* 55 (1990), 1143–1167, [https://doi.org/10.2307/2274480](https://doi.org/10.2307/2274480) (van Lambalgen's theorem).
