# Miller–Yu characterization of randomness by plain complexity

A sequence is Martin-Löf random exactly when the plain complexity of its prefixes stays within the prefix-free complexity of their lengths of the maximum, and random sequences satisfy the ample excess lemma.

**Theorem (Miller and Yu, 2008).** Let $\mu$ be the uniform (fair-coin) measure on Cantor space $2^{\mathbb{N}}$, write $X \upharpoonright n$ for the first $n$ bits of $X \in 2^{\mathbb{N}}$, and call $X$ *Martin-Löf random* if $X \notin \bigcap_m [U_m]$ for every Martin-Löf test $(U_m)$, where $[U]$ is the set of sequences with a prefix in $U$. Let $C$ and $K$ be plain and prefix-free Kolmogorov complexity. For $X \in 2^{\mathbb{N}}$ the following are equivalent: (i) $X$ is Martin-Löf random; (ii) there is $c$ with $C(X \upharpoonright n) \ge n - K(n) - c$ for all $n$; (iii) for every total computable $g : \mathbb{N} \to \mathbb{N}$ with $\sum_n 2^{-g(n)} < \infty$ there is $c$ with $C(X \upharpoonright n) \ge n - g(n) - c$ for all $n$. Moreover (ample excess lemma) $X$ is Martin-Löf random if and only if

$$
\sum_{n \in \mathbb{N}} 2^{\,n - K(X \upharpoonright n)} < \infty.
$$

## Expansion

The ample excess lemma is proved by showing that $\sum_n 2^{n - K(X\upharpoonright n)}$ is, up to a constant, the value at $X$ of a lower semicomputable integral test whose integral is finite (by the coding theorem, $\sum_{|\sigma| = n} 2^{-K(\sigma)} \approx 2^{-K(n)}$), so it is finite on every random sequence; the converse follows from the Levin–Schnorr theorem. For (i) implies (ii), compare plain and prefix-free complexity via $K(\sigma) \le C(\sigma) + K(C(\sigma)) + O(1)$ and use the excess bound to absorb the correction. For (iii) implies (i), take $g$ built from a Martin-Löf test so that nonrandom sequences have prefixes compressible beyond $g$.

Key unstated prerequisites needed before this node is ready for formalization:

- Plain versus prefix-free complexity and Solovay's relations between them
- Integral tests for Martin-Löf randomness
- The Levin–Schnorr theorem and Levin's coding theorem

## Depends on

- [Martin-Löf random binary sequences](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-random.md)
- [Kolmogorov complexity](../k.md)
- [Incompressible strings exist at every length](../incompressible-strings-and-kolmogorov-complexity/exists-incompressible.md)

## Proof depends on

- [Martin-Löf random binary sequences](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-random.md)
- [Kolmogorov complexity](../k.md)
- [Incompressible strings exist at every length](../incompressible-strings-and-kolmogorov-complexity/exists-incompressible.md)

## Sources

- J. S. Miller and L. Yu, "On initial segment complexity and degrees of randomness", *Transactions of the American Mathematical Society* 360 (2008), 3193–3210, [https://doi.org/10.1090/S0002-9947-08-04395-X](https://doi.org/10.1090/S0002-9947-08-04395-X) (plain complexity characterization and the ample excess lemma).
