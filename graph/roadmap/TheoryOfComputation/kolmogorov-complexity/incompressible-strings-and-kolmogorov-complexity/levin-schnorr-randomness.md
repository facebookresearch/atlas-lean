# Levin–Schnorr theorem: Martin-Löf randomness via prefix-free Kolmogorov complexity

An infinite binary sequence is algorithmically random in the measure-theoretic sense of Martin-Löf if and only if all of its finite initial segments are incompressible under prefix-free Kolmogorov complexity.

**Theorem (Levin, 1973; Schnorr, 1973).** Let $K : \{0, 1\}^* \to \mathbb{N}$ denote prefix-free Kolmogorov complexity with respect to a fixed optimal prefix-free universal Turing machine $U$. An infinite binary sequence $\omega \in \{0, 1\}^{\mathbb{N}}$ is Martin-Löf random if and only if there exists a constant $c \in \mathbb{N}$ such that for every $n \in \mathbb{N}$,

$$
K(\omega \upharpoonright n) \ge n - c,
$$

where $\omega \upharpoonright n \in \{0, 1\}^n$ is the length-$n$ prefix of $\omega$.

## Depends on

- [Kolmogorov complexity](../k.md)
- [Martin-Löf random binary sequences](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-random.md)

## Proof depends on

- [Kolmogorov complexity](../k.md)
- [Martin-Löf random binary sequences](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-random.md)

## Expansion

Define prefix-free partial computable machines, optimal universal prefix-free machines, prefix-free Kolmogorov complexity $K$, and Kraft's inequality / the Kraft–Chaitin machine theorem (from a c.e. sequence of request pairs $(d_i, \sigma_i)$ with $\sum 2^{-d_i} \le 1$, construct a prefix-free machine giving descriptions of length $d_i$). Prove both directions of Levin–Schnorr: (1) if $\omega$ is not incompressible then $U_m = \{\sigma : K(\sigma) < |\sigma| - m\}$ defines a universal Martin-Löf test covering $\omega$ (using Kraft's inequality to bound $\mu(U_m) \le 2^{-m}$); (2) conversely, given a Martin-Löf test $(V_m)$ covering $\omega$, build a Kraft–Chaitin request set compressing prefixes in $V_{2m}$ by $m$ bits.

## Sources

- L. A. Levin, "On the notion of a random sequence", *Soviet Mathematics Doklady* 14 (1973), 1413–1416.
- C.-P. Schnorr, "Process complexity and effective random tests", *Journal of Computer and System Sciences* 7(4) (1973), 376–388.
- R. G. Downey and D. R. Hirschfeldt, *Algorithmic Randomness and Complexity*, Springer, 2010.
