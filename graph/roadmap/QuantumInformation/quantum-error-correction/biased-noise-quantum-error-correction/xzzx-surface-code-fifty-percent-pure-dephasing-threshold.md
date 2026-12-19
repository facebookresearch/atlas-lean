# Exact $50\%$ pure-dephasing threshold of the $XZZX$ surface code

Under independent single-qubit Pauli-$Z$ errors, the $XZZX$ surface code achieves a code-capacity threshold of $50\%$; on a periodic $d \times (d + 1)$ torus of $n = d(d + 1)$ qubits, pure-$Z$ decoding reduces to a single length-$n$ repetition code whose logical error rate scales as $O(p^{n/2})$ as $p \to 0^+$ at fixed even $n$.

**(Bonilla Ataides et al. 2021, Results, Eq. (2).)** Because pure Pauli-$Z$ errors on the $XZZX$ surface code separate into independent one-dimensional repetition chains whose classical majority-decoding threshold is $1/2$, the code-capacity threshold under independent Pauli-$Z$ noise equals $50\%$. On a periodic $d \times (d + 1)$ torus, where $n = d(d + 1)$ is even and the sole pure-$Z$ logical operator spans all $n$ qubits, pure-$Z$ decoding is equivalent to a single $n$-qubit repetition code whose exact logical failure probability is $\sum_{w > n/2}\binom{n}{w} p^w (1 - p)^{n - w} + \frac{1}{2}\binom{n}{n/2} p^{n/2}(1 - p)^{n/2}$ (Bonilla Ataides et al. 2021, Results, Eq. (2)). At fixed even $n$, this failure probability is $O(p^{n/2})$ in the low-rate limit $p \to 0^+$ (note that the combinatorial prefactor $\binom{n}{n/2}$ grows exponentially in $n$, so $O(p^{n/2})$ describes the fixed-$n$, $p \to 0^+$ order rather than a bound uniform in $n$ at fixed $0 < p < 1/2$).

## Depends on

- [One-dimensional decoupling of the $XZZX$ surface code under pure dephasing](xzzx-surface-code-one-dimensional-decoupling-under-pure-dephasing.md)
- [Logical error rate and bit-flip floor of the repetition-cat code](logical-error-rate-and-bit-flip-floor-of-repetition-cat-code.md)

## Proof depends on

- [One-dimensional decoupling of the $XZZX$ surface code under pure dephasing](xzzx-surface-code-one-dimensional-decoupling-under-pure-dephasing.md)
- [Logical error rate and bit-flip floor of the repetition-cat code](logical-error-rate-and-bit-flip-floor-of-repetition-cat-code.md)

## Sources

- J. P. Bonilla Ataides, D. K. Tuckett, S. D. Bartlett, S. T. Flammia and B. J. Brown, *The XZZX surface code*, Nat. Commun. 12 (2021), 2172 (`arXiv:2009.07851v3`), Results, Eq. (2). [https://doi.org/10.1038/s41467-021-22274-1](https://doi.org/10.1038/s41467-021-22274-1), [https://arxiv.org/abs/2009.07851v3](https://arxiv.org/abs/2009.07851v3)
