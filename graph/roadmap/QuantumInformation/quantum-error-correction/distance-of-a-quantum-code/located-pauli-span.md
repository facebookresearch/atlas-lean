# Correction of the Pauli span on known positions

Let $n,d$ be nonnegative integers and $P$ the orthogonal projector onto an $n$-qubit code
of [distance at least $d$](has-distance-at-least.md). Fix a set $L$ of at most $d-1$ qubit
positions, with $d-1$ taken as zero when $d=0$.

The [complex linear span](located-error-space.md) of the [Pauli operators](../css-codes/pauli.md)
$X^a Z^b$ with $a,b\in\mathbb F_2^n$ and $a_i=b_i=0$ outside $L$ is
[correctable](../knill-laflamme-conditions/is-correctable.md) on the code. One recovery
channel works for the whole span; it may depend on $L$.

## Sources

- D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis, California Institute of Technology (1997), arXiv:quant-ph/9705052, Section 2.3, the paragraph on located errors (not read; unverified).
