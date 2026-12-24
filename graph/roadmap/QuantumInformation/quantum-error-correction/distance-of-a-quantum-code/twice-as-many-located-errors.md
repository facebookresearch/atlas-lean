# From $t$ errors at unknown positions to $2t$ erasures

Let $n,t$ be nonnegative integers and $P$ the orthogonal projector onto an $n$-qubit code.
Suppose one recovery channel [corrects](../knill-laflamme-conditions/is-correctable.md)
every [Pauli operator](../css-codes/pauli.md) $X^a Z^b$ with $a,b\in\mathbb F_2^n$ and
[weight](pauli-weight.md) at most $t$, independently of the error positions.

For each known set $L$ of at most $2t$ qubit positions, there is a recovery channel that
corrects every operator in the [complex span of the Paulis supported on $L$](located-error-space.md).
These are the linear combinations of $X^a Z^b$ with $a_i=b_i=0$ outside $L$. The channel
may depend on $L$ but not on the linear combination.

## Sources

- M. Grassl, Th. Beth and T. Pellizzari, *Codes for the quantum erasure channel*, Phys. Rev. A 56 (1997), 33–38, arXiv:quant-ph/9610042, Section III.A of the journal article (the conditions on codes for the erasure channel, including the converse that correcting $t$ errors gives correction of $2t$ erasures; numbered differently in the arXiv version) (not read; unverified).
