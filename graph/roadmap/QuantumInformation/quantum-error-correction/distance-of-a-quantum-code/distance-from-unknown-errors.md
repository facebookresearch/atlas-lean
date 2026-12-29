# Correcting $t$ errors at unknown positions forces distance at least $2t+1$

Let $n,t$ be nonnegative integers and $P$ the orthogonal projector onto an $n$-qubit code.
Suppose a single recovery channel [corrects](../knill-laflamme-conditions/is-correctable.md)
all [Pauli operators](../css-codes/pauli.md) $X^a Z^b$ with $a,b\in\mathbb F_2^n$ and
[weight](pauli-weight.md) at most $t$, without knowing their support.

Then the code has [distance at least $2t+1$](has-distance-at-least.md): for every Pauli
operator $E$ of weight at most $2t$, there is a scalar $c_E\in\mathbb C$ such that
$P E P=c_E P$.

## Sources

- M. Grassl, Th. Beth and T. Pellizzari, *Codes for the quantum erasure channel*, Phys. Rev. A 56 (1997), 33–38, arXiv:quant-ph/9610042, Section III.A of the journal article (the conditions on codes for the erasure channel, including the converse that correcting $t$ errors gives correction of $2t$ erasures; numbered differently in the arXiv version) (not read; unverified).
