# Unit norm of the BQP initial state

Let $x=(x_0,\ldots,x_{n-1})$ be a bit string and $a$ a nonnegative integer.
The [BQP initial state](../time-and-space-complexity-classes/bqp-init-state.md)
$\psi$ has the input on the low $n$ qubits and $a$ zero ancillas: its amplitude is
$1$ at index $\sum_{k=0}^{n-1}x_k2^k$ and $0$ elsewhere. Its squared norm is

$$
\sum_{s=0}^{2^{n+a}-1}|\psi(s)|^2=1.
$$

This includes the empty input and zero ancillas.
