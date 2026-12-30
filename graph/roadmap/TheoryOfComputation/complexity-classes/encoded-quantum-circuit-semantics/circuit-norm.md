# Norm preservation by a quantum circuit

Let $N\ge 0$ be an integer and $C$ a finite list of encoded gates. Each gate acts
on positions $i<j<N$ and has a unitary $4\times4$ entry matrix. For every
$\psi\in\mathbb C^{2^N}$, let $\phi$ be the result of
[applying the gates of $C$ in list order](../time-and-space-complexity-classes/apply-circuit.md)
to $\psi$. Then

$$
\sum_{s=0}^{2^N-1}|\phi(s)|^2=\sum_{s=0}^{2^N-1}|\psi(s)|^2.
$$

The empty circuit acts as the identity and is the only such circuit when $N<2$.
