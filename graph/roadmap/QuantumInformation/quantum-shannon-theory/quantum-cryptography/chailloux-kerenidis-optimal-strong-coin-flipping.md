# Chailloux–Kerenidis: optimal quantum strong coin flipping

Chailloux and Kerenidis gave, for every positive $\delta$, a quantum strong coin-flipping protocol in which no cheating party biases the outcome by more than $1/\sqrt{2} - 1/2 + \delta$, matching Kitaev's lower bound and settling the optimal bias.

**Theorem (Chailloux–Kerenidis, 2009).** In a strong coin-flipping protocol two parties communicate quantum messages and output a common bit; it has bias $\epsilon$ if, when both are honest, the outcome is uniform, and a cheating party can force either outcome with probability at most $\frac12 + \epsilon$. For every $\delta > 0$ there is a quantum strong coin-flipping protocol with bias at most

$$
\epsilon = \frac{1}{\sqrt{2}} - \frac{1}{2} + \delta.
$$

This is optimal: by Kitaev's bound, every quantum strong coin-flipping protocol has cheating probabilities satisfying $P_A^{\ast} P_B^{\ast} \ge \frac{1}{2}$, hence bias at least $\frac{1}{\sqrt{2}} - \frac12$.

## Expansion

The protocol composes Mochon's weak coin-flipping protocol with arbitrarily small bias with a family of unbalanced strong coin-flipping protocols: the weak coin flip, whose winner can be predicted by neither cheater beyond probability $1/2 + \delta$, determines which of two unbalanced subprotocols is run, and the cheating probabilities of the composition balance at $1/\sqrt{2} + O(\delta)$. Kitaev's lower bound comes from a semidefinite-programming formulation of the cheating strategies of each party and a product of their dual certificates.

Key unstated prerequisites needed before this node is ready for formalization:

- Strong and weak coin flipping, cheating probabilities and bias.
- Mochon's weak coin-flipping protocol with arbitrarily small bias, and unbalanced strong coin-flipping protocols.
- Kitaev's semidefinite-programming lower bound $P_A^{\ast} P_B^{\ast} \ge 1/2$.

## Depends on

- [Fidelity of positive semidefinite matrices](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md)

## Proof depends on

- [Fidelity of positive semidefinite matrices](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md)

## Sources

- A. Chailloux and I. Kerenidis, “Optimal Quantum Strong Coin Flipping”, *2009 50th Annual IEEE Symposium on Foundations of Computer Science* (2009), 527–533, [doi:10.1109/focs.2009.71](https://doi.org/10.1109/focs.2009.71) (main theorem, stated in Section 1).
