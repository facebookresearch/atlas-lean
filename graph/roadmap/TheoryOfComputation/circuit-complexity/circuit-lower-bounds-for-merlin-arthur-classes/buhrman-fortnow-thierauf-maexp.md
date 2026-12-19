# Buhrman–Fortnow–Thierauf theorem: $\mathsf{MA}_{\mathrm{EXP}}$ is not contained in $\mathsf{P/poly}$

Exponential-time Merlin–Arthur games require superpolynomial Boolean circuits, separating $\mathsf{MA}_{\mathrm{EXP}}$ from $\mathsf{P/poly}$ without advice bits or promise restrictions.

**Theorem (Buhrman, Fortnow, and Thierauf, 1998).** Let $\mathsf{MA}_{\mathrm{EXP}}$ denote the class of languages decided by exponential-time Merlin–Arthur protocols (Merlin sends a $2^{n^{O(1)}}$-bit proof, and Arthur verifies it in probabilistic time $2^{n^{O(1)}}$ with completeness at least $2/3$ and soundness at most $1/3$). Then:

$$
\mathsf{MA}_{\mathrm{EXP}} \not\subseteq \mathsf{P/poly}.
$$

Equivalently, there exists a language in $\mathsf{MA}_{\mathrm{EXP}}$ that cannot be computed by any polynomial-size family of Boolean circuits.

## Depends on

- [The class MA (Merlin–Arthur)](../../complexity-classes/time-and-space-complexity-classes/ma.md)
- [The class EXP](../../complexity-classes/time-and-space-complexity-classes/exp.md)
- [Polynomial time with polynomial advice](../../complexity-classes/time-and-space-complexity-classes/ppoly.md)

## Proof depends on

- [IP = PSPACE (Shamir)](../../randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/ip-eq-pspace.md)

## Expansion

Add planned prerequisite pages for $\mathsf{MA}_{\mathrm{EXP}}$, $\mathsf{EXPSPACE}$, and the diagonalization lower bound $\mathsf{EXPSPACE} \not\subseteq \mathsf{P/poly}$ (via Kannan's / brute-force diagonalization against circuits of size $n^k$ in exponential space). Follow Buhrman, Fortnow, and Thierauf's $\mathsf{PSPACE}$ case split: (1) if $\mathsf{PSPACE} \not\subseteq \mathsf{P/poly}$, then $\mathsf{MA}_{\mathrm{EXP}} \not\subseteq \mathsf{P/poly}$ immediately since $\mathsf{PSPACE} \subseteq \mathsf{EXP} \subseteq \mathsf{MA}_{\mathrm{EXP}}$; (2) if $\mathsf{PSPACE} \subseteq \mathsf{P/poly}$, then an optimal $\mathsf{PSPACE}$-computable prover for $\mathsf{IP} = \mathsf{PSPACE}$ has polynomial-size circuits, so Merlin can send that prover circuit in one message and Arthur simulates the interactive protocol, giving $\mathsf{PSPACE} = \mathsf{MA}$; padding yields $\mathsf{EXPSPACE} \subseteq \mathsf{MA}_{\mathrm{EXP}}$, contradicting $\mathsf{EXPSPACE} \not\subseteq \mathsf{P/poly}$ if $\mathsf{MA}_{\mathrm{EXP}} \subseteq \mathsf{P/poly}$.

## Sources

- H. Buhrman, L. Fortnow, and T. Thierauf, "Nonrelativizing separations", *Proceedings of the 13th Annual IEEE Conference on Computational Complexity (CCC 1998)*, 8–12.
