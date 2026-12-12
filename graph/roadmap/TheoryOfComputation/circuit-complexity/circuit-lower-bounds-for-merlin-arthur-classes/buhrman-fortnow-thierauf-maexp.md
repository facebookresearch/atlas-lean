# Buhrman–Fortnow–Thierauf theorem: MA_EXP is not contained in P/poly

Exponential-time Merlin–Arthur games unconditionally require superpolynomial Boolean circuits, separating $\mathsf{MA}_{\mathrm{EXP}}$ from $\mathsf{P/poly}$ without any advice bits or promise restrictions.

**Theorem (Buhrman, Fortnow, and Thierauf, 1998).** Let $\mathsf{MA}_{\mathrm{EXP}}$ denote the class of languages decided by exponential-time Merlin–Arthur protocols (Merlin sends a $2^{n^{O(1)}}$-bit proof, and Arthur verifies it in probabilistic time $2^{n^{O(1)}}$ with completeness at least $2/3$ and soundness at most $1/3$). Then:

$$
\mathsf{MA}_{\mathrm{EXP}} \not\subseteq \mathsf{P/poly}.
$$

Equivalently, there exists a language in $\mathsf{MA}_{\mathrm{EXP}}$ that cannot be computed by any polynomial-size family of Boolean circuits.

## Depends on

- [The class MA (Merlin–Arthur)](../../complexity-classes/time-and-space-complexity-classes/ma.md)
- [The class EXP](../../complexity-classes/time-and-space-complexity-classes/exp.md)

## Proof depends on

- [IP = PSPACE (Shamir)](../../randomized-and-quantum-complexity/ip-eq-pspace.md)

## Expansion

Define $\mathsf{MA}_{\mathrm{EXP}}$ and $\mathsf{P/poly}$ cleanly over multi-tape machines and Boolean circuits. Follow the two-case win-win argument of Buhrman–Fortnow–Thierauf: (1) if $\mathsf{EXP} \not\subseteq \mathsf{P/poly}$ then $\mathsf{MA}_{\mathrm{EXP}} \not\subseteq \mathsf{P/poly}$ immediately since $\mathsf{EXP} \subseteq \mathsf{MA}_{\mathrm{EXP}}$; (2) if $\mathsf{EXP} \subseteq \mathsf{P/poly}$, then by the Babai–Fortnow–Nisan–Wigderson / Meyer collapse $\mathsf{EXP} = \mathsf{MA}$, which implies $\mathsf{MA}_{\mathrm{EXP}}$ contains the exponential-time analogue of a padded $\Sigma_2$-complete or Kannan diagonalization language requiring superpolynomial circuits (using the fact that $\mathsf{PSPACE} \subseteq \mathsf{EXP} \subseteq \mathsf{P/poly}$ yields $\mathsf{PSPACE} = \mathsf{MA}$ and allows Merlin to send polynomial-size circuits verified via the IP = PSPACE interactive proof).

## Sources

- H. Buhrman, L. Fortnow, and T. Thierauf, "Nonrelativizing separations", *Proceedings of the 13th Annual IEEE Conference on Computational Complexity (CCC 1998)*, 8–12.
