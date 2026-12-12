# Algebrizing inclusion of $\mathrm{IP} = \mathrm{PSPACE}$

For every oracle $A$ and every low-degree algebraic extension $\tilde{A}$ of $A$, $\mathrm{PSPACE}^{A[\mathrm{poly}]} \subseteq \mathrm{IP}^{\tilde{A}}$, showing that arithmetization overcomes relativization while remaining inside the Aaronson–Wigderson algebrization framework.

## Statement

Let $A : \{0,1\}^* \to \{0,1\}$ be any oracle and let $\tilde{A}$ be any low-degree algebraic extension of $A$ (for every length $n$ and finite field $\mathbb{F}_q$ of prime-power order $q$, $\tilde{A}_{n, q} : \mathbb{F}_q^n \to \mathbb{F}_q$ is a polynomial of individual degree at most $O(1)$ agreeing with $A$ on $\{0,1\}^n$). Then

$$
\mathrm{PSPACE}^{A[\mathrm{poly}]} \subseteq \mathrm{IP}^{\tilde{A}},
$$

where $\mathrm{PSPACE}^{A[\mathrm{poly}]}$ is the class of languages decided by polynomial-space machines with oracle $A$ whose oracle queries have length bounded by a polynomial in the input length (Aaronson–Wigderson, Definition 2.1; the inclusion is their Theorem 3.7).

Thus Shamir's $\mathrm{IP} = \mathrm{PSPACE}$ theorem is an algebrizing inclusion, whereas Aaronson–Wigderson proved that both $\mathrm{P} = \mathrm{NP}$ and $\mathrm{P} \ne \mathrm{NP}$ fail to algebrize, proving that arithmetization alone cannot separate $\mathrm{P}$ from $\mathrm{NP}$.

## Proof

Given a polynomial-space machine $M^A$ with polynomial-length queries, encode reachability between its polynomial-size configurations (which may take exponentially many steps) as a quantified Boolean formula of polynomial size, by the Savitch-style recursion on the step count, with additional atomic predicates $A(z_1, \dots, z_m)$ for the oracle query made in a configuration. Arithmetize the formula over a sufficiently large finite field $\mathbb{F}_q$ using Shamir's degree-reduction operators, replacing each oracle predicate $A(z_1, \dots, z_m)$ by its low-degree algebraic extension $\tilde{A}_{m, q}(z_1, \dots, z_m)$. The verifier runs the sum-check protocol and evaluates the final low-degree polynomial at the random point chosen during sum-check by making a single query to $\tilde{A}_{m, q}$ for each oracle atom, preserving both completeness $1$ and soundness at most $1/3$.

## Depends on

- [Aaronson-Wigderson: the algebrization barrier](../algebrization-barrier/aaronson-wigderson-algebrization.md)
- [Algebraic extension oracles](../algebrization-barrier/is-algebraic-extension.md)
- [IP = PSPACE (Shamir)](../../../randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/ip-eq-pspace.md)
- [Perfect completeness of the sum-check protocol](../../../randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/sum-check-perfect-completeness.md)
- [Soundness of the sum-check protocol](../../../randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/sum-check-soundness.md)

## Proof depends on

- [Aaronson-Wigderson: the algebrization barrier](../algebrization-barrier/aaronson-wigderson-algebrization.md)
- [Algebraic extension oracles](../algebrization-barrier/is-algebraic-extension.md)
- [IP = PSPACE (Shamir)](../../../randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/ip-eq-pspace.md)
- [Perfect completeness of the sum-check protocol](../../../randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/sum-check-perfect-completeness.md)
- [Soundness of the sum-check protocol](../../../randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/sum-check-soundness.md)

## Sources

- S. Aaronson and A. Wigderson, "Algebrization: a new barrier in complexity theory", *ACM Transactions on Computation Theory* 1(1):2:1–2:54, 2009, Section 3, [https://doi.org/10.1145/1490270.1490272](https://doi.org/10.1145/1490270.1490272).
