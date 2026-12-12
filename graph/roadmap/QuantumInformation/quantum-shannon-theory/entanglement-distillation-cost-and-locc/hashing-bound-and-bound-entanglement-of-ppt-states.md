# Hashing inequality for distillation and bound entanglement of PPT states

Every bipartite state $\rho_{AB}$ has distillable entanglement bounded below by the one-way hashing inequality $E_D(\rho_{AB}) \ge \max\bigl(0,\, -S(A|B)_\rho,\, -S(B|A)_\rho\bigr)$, whereas every PPT state ($\rho_{AB}^{T_B} \ge 0$) has zero distillable entanglement ($E_D(\rho_{AB}) = 0$), proving irreversibility $E_D < E_C$ for entangled PPT states.

Let $\mathcal{H}_A, \mathcal{H}_B$ be finite-dimensional complex Hilbert spaces of positive dimensions $d_A, d_B \ge 1$ and let $\rho_{AB}$ be a density operator on $\mathcal{H}_A \otimes \mathcal{H}_B$.

**(1) Devetak–Winter hashing inequality.** (Devetak–Winter 2005, Theorem 10; Wilde 2017, Theorem 24.9.1) One-way LOCC protocols achieve the coherent-information lower bound on distillable entanglement (in bits):

$$
E_D(\rho_{AB}) \ge \max\bigl(0,\; S(\rho_B) - S(\rho_{AB}),\; S(\rho_A) - S(\rho_{AB})\bigr) = \max\bigl(0,\; -S(A|B)_\rho,\; -S(B|A)_\rho\bigr).
$$

**(2) Undistillability of PPT states and bound entanglement.** (Horodecki–Horodecki–Horodecki 1998, Theorem 1; Horodecki 1997) If $\rho_{AB}$ has positive partial transpose ($\rho_{AB}^{T_B} \ge 0$), then no LOCC protocol can distill maximally entangled states from $\rho_{AB}^{\otimes n}$ at any positive rate:

$$
\rho_{AB}^{T_B} \ge 0 \implies E_D(\rho_{AB}) = 0.
$$

Because entangled PPT states exist whenever $\min(d_A, d_B) \ge 2$ and $d_A d_B > 6$ (Horodecki 1997), and every entangled state satisfies $E_C(\rho_{AB}) \ge E_{\mathrm{sq}}(\rho_{AB}) > 0$ by faithfulness of squashed entanglement, there exist *bound-entangled* states with $0 = E_D(\rho_{AB}) < E_C(\rho_{AB})$, proving irreversibility of mixed-state entanglement manipulation under LOCC.

## Proof sketch

For (1), Devetak and Winter construct a one-way distillation protocol by applying coherent classical-information-reconciliation / decoupling on $n$ copies of $\rho_{AB}$ (equivalently, reducing to quantum capacity of the state-preparation channel via the LSD direct coding theorem), achieving rate $-S(A|B)_\rho$ with forward classical communication $A \to B$ and $-S(B|A)_\rho$ with $B \to A$. For (2), every LOCC channel preserves the set of PPT states (since $(A_j \otimes B_j)\sigma (A_j^* \otimes B_j^*)$ stays PPT after partial transpose on $B$), and for any PPT state $\tau$ on $\mathbb{C}^M \otimes \mathbb{C}^M$ ($M \ge 2$), $\langle \Phi_M | \tau | \Phi_M \rangle = \operatorname{Tr}((\Phi_M)^{T_B} \tau^{T_B}) = \frac{1}{M}\operatorname{Tr}(\mathbb{F} \tau^{T_B}) \le \frac{1}{M}\|\mathbb{F}\|\operatorname{Tr}(\tau^{T_B}) = \frac{1}{M} \le \frac{1}{2}$, preventing $\Lambda_n(\rho^{\otimes n})$ from approaching $\Phi_{M_n}$ in trace distance for any $M_n \ge 2$.

## Depends on

- [Separable states: convexity, entangled mixed states and Schmidt rank one](../../quantum-states-distances-and-entropy/remaining-clauses-of-separable-states.md)
- [Peres PPT necessary condition](../../quantum-states-distances-and-entropy/peres-ppt-necessary-condition.md)
- [Distillable entanglement, entanglement cost and extremal monotone bounds](distillable-entanglement-and-entanglement-cost.md)
- [Von Neumann entropy and Holevo information](../classical-quantum-information/von-neumann-entropy-and-holevo-information.md)

## Proof depends on

- [Lloyd–Shor–Devetak (LSD) quantum capacity theorem](../quantum-channel-capacities/lloyd-shor-devetak-quantum-capacity-theorem.md)
- [Local operations and classical communication (LOCC) and separable operations](local-operations-and-classical-communication-locc.md)
- [Squashed entanglement: additivity, monogamy and faithfulness](squashed-entanglement.md)
- [Fuchs–van de Graaf inequalities](../../quantum-states-distances-and-entropy/fuchsvan-de-graaf-inequalities.md)

## Sources

- I. Devetak and A. Winter, *Distillation of secret key and entanglement from quantum states*, Proc. R. Soc. A 461 (2005), 207–235, Theorem 10. <https://doi.org/10.1098/rspa.2004.1372>
- M. Horodecki, P. Horodecki and R. Horodecki, *Mixed-state entanglement and distillation: is there a "bound" entanglement in nature?*, Phys. Rev. Lett. 80 (1998), 5239–5242, Theorem 1. <https://doi.org/10.1103/PhysRevLett.80.5239>
- P. Horodecki, *Separability criterion and inseparable mixed states with positive partial transposition*, Phys. Lett. A 232 (1997), 333–339, Section 3. <https://doi.org/10.1016/S0375-9601(97)00416-7>
- M. M. Wilde, *Quantum Information Theory* (2nd ed.), Cambridge University Press, 2017, Theorem 24.9.1. <https://doi.org/10.1017/9781316809976>
