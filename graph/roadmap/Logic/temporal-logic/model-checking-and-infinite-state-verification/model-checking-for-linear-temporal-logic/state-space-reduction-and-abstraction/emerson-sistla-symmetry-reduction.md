# Emerson–Sistla symmetry reduction for model checking

When a group of permutations of process indices preserves a Kripke structure and the propositions of a formula, model checking the formula on the quotient structure by orbits gives the same answer as on the original, for CTL star formulas invariant under the group.

**Theorem (Emerson and Sistla, 1996).** Let $M = (S, R, L)$ be a finite Kripke structure for a system of processes indexed by $I = \{1, \dots, n\}$, and let $G$ be a group of permutations of $I$ acting on states such that every $\pi \in G$ is an automorphism of $M$: $(s, t) \in R \iff (\pi s, \pi t) \in R$. Let $M_G$ be the quotient structure whose states are the orbits $[s] = \{\pi s : \pi \in G\}$, with $([s], [t])$ a transition iff $(s, t') \in R$ for some $t' \in [t]$. If $\varphi$ is a $\mathrm{CTL}^*$ formula whose atomic propositions are invariant under $G$ (each proposition holds at $s$ iff it holds at $\pi s$), and $[s]$ is labelled by the propositions of $\varphi$ that hold at $s$, then for every state $s$, $M, s \models \varphi$ if and only if $M_G, [s] \models \varphi$.

## Expansion

The map $s \mapsto [s]$ is a bisimulation between $M$ and $M_G$: if $(s, t) \in R$ then $([s], [t])$ is a transition, and conversely a transition $([s], [t])$ arises from some $(s', t')$ with $s' = \pi s$, so by the automorphism property $(s, \pi^{-1} t') \in R$ with $\pi^{-1} t' \in [t]$. Since $G$-invariant propositions are constant on orbits, the bisimulation respects the labels by propositions of $\varphi$, and bisimilar states satisfy the same $\mathrm{CTL}^*$ formulas.

Key unstated prerequisites needed before this node is ready for formalization:

- Automorphism groups of Kripke structures and orbit quotients
- Invariance of $\mathrm{CTL}^*$ under label-respecting bisimulation

## Depends on

- [Kripke structures with initial states](../../../temporal-specification/kripke-structures-with-initial-states.md)

## Proof depends on

- [Browne–Clarke–Grumberg characterization of $\mathrm{CTL}^*$ by bisimulation](browne-clarke-grumberg-bisimulation.md)

## Sources

- E. A. Emerson and A. P. Sistla, "Symmetry and model checking", Formal Methods in System Design 9(1–2) (1996), 105–131, [doi:10.1007/BF00625970](https://doi.org/10.1007/BF00625970) (main correspondence theorem).
