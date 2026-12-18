# The two-agent reduction extends to more agents

Fix a finite set $A$ of agents with at least two elements, two distinct agents $s, e \in A$, and $L \in \{\mathrm{APAL}, \mathrm{GAL}, \mathrm{CAL}\}$. There is a computable map from finite tile sets $\Gamma$ to formulas $\Psi^L_\Gamma$ of the language $L$ over $A$ with the following property. $\Psi^L_\Gamma$ holds at some world of some [S5](../is-s5.md) [epistemic model](../model.md) for $A$ if and only if the two-agent [reduction formula](checkerboard-forcing-formulas.md) $\Phi^L_\Gamma$ holds at some world of some S5 epistemic model for $\{s, e\}$.

## Depends on

- [Checkerboard-forcing formulas and the reduction formula](checkerboard-forcing-formulas.md)
- [Arbitrary, group and coalition announcement logics](../quantified-public-announcement-logics.md)
- [Epistemic models](../model.md)
- [Is S5](../is-s5.md)

## Expansion

The source states its theorem for every system with more than one agent and proves it through its two lemmas on the two-agent construction. Its construction fixes exactly two agents throughout. An expansion adapts the two-agent construction and proves the equivalence above.

- **APAL and GAL.** The likely choice is $\Psi^L_\Gamma = \Phi^L_\Gamma$.
  - From a two-agent model, give each further agent the identity relation. Its knowledge then adds no distinguishing power, so the quantifiers range over the same sets of worlds.
  - Conversely, the forcing lemmas only use announcements of the two named agents, which remain available.
- **CAL.** The coalition $\{s, e\}$ is no longer all of $A$, so the other agents could answer a coalition announcement. An expansion either replaces the coalition by $A$, with the further agents' relations chosen so that their knowledge removes no world the construction needs, or checks the two-agent formula as it stands.

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2):
  - Theorem 6.4 and its proof, pp. 40–41 (the result for more than one agent, through Lemmas 6.2 and 6.3);
  - §5, p. 15 (the construction's two agents).
