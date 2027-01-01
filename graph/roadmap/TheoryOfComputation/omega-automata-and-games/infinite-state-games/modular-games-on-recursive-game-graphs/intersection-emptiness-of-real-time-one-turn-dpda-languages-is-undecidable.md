# Intersection emptiness and inclusion for real-time one-turn deterministic pushdown automata are undecidable

A *deterministic pushdown automaton* (DPDA) $M = (Q, \Sigma, \Gamma, \delta, q_0, \bot, F)$ has finite sets $Q$ of states, $\Sigma$ of input letters and $\Gamma$ of stack symbols, a bottom symbol $\bot \in \Gamma$, a transition function $\delta : Q \times \Sigma \times \Gamma \to Q \times \Gamma^*$, an initial state $q_0 \in Q$ and a set $F \subseteq Q$ of final states; when $\delta(q, a, \gamma) = (q', \gamma')$ and $\bot$ occurs in $\gamma'$, it occurs only as the first symbol of $\gamma'$, and $\gamma = \bot$. In state $q$, reading the letter $a$ with $\gamma$ on top of the stack, $M$ replaces $\gamma$ by $\gamma'$, whose last symbol becomes the new top, and enters $q'$. Every move reads a letter, so the automaton is *real-time*, and a run that empties the stack cannot go on. $M$ accepts a word $w \in \Sigma^*$ if its run on $w$ from $q_0$ with stack $\bot$ reads all of $w$ and ends in a state of $F$; $L(M)$ is the set of accepted words. An *upstroke* is a sequence of moves none of which decreases the stack height, and a *downstroke* one none of which increases it; $M$ is *one-turn* if the run on every accepted word is an upstroke, possibly followed by a single downstroke. This one-turn notion constrains only the runs on accepted words; it is weaker than that of the [one-turn pushdown automaton](../../../../ComputerScience/program-logics-and-verification/testing-and-runtime-verification/supervisory-control-of-discrete-event-systems/is-one-turn.md) page, which constrains every computation.

**Theorem.** It is [undecidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), given two real-time one-turn DPDAs $M_1$ and $M_2$ over the same input alphabet, whether $L(M_1) \cap L(M_2) = \emptyset$. It is also undecidable, given two such automata, whether $L(M_1) \subseteq L(M_2)$.

## Depends on

- [Pushdown automaton](../../../automata-and-formal-languages/context-free-grammars-and-parsing/pushdown-automata/pda.md)
- [Deterministic pushdown automaton](../../../automata-and-formal-languages/context-free-grammars-and-parsing/deterministic-context-free-languages/is-deterministic.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable over the binary alphabet](../../../undecidable-problems/post-correspondence-problem/not-tm2-decidable-pcp-bool.md)

## Sources

- H. Fernau, P. Wolf and T. Yamakami, *Synchronizing deterministic push-down automata can be really hard*, 45th International Symposium on Mathematical Foundations of Computer Science (MFCS 2020), LIPIcs 170, article 33, doi:10.4230/LIPIcs.MFCS.2020.33: deterministic pushdown automata, their runs and languages (§2, p. 33:3); upstrokes, downstrokes and one-turn DPDAs (§5, p. 33:7); Theorem 11 and its proof (§5, pp. 33:8–33:9). <https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2020.33>
