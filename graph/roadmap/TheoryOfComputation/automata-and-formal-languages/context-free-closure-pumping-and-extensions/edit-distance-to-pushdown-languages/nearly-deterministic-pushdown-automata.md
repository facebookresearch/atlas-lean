# Nearly-deterministic pushdown automata

A [pushdown automaton](edit-distance-between-languages.md) $A = (\Sigma, \Gamma, Q, S, \delta, F)$, in the model of the page on edit distance between languages, is *nearly deterministic* if $\lvert S \rvert = 1$ and $\delta = \delta_1 \cup \delta_2$ for sets $\delta_1$ and $\delta_2$ of transitions such that $\delta_1$ is a function from $Q \times \Sigma \times (\Gamma \cup \{\bot\})$ to $Q \times \Gamma^*$, as for deterministic pushdown automata, and every accepting run of $A$ has exactly one $\delta_2$-step.

Each step of a run uses exactly one transition: the step that reads the letter $x$ and goes from $(q, uX)$, with $X \in \Gamma$, to $(q', uu')$ uses $(q, x, X, q', u')$, and the step that reads $x$ and goes from $(q, \varepsilon)$ to $(q', u')$ uses $(q, x, \bot, q', u')$. A step is a *$\delta_2$-step* when the transition it uses belongs to $\delta_2$, even if that transition also belongs to $\delta_1$.

## Depends on

- [Edit distance from one language to another](edit-distance-between-languages.md), for the model of pushdown automata, their runs and acceptance

## Proof depends on

None.

## Sources

- Krishnendu Chatterjee, Thomas A. Henzinger, Rasmus Ibsen-Jensen and Jan Otop, "Edit Distance for Pushdown Automata", *Logical Methods in Computer Science* 13(3), 2017, paper 23, doi:[10.23638/LMCS-13(3:23)2017](https://doi.org/10.23638/LMCS-13(3:23)2017), read as arXiv:1504.08259v4 ([arXiv](https://arxiv.org/abs/1504.08259v4)), which is the typeset article, with its page numbers: Definition 5.1 (Section 5, p. 22), with the pushdown automata, runs and deterministic pushdown automata of Section 2.1 (p. 4); Definition 3.5 (p. 9) is the same notion for finite automata.
