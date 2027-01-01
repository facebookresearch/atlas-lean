# Containment of weighted finite automata is undecidable

There is no algorithm that, given any two finite weighted automata $A$ and $B$ over the same finite alphabet $\Sigma$ with natural-number transition rewards, terminates and correctly decides whether $L(A,w)\le L(B,w)$ for every finite word $w\in\Sigma^*$. Here $L(A,w)$ and $L(B,w)$ are the maximum run rewards from the respective initial states, with no final-state restriction and with the absence of a run valued below every natural number.

## Depends on

- [Containment of weighted finite automata](weighted-automaton-containment.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Remarks

This is the undecidability result invoked immediately after Definition 19 in the 2014 extended arXiv preprint of the LICS paper. That passage cites Almagor, Boker and Kupferman, reference [2], Theorem 4, for the result rather than reproving it.

## Sources

- P. Hofman, R. Mayr and P. Totzke, *Decidability of Weak Simulation on One-counter Nets*, LICS 2013, https://doi.org/10.1109/LICS.2013.26; [extended version (2014)](https://arxiv.org/html/1304.4104v2), §7, the containment undecidability statement after Definition 19 and before Theorem 20.
