# Rice's theorem for limit sets of binary cellular automata

Fix $B=\{0,1\}$ and a property $\mathcal P$ of subsets of $B^{\mathbb Z}$. Suppose $\Omega_G\in\mathcal P$ for at least one nonsurjective one-dimensional cellular automaton $G$ on $B$, and $\Omega_H\notin\mathcal P$ for at least one nonsurjective such automaton $H$. It is undecidable, given a one-dimensional cellular automaton $F$ on $B$ by its radius $r$ and local rule $f:B^{2r+1}\to B$, whether its limit set $\Omega_F$ belongs to $\mathcal P$.

The nonsurjectivity assumption is on the two witnesses, not on the instance $F$. The proof fixes witnesses with a common quiescent state. Given an automaton $N$ with a spreading state, the nilpotency switch produces two binary instances. A decider for $\mathcal P$ would give opposite answers on these instances when $N$ is nilpotent and identical answers otherwise. That would decide nilpotency for automata with a spreading state.

## Depends on

- [The limit set of a cellular automaton](limit-set-of-a-cellular-automaton.md)
- [Cellular automata on $\mathbb Z^d$](../cellular-automata-on-z-d.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Opposite limit-set witnesses with a common quiescent state](common-quiescent-witnesses.md)
- [A nilpotency switch for two binary limit sets](nilpotency-switch-for-two-binary-limit-sets.md)
- [Undecidability of nilpotency with a spreading state](nilpotency-with-a-spreading-state.md)

## Sources

- Pierre Guillon and Gaétan Richard, [*Revisiting the Rice Theorem of Cellular Automata*](https://doi.org/10.4230/LIPIcs.STACS.2010.2474), STACS 2010, pp. 448–449, Lemmas 4.1–4.2 and Theorem 4.3 with its proof; p. 443, Definitions 1.2–1.3 for the input and its limit set.
