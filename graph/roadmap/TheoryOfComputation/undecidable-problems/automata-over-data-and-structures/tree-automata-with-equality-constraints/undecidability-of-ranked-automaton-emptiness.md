# Undecidability of emptiness for ranked tree automata with subterm constraints

No algorithm takes as input a finite bottom-up tree automaton $A$ over a finite ranked alphabet, with transitions guarded by Boolean combinations of equality and disequality tests between subterms at specified addresses, and always decides whether $L(A)=\varnothing$. Here $L(A)$ is the set of finite ground terms on which some run reaches a final state at the root. Addresses in a guard are relative to the current node and need not be immediate children.

## Depends on

- [Ranked tree automata with equality and disequality constraints](guarded-ranked-tree-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of binary Post correspondence](../../post-correspondence-problem/not-tm2-decidable-pcp-bool.md)
- [Recognizing Post correspondences with subterm constraints](recognizing-post-correspondences.md)

## Sources

- H. Comon et al., [*Tree Automata Techniques and Applications*](https://florent-jacquemard.github.io/files/tata.pdf), November 18, 2008, §4.2, Theorem 4.2.10, pp. 120–121 (statement and PCP proof strategy); §4.7, p. 135, credits the earlier undecidability result to Mongy's thesis.
- C. Löding and K. Wong, [“On Nondeterministic Unranked Tree Automata with Sibling Constraints”](https://doi.org/10.4230/LIPIcs.FSTTCS.2009.2328), FSTTCS 2009, §1, pp. 311–312. They recall the unrestricted result and cite J. Mongy-Steen, *Transformation de noyaux reconnaissables d'arbres. Forêts RATEG*, PhD thesis, Université de Lille I, 1981, as reference [13].
