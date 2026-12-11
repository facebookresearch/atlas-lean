# Undecidability of language equivalence for residual nominal automata

No algorithm decides, given finite presentations of two residual nominal automata over the same
orbit-finite alphabet $\Gamma$ over equality atoms, whether their languages are equal. The inputs
are promised to be residual: for each state, its language of continuations is a left derivative
of the language of its automaton. Equality concerns all finite words in $\Gamma^*$, including the empty word.

## Proof

Start with the undecidable universality problem for **nondeterministic** nominal automata. Given such
an automaton $A$ over a nonempty alphabet $\Sigma$, form $A_{\mathrm{anc}}$ and $A_{\top}$ by the anchor
construction. They are residual, and they accept the same language over their extended alphabet exactly
when $A$ accepts $\Sigma^*$. An equivalence algorithm on the promised inputs would therefore decide
universality on the original inputs. Thus restricting nondeterministic automata to residual ones
does not make equivalence decidable. By contrast, the same restriction makes universality decidable
(Proposition 5.1), so universality on *residual* inputs is not the starting problem.

## Depends on

- [Nominal automata and residual nominal automata](nominal-automata-and-residual-nominal-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of nondeterministic nominal automata](universality-lower-bound.md)
- [The anchor construction for nominal automata](anchor-construction.md)
- [Residuality of the two anchor automata](residuality-of-the-anchor-pair.md)
- [When the two anchor automata accept the same language](language-comparison-for-the-anchor-pair.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Joshua Moerman and Matteo Sammartino, [“Residuality and learning for nondeterministic nominal automata”](https://arxiv.org/pdf/1910.11666v7#page=16), *Logical Methods in Computer Science* 18(1):29 (2022), §5, pp. 29:15–17: Proposition 5.3 and its proof; Proposition 5.1 for the contrast with universality on residual inputs.
