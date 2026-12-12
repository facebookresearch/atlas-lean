# Finiteness of orbits of ω-words under complete reversible automata is undecidable

For some complete reversible automaton it is undecidable whether a given periodic infinite word has a finite orbit, and for complete reversible automata in general it is undecidable whether some infinite word has a finite orbit.

Let $\mathcal T = (Q, \Sigma, \delta)$, with $Q$ finite and nonempty and $\Sigma$ finite, range over [complete](../synchronous-transducer-state-actions/complete.md) and [reversible](../synchronous-transducer-state-actions/reversible.md) [S-automata](../synchronous-transducer-state-actions/synchronous-automaton.md), and for $\alpha \in \Sigma^\omega$ let $Q^* \circ \alpha$ be its orbit under the [state actions](../synchronous-transducer-state-actions/state-action.md) of all products of states. Such an automaton presents an [automaton semigroup](automaton-semigroups.md).

**Theorem (D'Angeli, Francoeur, Rodaro and Wächter).**

1. There is a complete and reversible S-automaton $\mathcal T = (Q, \Sigma, \delta)$ for which it is undecidable, given $u \in \Sigma^+$, whether the orbit $Q^* \circ u^\omega$ of the periodic word $u^\omega$ is finite (Proposition 4.3).
2. It is undecidable, given a complete and reversible S-automaton $\mathcal T = (Q, \Sigma, \delta)$, whether some $\alpha \in \Sigma^\omega$ has a finite orbit $Q^* \circ \alpha$ (Proposition 4.4).

For complete S-automata in general, whether some $\omega$-word has an infinite orbit is equivalent to infiniteness of the automaton semigroup, and so undecidable by Gillibert's theorem (Section 4 of the source). Within complete reversible automata the same question is equivalent to the finiteness problem for automaton groups, whose decidability is open; the source calls item 2 a reciprocal problem to this finiteness problem in the reversible case. The source also shows that a general automaton, possibly partial, with an $\omega$-word of finite orbit has an ultimately periodic one (Proposition 4.1), though not always a periodic one (Proposition 4.2). A complete and reversible automaton with an $\omega$-word of finite orbit does have a periodic one ([Finite orbits give ultimately periodic finite orbits](finite-orbits-give-periodic-finite-orbits.md)).

## Depends on

- [Automaton semigroups and monoids](automaton-semigroups.md)
- [Synchronous automaton](../synchronous-transducer-state-actions/synchronous-automaton.md)
- [Complete synchronous transitions](../synchronous-transducer-state-actions/complete.md)
- [Reversible synchronous transitions](../synchronous-transducer-state-actions/reversible.md)
- [State action](../synchronous-transducer-state-actions/state-action.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Some automaton group has undecidable order problem](../../../Geometry/geometric-group-theory/branch-and-thompson-groups/finite-state-automorphisms-of-rooted-trees/algorithmic-questions/automaton-group-undecidable-order-problem.md)
- [Positive relations of automaton groups are undecidable](positive-relations-of-automaton-groups-undecidable.md)
- [Finite orbits give ultimately periodic finite orbits](finite-orbits-give-periodic-finite-orbits.md)

## Expansion

Both items pass to the dual automaton $\partial\mathcal T$ of a G-automaton $\mathcal T$, which is complete and reversible, using the source's theorem that a state sequence $\boldsymbol q$ has finite order in $\mathscr G(\mathcal T)$ iff the periodic word $(\overleftarrow{\boldsymbol q})^\omega$ has a finite orbit under $\partial\mathcal T$, where $\overleftarrow{\boldsymbol q}$ is the reversal of $\boldsymbol q$. Item 1 then reduces the order problem of an automaton group with undecidable order problem (Bartholdi and Mitrofanov; Gillibert). Item 2 reduces the existence of a nonempty state sequence acting as the identity (positive relations), using also that, for complete and reversible automata, a finite orbit implies a periodic word with finite orbit. The passage from finite orbits to ultimately periodic ones for general, possibly partial automata (Proposition 4.1), and to periodic ones for complete and reversible automata, is on [its own page](finite-orbits-give-periodic-finite-orbits.md). A good expansion links a page for the torsion–dual-orbit correspondence (Theorem 2.9 of the source).

## Sources

- Daniele D'Angeli, Dominik Francoeur, Emanuele Rodaro and Jan Philipp Wächter, "On the orbits of automaton semigroups and groups", *Algebra and Discrete Mathematics* 33(1), 2022, pp. 1–29, doi:[10.12958/adm1692](https://doi.org/10.12958/adm1692); read in arXiv:2007.10273v1 ([arXiv](https://arxiv.org/abs/2007.10273v1)), whose numbering is used: the abstract, Theorems 2.4 and 2.9 in Section 2, and Section 4 (Propositions 4.1–4.4 and the proofs of Propositions 4.3 and 4.4).
