# Finiteness of orbits of ω-words under complete reversible automata is undecidable

For some complete reversible automaton it is undecidable whether a given periodic infinite word has a finite orbit, and for complete reversible automata in general it is undecidable whether some infinite word has a finite orbit.

Let $\mathcal T = (Q, \Sigma, \delta)$ range over complete and reversible S-automata (see [automaton semigroups and monoids](automaton-semigroups.md)), and for $\alpha \in \Sigma^\omega$ let $Q^* \circ \alpha$ be its orbit under all products of states.

**Theorem (D'Angeli, Francoeur, Rodaro and Wächter).**

1. There is a complete and reversible S-automaton $\mathcal T = (Q, \Sigma, \delta)$ for which it is undecidable, given $u \in \Sigma^+$, whether the orbit $Q^* \circ u^\omega$ of the periodic word $u^\omega$ is finite (Proposition 4.3).
2. It is undecidable, given a complete and reversible S-automaton $\mathcal T = (Q, \Sigma, \delta)$, whether some $\alpha \in \Sigma^\omega$ has a finite orbit $Q^* \circ \alpha$ (Proposition 4.4).

For complete S-automata in general, whether some $\omega$-word has an infinite orbit is equivalent to infiniteness of the automaton semigroup, and so undecidable by Gillibert's theorem (Section 4 of the source). Within complete reversible automata the same question is equivalent to the finiteness problem for automaton groups, whose decidability is open; the source calls item 2 a reciprocal problem to this finiteness problem in the reversible case. The source also shows that an automaton with an $\omega$-word of finite orbit has an ultimately periodic one (Proposition 4.1), though not always a periodic one (Proposition 4.2).

## Depends on

- [Automaton semigroups and monoids](automaton-semigroups.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Some automaton group has undecidable order problem](../../../Geometry/geometric-group-theory/branch-and-thompson-groups/finite-state-automorphisms-of-rooted-trees/algorithmic-questions/automaton-group-undecidable-order-problem.md)
- [Positive relations of automaton groups are undecidable](positive-relations-of-automaton-groups-undecidable.md)
- [Finite orbits give ultimately periodic finite orbits](finite-orbits-give-periodic-finite-orbits.md)

## Expansion

- Define the *dual* of an [S-automaton](automaton-semigroups.md) $\mathcal T=(Q,\Sigma,\delta)$ as $\partial\mathcal T=(\Sigma,Q,\partial\delta)$, where $\partial\delta$ has a transition $a\xrightarrow{p/q}b$ for each transition $p\xrightarrow{a/b}q$ of $\delta$ (D'Angeli, Francoeur, Rodaro and Wächter, 2022, §2, arXiv p. 7).
- Define the *reverse* of a finite state sequence $\boldsymbol q=q_1\cdots q_\ell$ as $\partial\boldsymbol q=q_\ell\cdots q_1$ (D'Angeli, Francoeur, Rodaro and Wächter, 2022, §2, arXiv pp. 3–4).
- Define an element $s$ of a semigroup to have *torsion* if $s^i=s^j$ for some $i\neq j$ with $i,j\ge1$ (D'Angeli, Francoeur, Rodaro and Wächter, 2022, §2, arXiv p. 4).
- Prove that, for every S-automaton $\mathcal T=(Q,\Sigma,\delta)$ and every $\boldsymbol q\in Q^+$, torsion of $\partial\boldsymbol q$ in $\mathscr S(\mathcal T)$, finiteness of $\Sigma^*\circ_{\partial}\boldsymbol q^\omega$, and finiteness of $\Sigma^*\circ_{\partial}\boldsymbol p\boldsymbol q^\omega$ for every $\boldsymbol p\in Q^*$ are equivalent, where $\circ_{\partial}$ denotes the action of the dual automaton $\partial\mathcal T$ (used without proof in D'Angeli, Francoeur, Rodaro and Wächter, 2022, §2, Theorem 2.9, arXiv p. 10, citing D. D'Angeli, D. Francoeur, E. Rodaro and J. P. Wächter, *Infinite automaton semigroups and groups have infinite orbits*, J. Algebra 553 (2020), 119–137, Theorem 3.12).
- Prove that the dual of a [G-automaton](automaton-semigroups.md) is complete and reversible (used without proof in D'Angeli, Francoeur, Rodaro and Wächter, 2022, §4, proofs of Propositions 4.3 and 4.4).

## Sources

- Daniele D'Angeli, Dominik Francoeur, Emanuele Rodaro and Jan Philipp Wächter, "On the orbits of automaton semigroups and groups", *Algebra and Discrete Mathematics* 33(1), 2022, pp. 1–29, doi:[10.12958/adm1692](https://doi.org/10.12958/adm1692); read in arXiv:2007.10273v1 ([arXiv](https://arxiv.org/abs/2007.10273v1)), whose numbering is used: the abstract, Theorems 2.4 and 2.9 in Section 2, and Section 4 (Propositions 4.1–4.4 and the proofs of Propositions 4.3 and 4.4).
