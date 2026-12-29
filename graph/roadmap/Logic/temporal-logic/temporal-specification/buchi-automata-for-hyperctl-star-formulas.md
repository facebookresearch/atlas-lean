# Büchi automata for HyperCTL* formulas

Consider [HyperCTL*](hyperctl-star.md) formulas in negation normal form, built from the literals $a_\pi$ and $\neg a_\pi$ with $\wedge$, $\vee$, $\mathbf X$, $\mathbf U$, $\mathbf R$, $\exists \pi$ and $\forall \pi$. The size $|\psi|$ of a formula is the number of its symbols, where a literal counts as one symbol.

**Level.** The level $h(\psi)$ is $0$ if $\psi$ has no quantifier. It is the maximum over the immediate subformulas if $\psi$ begins with a connective or a temporal operator. For $\psi = \exists \pi. \chi$ it is $h(\chi)$ if $\chi$ begins with $\exists$, and $h(\chi) + 1$ otherwise, and the same holds for $\forall$. So a block of equal quantifiers counts once, and temporal operators do not raise the level. A [HyperLTL](hyperltl.md) formula with $m$ alternations in its nonempty prefix of quantifiers has level $m + 1$.

**Statement.** Let $T_0(z) = z$ and $T_{j+1}(z) = 2^{T_j(z)}$. There is a constant $c$ with the following property. Let $K$ be a finite total Kripke structure with a set $Q$ of states, and let $\psi$ be a formula that begins with $\exists$ and has the free path variables $\pi_1, \dots, \pi_j$, where $\pi_j$ was quantified last. Then there is a nondeterministic Büchi automaton $A_\psi$ over the alphabet $Q^j$ with

$$
\log_2 |A_\psi| \le T_{h(\psi) - 1} \bigl( c \, |\psi| \log_2 ( |Q| + 1 ) \bigr)
$$

states that accepts a word $(p_1, \dots, p_j)$ of paths of $K$ if and only if the assignment $\pi_i \mapsto p_i$ satisfies $\psi$ in $K$.

## Depends on

- [HyperCTL*](hyperctl-star.md)
- [HyperLTL](hyperltl.md)
- [Kripke structures with initial states](kripke-structures-with-initial-states.md)
- [Büchi acceptance condition](../../../TheoryOfComputation/omega-automata-and-games/emptiness-of-b-chi-automata/mem-language-iff.md)

## Proof depends on

- [Vardi–Wolper translation with an exponential state bound](../model-checking-and-infinite-state-verification/model-checking-for-linear-temporal-logic/exists-buchi-card-le.md)
- [Alternating Büchi automata](../../../TheoryOfComputation/omega-automata-and-games/alternating-automata/alternating-buchi-automata.md)
- [Miyano–Hayashi theorem](../../../TheoryOfComputation/omega-automata-and-games/alternating-automata/miyano-hayashi-theorem.md)
- [States of the rank-based Büchi complement](../../../TheoryOfComputation/omega-automata-and-games/boolean-closure-of-b-chi-automata/rank-state.md), for the number of states of the complement
- [The rank-based complement accepts exactly the rejected words](../../../TheoryOfComputation/omega-automata-and-games/boolean-closure-of-b-chi-automata/language-rank-complement.md)
- [Degeneralization preserves the language](../../../TheoryOfComputation/omega-automata-and-games/generalized-b-chi-automata/language-to-buchi.md), for the product of several automata

## Expansion

First compare the construction with B. Finkbeiner, M. N. Rabe and C. Sánchez, *Algorithms for Model Checking HyperLTL and HyperCTL\** (CAV 2015) (not read; unverified). A good expansion guesses the positions at which the quantified subformulas hold and checks the guesses, for existential subformulas with alternating automata, and for universal ones by complementation.

## Sources

- M. R. Clarkson, B. Finkbeiner, M. Koleini, K. K. Micinski, M. N. Rabe and C. Sánchez, "Temporal logics for hyperproperties", *Principles of Security and Trust (POST 2014)*, Lecture Notes in Computer Science 8414, Springer, 2014, pp. 265–284, extended version arXiv:1401.4492, <https://arxiv.org/abs/1401.4492>, Section 6, proof of Theorem 5 (not read; unverified), for a bound through quantified propositional temporal logic.

The construction given here, the notion of level and the proof are derived here.
