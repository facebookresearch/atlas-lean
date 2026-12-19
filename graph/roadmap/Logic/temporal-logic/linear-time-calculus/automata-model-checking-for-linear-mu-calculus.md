# Automata-theoretic model checking of finite transition systems for the linear-time μ-calculus

Let $P = (S, I, T, V)$ be a finite total [Kripke structure](../temporal-specification/kripke-structures-with-initial-states.md) over a finite set $\mathcal{P}$ of atomic propositions (so $S$ is finite, $I \subseteq S$, $T \subseteq S \times S$ satisfies $\forall s \in S,\, \exists t \in S,\, (s, t) \in T$, and $V : S \to 2^{\mathcal{P}}$), and let $\varphi$ be a [closed](closed.md) [linear-time μ-calculus formula](linear-mu-formula.md) over $\mathcal{P}$.

1. (*Automata-theoretic reduction.*) Let $A_P$ be the [Büchi automaton of the transition system](../model-checking-and-infinite-state-verification/model-checking-for-linear-temporal-logic/system-automaton.md) (with state set $S$, initial states $I$, all states accepting, and transitions $s \xrightarrow{s} t$ whenever $(s, t) \in T$), and let $A_{\neg\varphi}$ be the position-$0$ finite-state nondeterministic [Büchi automaton](../../../TheoryOfComputation/omega-automata-and-games/emptiness-of-b-chi-automata/mem-language-iff.md) over $2^{\mathcal{P}}$ given by [Every closed linear-time μ-calculus formula translates to a finite-state Büchi automaton](linear-mu-formula-to-buchi-automaton.md) for the [dual negation](neg.md) $\neg\varphi$ (accepting precisely the infinite words where $\neg\varphi$ [holds](sat.md) at position $0$ in the empty environment, not the somewhere automaton), pulled back along $V : S \to 2^{\mathcal{P}}$ to read letters in $S$ (a transition $q \xrightarrow{s} q'$ exists iff $q \xrightarrow{V(s)} q'$ exists in $A_{\neg\varphi}$). Then every infinite path $\pi : \mathbb{N} \to S$ of $P$ starting in $I$ satisfies $\varphi$ at position $0$ along $t \mapsto V(\pi(t))$ (agreeing with [linear μ-calculus model checking on a finite Kripke structure](../../../TheoryOfComputation/completeness-other-classes/satisfiability-and-model-checking-for-the-linear/linear-mu-model-check.md) when $I = \{s_0\}$) if and only if the [product automaton](../model-checking-and-infinite-state-verification/model-checking-for-linear-temporal-logic/product.md) of $P$ and $A_{\neg\varphi}$ accepts no infinite word, equivalently $L_\omega(A_P) \cap L_\omega(A_{\neg\varphi}) = \emptyset$. When $I = \emptyset$, both sides hold vacuously because $L_\omega(A_P) = \emptyset$.
2. (*Program and specification complexity.*) For finite total Kripke structures and specifications in Vardi's logic $\mu\mathrm{TL}$ (which extends $\nu\mathrm{TL}$ with past temporal connectives), automata-theoretic model checking via emptiness of the product automaton decides universal path satisfaction with complexity co-NLOGSPACE-complete in the size of the transition system (for a fixed specification) and PSPACE-complete in the size of the specification (for a fixed transition system). Closed linear-time μ-calculus ($\nu\mathrm{TL}$) formulas are $\mu\mathrm{TL}$ sentences without past connectives, so for them the problem is in co-NLOGSPACE for each fixed specification and in PSPACE for each fixed transition system.

## Depends on

- [Formulas of the linear-time μ-calculus](linear-mu-formula.md)
- [Closed linear μ-calculus formula](closed.md)
- [Dual negation of linear μ-calculus formulas](neg.md)
- [Satisfaction of linear μ-calculus formulas](sat.md)
- [Every closed linear-time μ-calculus formula translates to a finite-state Büchi automaton](linear-mu-formula-to-buchi-automaton.md)
- [Kripke structures with initial states](../temporal-specification/kripke-structures-with-initial-states.md)
- [Linear μ-calculus model checking on a finite Kripke structure](../../../TheoryOfComputation/completeness-other-classes/satisfiability-and-model-checking-for-the-linear/linear-mu-model-check.md)
- [Büchi automaton of a transition system](../model-checking-and-infinite-state-verification/model-checking-for-linear-temporal-logic/system-automaton.md)
- [Product of a transition system with a Büchi recognizer](../model-checking-and-infinite-state-verification/model-checking-for-linear-temporal-logic/product.md)
- [Büchi acceptance condition](../../../TheoryOfComputation/omega-automata-and-games/emptiness-of-b-chi-automata/mem-language-iff.md)
- [Polynomial space for decision problems](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [Duality](sat-neg.md)
- [Exponential-size Büchi automaton for a linear-time μ-calculus formula](exponential-buchi-automaton-for-linear-mu-formula.md)
- [Product accepts exactly the runs accepted by the recognizer](../model-checking-and-infinite-state-verification/model-checking-for-linear-temporal-logic/mem-product-iff.md)
- [Lasso characterization of Büchi nonemptiness](../../../TheoryOfComputation/omega-automata-and-games/emptiness-of-b-chi-automata/language-nonempty-iff-has-lasso.md)
- [ST-connectivity is NL-complete](../../../TheoryOfComputation/completeness-other-classes/directed-s-t-connectivity/stcon-nl-complete.md)
- [Savitch's theorem: NPSPACE = PSPACE](../../../TheoryOfComputation/complexity-classes/savitch.md)
- [Satisfiability, validity and model checking of LTL are PSPACE-complete](../../../TheoryOfComputation/completeness-other-classes/satisfiability-and-model-checking-for-linear-tem/ltl-pspace-complete.md)

## Sources

- M. Y. Vardi, "A temporal fixpoint calculus", in *Proceedings of the 15th ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL 1988)*, ACM, 1988, pp. 250-259, [doi:10.1145/73560.73582](https://doi.org/10.1145/73560.73582); read in the [author's copy](https://www.cs.rice.edu/~vardi/papers/popl88rj.pdf), Section 1 (p. 3), Section 2.2 (p. 6, initial-position formula $\mathrm{init}$), Theorem 4.4 (p. 11) and Corollary 4.7 (p. 12; stated for $\mu\mathrm{TL}$, which has past connectives, so restricting to the future-only fragment $\nu\mathrm{TL}$ keeps only the co-NLOGSPACE and PSPACE upper bounds).
- M. Dam, "Fixed points of Büchi automata", in *Foundations of Software Technology and Theoretical Computer Science (FSTTCS 1992)*, Lecture Notes in Computer Science 652, Springer, 1992, pp. 39-50, [doi:10.1007/3-540-56287-7_93](https://doi.org/10.1007/3-540-56287-7_93); read in the [author's copy](https://www.csc.kth.se/~mfd/Papers/fba.pdf), Section 2 (p. 3) and Sections 4-6 (pp. 5-10), for the position-$0$ Büchi automaton of $\neg\varphi$.
