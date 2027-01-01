# Automata-theoretic decision procedure for linear-time μ-calculus satisfiability

Let $\mathcal{P}$ be a finite set of atomic propositions, let $\varphi$ be a [closed](closed.md) [linear-time μ-calculus formula](linear-mu-formula.md) over $\mathcal{P}$ (in particular, taking $\mathcal{P}$ to be the finite set of atoms occurring in $\varphi$ when atoms are in $\mathbb{N}$), and let $A_\varphi$ be the finite-state nondeterministic [Büchi automaton](../../../TheoryOfComputation/omega-automata-and-games/emptiness-of-b-chi-automata/mem-language-iff.md) of [Exponential-size Büchi automaton for a linear-time μ-calculus formula](exponential-buchi-automaton-for-linear-mu-formula.md).

1. (*Correctness.*) The formula $\varphi$ is [satisfiable](../../../TheoryOfComputation/completeness-other-classes/satisfiability-and-model-checking-for-the-linear/linear-mu-sat.md) if and only if $L_\omega(A_\varphi) \ne \emptyset$, and equivalently if and only if $A_\varphi$ has a [lasso](../../../TheoryOfComputation/omega-automata-and-games/emptiness-of-b-chi-automata/has-lasso.md) (an accepting state reachable from an initial state and lying on a nonempty cycle).
2. (*Complexity.*) Under the bitstring decision problem [linear μ-calculus satisfiability](../../../TheoryOfComputation/completeness-other-classes/satisfiability-and-model-checking-for-the-linear/linear-mu-sat-dec.md), an input bitstring is decoded as a list of natural-number tokens and parsed into $\varphi$ via [decoding a linear μ-calculus token list](linear-mu-decode-list.md) (matching the polynomial-size [token-list encoding](linear-mu-tokens.md), rather than the separate pairing code), rejecting malformed bitstrings, failed parses and non-closed formulas. Deciding whether $A_\varphi$ has a lasso on the fly in nondeterministic polynomial space and applying Savitch's theorem places [linear μ-calculus satisfiability](../../../TheoryOfComputation/completeness-other-classes/satisfiability-and-model-checking-for-the-linear/linear-mu-sat-dec.md) in [PSPACE](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md).

Degenerate cases are included: malformed bitstrings, unparseable token lists and non-closed formulas are rejected; a closed formula with no atomic propositions (such as $\top$ or $\bot$) is evaluated over the one-letter alphabet $2^\emptyset = \{\emptyset\}$. The matching PSPACE-hardness and completeness statement for satisfiability, validity and model checking is stated on [The model checking, satisfiability and validity problems of the linear modal μ-calculus are PSPACE-complete](../../../TheoryOfComputation/completeness-other-classes/satisfiability-and-model-checking-for-the-linear/linear-mu-calculus-pspace-complete.md).

## Depends on

- [Formulas of the linear-time μ-calculus](linear-mu-formula.md)
- [Closed linear μ-calculus formula](closed.md)
- [Satisfaction of linear μ-calculus formulas](sat.md)
- [Token-list encoding of linear μ-calculus formulas](linear-mu-tokens.md)
- [Decoding a linear μ-calculus token list to a formula](linear-mu-decode-list.md)
- [Exponential-size Büchi automaton for a linear-time μ-calculus formula](exponential-buchi-automaton-for-linear-mu-formula.md)
- [Satisfiability of a linear μ-calculus formula](../../../TheoryOfComputation/completeness-other-classes/satisfiability-and-model-checking-for-the-linear/linear-mu-sat.md)
- [Linear μ-calculus satisfiability as a decision problem](../../../TheoryOfComputation/completeness-other-classes/satisfiability-and-model-checking-for-the-linear/linear-mu-sat-dec.md)
- [Polynomial space for decision problems](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)
- [Büchi acceptance condition](../../../TheoryOfComputation/omega-automata-and-games/emptiness-of-b-chi-automata/mem-language-iff.md)
- [Lasso of a Büchi automaton](../../../TheoryOfComputation/omega-automata-and-games/emptiness-of-b-chi-automata/has-lasso.md)

## Proof depends on

- [Lasso characterization of Büchi nonemptiness](../../../TheoryOfComputation/omega-automata-and-games/emptiness-of-b-chi-automata/language-nonempty-iff-has-lasso.md)
- [Savitch's theorem: NPSPACE = PSPACE](../../../TheoryOfComputation/complexity-classes/savitch.md)

## Sources

- M. Y. Vardi, "A temporal fixpoint calculus", in *Proceedings of the 15th ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL 1988)*, ACM, 1988, pp. 250-259, [doi:10.1145/73560.73582](https://doi.org/10.1145/73560.73582); read in the [author's copy](https://www.cs.rice.edu/~vardi/papers/popl88rj.pdf), Section 1 (p. 3), Theorem 4.4 (p. 11) and Corollary 4.6 (p. 12).
