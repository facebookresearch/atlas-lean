# Every closed linear-time μ-calculus formula translates to a finite-state Büchi automaton

Let $\Sigma$ be a finite set of atomic propositions, and let $\varphi$ be a [closed](closed.md) [linear-time μ-calculus formula](linear-mu-formula.md) over $\Sigma$. Then there exists a finite-state nondeterministic [Büchi automaton](../../../TheoryOfComputation/omega-automata-and-games/emptiness-of-b-chi-automata/mem-language-iff.md) $\mathcal{A}_\varphi$ over the alphabet $2^\Sigma$ whose accepted $\omega$-language equals the position-$0$ language of $\varphi$: for every infinite word $\alpha : \mathbb{N} \to 2^\Sigma$, viewed as the valuation $(t, p) \mapsto (p \in \alpha(t))$,

$$\alpha \in L_\omega(\mathcal{A}_\varphi) \iff \text{$\varphi$ holds at position $0$ of $\alpha$ in the empty environment}.$$

Degenerate cases are included: when $\Sigma = \emptyset$, the alphabet $2^\emptyset = \{\emptyset\}$ has one letter and the position-$0$ language of $\varphi$ is either $\emptyset$ or $\{\emptyset^\omega\}$, both recognized by finite-state Büchi automata; $\bot$ is recognized by an automaton with no accepting states and $\top$ by a one-state automaton with an accepting self-loop on every letter.

## Depends on

- [Formulas of the linear-time μ-calculus](linear-mu-formula.md)
- [Closed linear μ-calculus formula](closed.md)
- [Satisfaction of linear μ-calculus formulas](sat.md)
- [Büchi acceptance condition](../../../TheoryOfComputation/omega-automata-and-games/emptiness-of-b-chi-automata/mem-language-iff.md)

## Proof depends on

- [Greatest and least fixed points of Büchi automata](fixed-point-buchi-automata.md)
- [Closed formulas do not depend on the environment](sat-closed-env.md)
- [Büchi automata are closed under union](../../../TheoryOfComputation/omega-automata-and-games/boolean-closure-of-b-chi-automata/exists-buchi-sup.md)
- [Büchi automata are closed under intersection](../../../TheoryOfComputation/omega-automata-and-games/boolean-closure-of-b-chi-automata/exists-buchi-inf.md)

## Sources

- M. Dam, "Fixed points of Büchi automata", in *Foundations of Software Technology and Theoretical Computer Science (FSTTCS 1992)*, Lecture Notes in Computer Science 652, Springer, 1992, pp. 39-50, [doi:10.1007/3-540-56287-7_93](https://doi.org/10.1007/3-540-56287-7_93); read in the [author's copy](https://www.csc.kth.se/~mfd/Papers/fba.pdf), Abstract (p. 1), Section 2, eq. (1) (p. 3), and Sections 4-6, Theorems 2, 3, 5 and 7 (pp. 5-10, compositional translation of positive-normal-form $\nu\mathrm{TL}$ formulas into finite-state Büchi automata, including the guarding step on p. 5).
