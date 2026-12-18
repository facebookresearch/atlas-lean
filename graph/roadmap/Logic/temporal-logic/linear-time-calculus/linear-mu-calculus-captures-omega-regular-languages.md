# The linear-time μ-calculus captures the ω-regular languages

Let $\Sigma$ be a finite set of atomic propositions. An $\omega$-language $L \subseteq (2^\Sigma)^\omega$ is definable at position $0$ by a [closed](closed.md) [linear-time μ-calculus formula](linear-mu-formula.md) over $\Sigma$, meaning that there is a closed formula $\varphi$ over $\Sigma$ such that

$$L = \{\alpha : \mathbb{N} \to 2^\Sigma \mid \text{$\varphi$ holds at position $0$ of $\alpha$ in the empty environment}\}$$

under [satisfaction](sat.md) with valuation $(t, p) \mapsto (p \in \alpha(t))$, if and only if $L$ is $\omega$-regular, meaning that $L$ is recognized by some finite-state nondeterministic [Büchi automaton](../../../TheoryOfComputation/omega-automata-and-games/emptiness-of-b-chi-automata/mem-language-iff.md) over $2^\Sigma$.

In the degenerate case $\Sigma = \emptyset$, the alphabet $2^\emptyset = \{\emptyset\}$ has one letter and both classes consist of $\emptyset$ (defined by $\bot$) and $\{\emptyset^\omega\}$ (defined by $\top$).

## Depends on

- [Formulas of the linear-time μ-calculus](linear-mu-formula.md)
- [Closed linear μ-calculus formula](closed.md)
- [Satisfaction of linear μ-calculus formulas](sat.md)
- [Büchi acceptance condition](../../../TheoryOfComputation/omega-automata-and-games/emptiness-of-b-chi-automata/mem-language-iff.md)

## Proof depends on

- [Every finite-state Büchi automaton translates to a linear-time μ-calculus formula](buchi-automaton-to-linear-mu-formula.md)
- [Every closed linear-time μ-calculus formula translates to a finite-state Büchi automaton](linear-mu-formula-to-buchi-automaton.md)

## Sources

- M. Dam, "Fixed points of Büchi automata", in *Foundations of Software Technology and Theoretical Computer Science (FSTTCS 1992)*, Lecture Notes in Computer Science 652, Springer, 1992, pp. 39-50, [doi:10.1007/3-540-56287-7_93](https://doi.org/10.1007/3-540-56287-7_93); read in the [author's copy](https://www.csc.kth.se/~mfd/Papers/fba.pdf), Abstract and Section 1 (p. 1), Section 2, eq. (1) (p. 3), Theorem 1 (p. 4), and Theorems 5 and 7 (pp. 8, 10).
- M. Dam, "CTL* and ECTL* as fragments of the modal μ-calculus", *Theoretical Computer Science* 126(1):77-96, 1994, [doi:10.1016/0304-3975(94)90269-0](https://doi.org/10.1016/0304-3975%2894%2990269-0); read in the [author's copy](https://www.csc.kth.se/~mfd/Papers/CTLStarECTLStar.pdf), Section 9, Theorem 9.1 (pp. 17-18).
- J. Bradfield and C. Stirling, "Modal mu-calculi", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Elsevier, 2007, pp. 721-756, [doi:10.1016/S1570-2464(07)80015-2](https://doi.org/10.1016/S1570-2464%2807%2980015-2); read in the [authors' copy](https://www.pure.ed.ac.uk/ws/files/16483207/Modal_Mu_Calculi.pdf), Section 4.3 (p. 14).
