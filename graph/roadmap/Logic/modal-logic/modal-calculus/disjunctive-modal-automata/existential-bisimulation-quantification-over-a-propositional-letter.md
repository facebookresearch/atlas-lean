# Existential bisimulation quantification over a propositional letter

**Definition.** Let $\varphi$ be a [closed](../closed.md) [modal μ-calculus formula](../mu-formula.md) and let $P$ be a propositional letter in its vocabulary. Let $M$ be a transition structure with a designated root in the vocabulary obtained by omitting $P$. The *existential bisimulation quantifier* $\tilde{\exists}P$ is interpreted as follows: $M$ satisfies $\tilde{\exists}P.\varphi$ at its root if there is a rooted structure $N$ in the original vocabulary such that $\varphi$ holds at the root of $N$ and, after discarding the valuation of $P$ in $N$, the two roots are related by a [bisimulation](../../bisimulation/bisimulation.md). The comparison retains every action label and every propositional letter other than $P$ in the original vocabulary.

## Depends on

- [Closed modal μ-calculus formula](../closed.md)
- [Formulas of the modal μ-calculus](../mu-formula.md)
- [Bisimulation](../../bisimulation/bisimulation.md)

## Proof depends on

None.

## Sources

- J. Bradfield and C. Stirling, “Modal mu-calculi”, in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Elsevier, 2007, 721–756, [doi:10.1016/S1570-2464(07)80015-2](https://doi.org/10.1016/S1570-2464%2807%2980015-2); [authors’ copy](https://www.pure.ed.ac.uk/ws/files/16483207/Modal_Mu_Calculi.pdf), §8.3, p. 25, fourth paragraph (the satisfaction condition for the quantifier).
