# The Minsky instruction formula is valid in Chagrov's frame

Let $P$ be a [deterministic two-register Minsky program](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) and $\mathfrak a$ a configuration such that no algorithm decides, given $\mathfrak b\in\mathbb N^3$, whether $P:\mathfrak a\to\mathfrak b$; Wolter and Zakharyaschev fix such a pair in §2. In the [transitive frame](chagrov-configuration-frame.md) $\mathfrak F(P,\mathfrak a)$, the [program formula](minsky-reachability-modal-formula.md) $AxP$ is valid: at every world it is true under every valuation of the propositional variables.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Chagrov's transitive configuration frame](chagrov-configuration-frame.md)
- [The modal formula encoding a Minsky reachability query](minsky-reachability-modal-formula.md)
- [Normal modal logics with the universal modality](normal-modal-logics-with-the-universal-modality.md)

## Proof depends on

- [The markers and selectors in Chagrov's frame](chagrov-frame-markers-and-selectors.md)
- [Truth of the relational box](satisfies-box.md)
- [Truth of universal possibility](satisfies-some.md)
- [The second-register increment clause is valid in Chagrov's frame](../unification/chagrov-second-register-increment-clause-valid.md)
- [The zero-branch clauses are valid in Chagrov's frame](../unification/chagrov-zero-branch-clauses-valid.md)

## Proof sketch

The source gives the case of a first-register increment $s\to\langle t,1,0\rangle$. If $\exists\varepsilon(s,S_1,S_2)$ holds under a valuation, its witness is a configuration world $e(s,k,l)$ with $S_1$ at $a_k^1$ and $S_2$ at $a_l^2$. The instruction reaches $\langle t,k+1,l\rangle$, so the frame has $e(t,k+1,l)$. The selector assertion gives $T_1$ at $a_{k+1}^1$, and the new configuration world witnesses $\exists\varepsilon(t,T_1,S_2)$. The source leaves the other instruction cases to the reader.

## Expansion


The proof sketch covers the first-register increment. The linked lemmas cover the second-register increment and both zero branches. For each positive-decrement branch, it remains to show how the successor selector at a positive register index supplies the base selector at the preceding index, and then to use the reachable successor configuration as the witness for the consequent.

## Sources

- F. Wolter and M. Zakharyaschev, “Undecidability of the unification and admissibility problems for modal and description logics,” *ACM Transactions on Computational Logic* 9(4), article 25, 2008, [doi:10.1145/1380572.1380574](https://doi.org/10.1145/1380572.1380574); read as the [authors' accepted manuscript, March 2007, 19 pp.](https://titan.dcs.bbk.ac.uk/~michael/uni0.pdf). Locators refer to that manuscript: §2, p. 7, Lemma 2.4 and its proof.
