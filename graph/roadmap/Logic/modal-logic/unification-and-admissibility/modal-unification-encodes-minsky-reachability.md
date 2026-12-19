# Modal unification encodes Minsky configuration reachability

Let $P$ be a [deterministic two-register Minsky program](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) and $\mathfrak a$ a configuration such that no algorithm decides, given $\mathfrak b\in\mathbb N^3$, whether $P:\mathfrak a\to\mathfrak b$; Wolter and Zakharyaschev fix such a pair in §2. Let $\psi(\mathfrak b)$ be the [modal formula for the target configuration](minsky-reachability-modal-formula.md). If $L$ is a normal modal logic with the universal modality and $\mathbf K_u\subseteq L\subseteq\mathbf{K4}_u$, then for each $\mathfrak b\in\mathbb N^3$,

$$
P:\mathfrak a\to\mathfrak b \quad\Longleftrightarrow\quad \psi(\mathfrak b)\text{ is unifiable in }L.
$$

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [The modal formula encoding a Minsky reachability query](minsky-reachability-modal-formula.md)
- [Normal modal logics with the universal modality](normal-modal-logics-with-the-universal-modality.md)
- [Unification problem for a modal logic](unification-problem-for-a-modal-logic.md)

## Proof depends on

- [The markers and selectors in Chagrov's frame](chagrov-frame-markers-and-selectors.md)
- [The Minsky instruction formula is valid in Chagrov's frame](minsky-program-formula-valid-in-chagrov-frame.md)
- [Truth of universal possibility](satisfies-some.md)
- [Substitution induces a valuation](satisfies-subst-2.md)
- [Soundness of $\mathbf{K4}_u$ on transitive frames](sound-3.md)
- [A run defect selects the first missing configuration](../unification/minsky-run-first-missing-configuration.md)
- [The defect-guarded substitution for a Minsky run](../unification/minsky-run-ground-substitution.md)
- [A run defect fixes the substituted counter markers](../unification/minsky-run-substitution-at-a-defect.md)

## Expansion


For an unreachable target, Chagrov's transitive frame validates $AxP$ under every valuation and realizes the starting configuration but not the target, so it refutes every substitution instance. For a reachable target, on an arbitrary frame where the start is represented and the target is absent, the defect formulas identify the first missing configuration. The ground substitution then reduces at every world to the two markers assigned to that defect, using the lower index only for a positive decrement. The remaining step is to justify the selector replacements from Claims 2.7–2.8 inside the instruction clauses on arbitrary frames, including marker index zero and both zero-test branches. The corresponding properties of Chagrov's transitive frame do not suffice.

## Sources

- F. Wolter and M. Zakharyaschev, “Undecidability of the unification and admissibility problems for modal and description logics,” *ACM Transactions on Computational Logic* 9(4), article 25, 2008, [doi:10.1145/1380572.1380574](https://doi.org/10.1145/1380572.1380574); read as the [authors' accepted manuscript, March 2007, 19 pp.](https://titan.dcs.bbk.ac.uk/~michael/uni0.pdf). Locators refer to that manuscript: §2, p. 4, Fact 2.1; pp. 7–11, Lemma 2.6, including defect formulas and substitution (2)–(3) on p. 8.
