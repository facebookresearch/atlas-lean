# Modal unification encodes Minsky configuration reachability

Let $P$ be a [deterministic two-register Minsky program](../../../TheoryOfComputation/models-of-computation-and-computability/ram-and-alternative-models/counter-machines/two-register-minsky-programs-and-reachability.md) and $\mathfrak a$ a configuration such that no algorithm decides, given $\mathfrak b\in\mathbb N^3$, whether $P:\mathfrak a\to\mathfrak b$; Wolter and Zakharyaschev fix such a pair in §2. Let $\psi(\mathfrak b)$ be the [modal formula for the target configuration](minsky-reachability-modal-formula.md). If $L$ is a normal modal logic with the universal modality and $\mathbf K_u\subseteq L\subseteq\mathbf{K4}_u$, then for each $\mathfrak b\in\mathbb N^3$,

$$
P:\mathfrak a\to\mathfrak b \quad\Longleftrightarrow\quad \psi(\mathfrak b)\text{ is unifiable in }L.
$$

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../TheoryOfComputation/models-of-computation-and-computability/ram-and-alternative-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)
- [The modal formula encoding a Minsky reachability query](minsky-reachability-modal-formula.md)
- [Normal modal logics with the universal modality](normal-modal-logics-with-the-universal-modality.md)
- [Unification problem for a modal logic](unification-problem-for-a-modal-logic.md)

## Proof depends on

- [The markers and selectors in Chagrov's frame](chagrov-frame-markers-and-selectors.md)
- [The Minsky instruction formula is valid in Chagrov's frame](minsky-program-formula-valid-in-chagrov-frame.md)
- [Truth of universal possibility](satisfies-some.md)
- [Substitution induces a valuation](satisfies-subst-2.md)
- [Soundness of $\mathbf{K4}_u$ on transitive frames](sound-3.md)

## Expansion

For an unreachable $\mathfrak b$, Chagrov's frame validates $AxP$ and contains the point for $\mathfrak a$, but has no point for $\mathfrak b$. The variable-free consequent $C(\mathfrak b)$ is false throughout the frame. Validity of $AxP$ under every valuation gives validity of every substitution instance of it, so every substitution instance of $\psi(\mathfrak b)$ is refuted in this transitive frame and lies outside $\mathbf{K4}_u$.

For a reachable $\mathfrak b$, the source uses a finite run from $\mathfrak a$ to $\mathfrak b$. Its defect formulas record the first missing coded configuration in a frame, and its substitution for the two variables is built from these defect formulas and the appropriate counter markers. The argument seeks validity of the substituted implication on **arbitrary** frames and then uses the characterization of $\mathbf K_u$ in Fact 2.1. A good expansion verifies the arbitrary-frame marker and selector identities used in this direction, including the zero-register cases, and records the resulting proof prerequisites. The properties of the designated transitive frame alone are not the required arbitrary-frame identities.

## Sources

- F. Wolter and M. Zakharyaschev, “Undecidability of the unification and admissibility problems for modal and description logics,” *ACM Transactions on Computational Logic* 9(4), article 25, 2008, [doi:10.1145/1380572.1380574](https://doi.org/10.1145/1380572.1380574); read as the [authors' accepted manuscript, March 2007, 19 pp.](https://titan.dcs.bbk.ac.uk/~michael/uni0.pdf). Locators refer to that manuscript: §2, p. 4, Fact 2.1; pp. 7–11, Lemma 2.6, including defect formulas and substitution (2)–(3) on p. 8.
