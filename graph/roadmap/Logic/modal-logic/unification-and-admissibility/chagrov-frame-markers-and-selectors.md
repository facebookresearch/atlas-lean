# The markers and selectors in Chagrov's frame

Let $P$ be a [deterministic two-register Minsky program](../../../TheoryOfComputation/models-of-computation-and-computability/ram-and-alternative-models/counter-machines/two-register-minsky-programs-and-reachability.md) and $\mathfrak a$ a configuration such that no algorithm decides, given $\mathfrak b\in\mathbb N^3$, whether $P:\mathfrak a\to\mathfrak b$; Wolter and Zakharyaschev fix such a pair in §2. In [Chagrov's frame](chagrov-configuration-frame.md) $\mathfrak F(P,\mathfrak a)$, the [modal coding formulas](minsky-reachability-modal-formula.md) have these interpretations:

- Each variable-free chain marker $\alpha_j^i$ holds exactly at $a_j^i$.
- The formula $\varepsilon(t,\alpha_k^1,\alpha_l^2)$ holds exactly at $e(t,k,l)$ if that world belongs to the frame, and nowhere if it does not.
- For each $i=1,2$ and each valuation, $S_i$ can hold at at most one world, of the form $a_j^i$; $T_i$ can hold at at most one world, of the form $a_j^i$ with $j>0$. If $S_i$ holds at $a_j^i$, then $T_i$ holds at $a_{j+1}^i$.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../TheoryOfComputation/models-of-computation-and-computability/ram-and-alternative-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Chagrov's transitive configuration frame](chagrov-configuration-frame.md)
- [The modal formula encoding a Minsky reachability query](minsky-reachability-modal-formula.md)
- [Normal modal logics with the universal modality](normal-modal-logics-with-the-universal-modality.md)

## Proof depends on

- [Truth of the relational box](satisfies-box.md)

## Expansion

A good expansion checks that each chain marker singles out its chain world, then verifies the configuration-world characterization and the selector assertions under arbitrary valuations of $p_1,p_2$. The assertions here concern the designated frame, not arbitrary frames.

## Sources

- F. Wolter and M. Zakharyaschev, “Undecidability of the unification and admissibility problems for modal and description logics,” *ACM Transactions on Computational Logic* 9(4), article 25, 2008, [doi:10.1145/1380572.1380574](https://doi.org/10.1145/1380572.1380574); read as the [authors' accepted manuscript, March 2007, 19 pp.](https://titan.dcs.bbk.ac.uk/~michael/uni0.pdf). Locators refer to that manuscript: §2, pp. 5–6, the frame and the paragraphs characterizing its points and describing $\pi_1,\pi_2,\tau_1,\tau_2$; pp. 7–8 for the use of the characterization when a target point is absent.
