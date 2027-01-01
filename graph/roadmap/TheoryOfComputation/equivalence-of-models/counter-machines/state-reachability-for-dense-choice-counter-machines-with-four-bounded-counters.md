# State reachability for dense-choice counter machines with four bounded counters is undecidable

Control-state reachability is undecidable for dense-choice counter machines with four purely dense-choice counters, even when every counter must stay between $0$ and $1$, an update that would leave this range crashing, and is compared only with $0$ and $1$.

**Proposition.** No [algorithm](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) decides, given a purely-DCM $M$ with four $1$-testable counters, in the sense of [dense-choice counter machines](dense-choice-counter-machines.md), and a control state $s$, whether $s$ occurs on some accepting run of $M$ along which every counter stays at most $1$. Equivalently, this is state reachability when, as in the source (§3.1, p. 13), an update that would take a counter above $1$ crashes like one that would take it below $0$, so that all four counters are $1$-bounded. Under the same convention, the state reachability problem is therefore undecidable for bounded purely-DCMs (Proposition 3.1).

## Remarks

The source's claims beyond the statement above. Integer counters that are bounded take finitely many values, which the control states can record, whereas bounded dense-choice counters still take infinitely many (§3.1, p. 13). For a single bounded $k$-testable counter the binary reachability relation can be defined by a mixed formula, a formula of a decidable logic (Proposition 3.2, §3.2, p. 14), and the source's table leaves open the cases of two and three bounded $k$-testable purely dense-choice counters (its column of bounded $k$-DCMs; §3, p. 13).

## Depends on

- [Dense-choice counter machines](dense-choice-counter-machines.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](two-counter-machines-are-universal.md)
- [Decidability transfers along mapping reductions](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- F. Bouchy, A. Finkel and P. San Pietro, *Dense-choice counter machines revisited*, in *Proceedings of the International Workshop on Verification of Infinite-State Systems (INFINITY 2009)*, Electronic Proceedings in Theoretical Computer Science 10, pp. 3–22, 2009, doi:10.4204/EPTCS.10.1, read as arXiv:0911.3405v1, the proceedings version: the summary table and bounded counters (§3 and §3.1, p. 13); Proposition 3.1 and its proof (§3.1, pp. 13–14); Proposition 3.2 (§3.2, p. 14). <https://arxiv.org/abs/0911.3405v1>
