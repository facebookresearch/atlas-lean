# Reachability from a fixed configuration of a fixed Minsky program is undecidable

There exist a [deterministic two-register Minsky program](two-register-minsky-programs-and-reachability.md) $P$ and a configuration $\mathfrak a\in\mathbb N^3$ such that no algorithm decides, given $\mathfrak b\in\mathbb N^3$, whether $P:\mathfrak a\to\mathfrak b$. Both the program and the initial configuration are fixed; the input is the full target configuration, not just its instruction label.

## Depends on

- [Two-register Minsky programs and finite-run reachability](two-register-minsky-programs-and-reachability.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Recognizability of halting on input $0$](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md)
- [Undecidability of halting on input $0$](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [Computable enumeration of a recognizable set](../../computability/enumerators/exists-enumerator.md)
- [A one-input register program for any partial recursive function](../partrec-to-urm.md)
- [Step-by-step simulation of finitely many counters by two using prime exponents](../../turing-machines/universal-machines/tag-and-counter-universality/minsky-k-counter-to-two-counter-prime-encoding.md)
- [Preservation of decidability under computable preimages](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Wolter and Zakharyaschev recall this fixed-program fact, citing Chagrov and Chagrov–Zakharyaschev. A good expansion records the prerequisites of a proof with the same fixed program, fixed starting configuration and variable target triple. The [universality of two-counter machines](two-counter-machines-are-universal.md) is related, but the variable-program halting problem is not the fixed-program reachability statement.

The remaining result is an exact visit criterion. For some fixed program $P$, starting configuration $\mathfrak a$ and label $s$, the run of $P$ from $\mathfrak a$ reaches $(s,2^{n(c)},0)$ exactly for those partial recursive codes $c$ that halt on input $0$. Here $n(c)$ is the primitive recursive encoding of $c$ as a natural number.

## Sources

- F. Wolter and M. Zakharyaschev, “Undecidability of the unification and admissibility problems for modal and description logics,” *ACM Transactions on Computational Logic* 9(4), article 25, 2008, [doi:10.1145/1380572.1380574](https://doi.org/10.1145/1380572.1380574); read as the [authors' accepted manuscript, March 2007, 19 pp.](https://titan.dcs.bbk.ac.uk/~michael/uni0.pdf). Locator refers to that manuscript: §2, p. 5, the fixed-program fact.
- M. Zakharyaschev, F. Wolter and A. Chagrov, “Advanced Modal Logic,” in D. M. Gabbay and F. Guenthner (eds.), *Handbook of Philosophical Logic*, 2nd ed., vol. 3, Kluwer, 2001, pp. 83–266; read as the [authors' copy](https://titan.dcs.bbk.ac.uk/~michael/WolterCh.ps), §4.4, p. 155 of that copy (fixed program and fixed starting configuration, credited to Chagrov 1990b).
