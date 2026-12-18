# Ouaknine–Worrell decidability of MTL over finite timed words

Over finite timed words, satisfiability and model checking of full metric temporal logic, punctual constraints included, are decidable, though with complexity that is not primitive recursive.

**Theorem (Ouaknine and Worrell, 2007).** Consider metric temporal logic MTL with the timed until operator $\mathbf U_I$ for intervals $I \subseteq \mathbb R_{\ge 0}$ with endpoints in $\mathbb N \cup \{\infty\}$, interpreted pointwise over finite timed words $(a_1, t_1) \cdots (a_n, t_n)$ with $0 \le t_1 \le \cdots \le t_n$ real time stamps. The satisfiability problem of MTL over finite timed words, and the problem of whether all finite timed words accepted by a timed automaton satisfy an MTL formula, are decidable. Both problems are non-primitive recursive.

## Expansion

Each MTL formula is translated into a one-clock alternating timed automaton. Over finite words, emptiness of such automata is decided by abstracting configurations, finite sets of locations with clock fractional parts, into words over a finite alphabet ordered by subword embedding, which yields a well-structured transition system whose coverability is decidable. The lower bound encodes lossy channel systems, whose reachability is non-primitive recursive.

Key unstated prerequisites needed before this node is ready for formalization:

- One-clock alternating timed automata and their configuration abstraction
- Well-quasi-ordering of configurations by subword embedding and coverability in well-structured systems

## Depends on

None.

## Proof depends on

- [Coverability is decidable for well-structured transition systems](../../timed-and-infinite-state-verification/coverability-is-decidable-for-well-structured.md)
- [Verification of lossy channel systems is not primitive recursive](../../model-checking-for-linear-temporal-logic/infinite-state-and-parameterized-verification/schnoebelen-lossy-channel-nonprimitive.md)

## Sources

- J. Ouaknine and J. Worrell, "On the decidability and complexity of metric temporal logic over finite words", Logical Methods in Computer Science 3(1) (2007), Paper 8, [doi:10.2168/LMCS-3(1:8)2007](https://doi.org/10.2168/LMCS-3%281:8%292007) (main theorems).
