# Ouaknine–Worrell decidability of MTL over finite timed words

Over finite timed words, satisfiability and model checking of full metric temporal logic, punctual constraints included, are decidable, though with complexity that is not primitive recursive.

**Theorem (Ouaknine and Worrell, 2007).** Consider metric temporal logic MTL with the timed until operator $\mathbf U_I$ for intervals $I \subseteq \mathbb R_{\ge 0}$ with endpoints in $\mathbb N \cup \{\infty\}$, interpreted pointwise over finite timed words $(a_1, t_1) \cdots (a_n, t_n)$ with $0 \le t_1 \le \cdots \le t_n$ real time stamps. The satisfiability problem of MTL over finite timed words, and the problem of whether all finite timed words accepted by a timed automaton satisfy an MTL formula, are decidable. Both problems are non-primitive recursive.

## Expansion

Each MTL formula is translated into a one-clock alternating timed automaton. Over finite words, emptiness of such automata is decided by abstracting configurations, which are finite sets of pairs of a location and a clock value, into words over a finite alphabet: the pairs are grouped by the fractional parts of their clock values, in increasing order, and in each group the clock values are replaced by their regions, so that a letter is a set of pairs of a location and a region. One word lies below another if it embeds into it as a subword such that each letter is contained in the letter that it is mapped to. By Higman's lemma this is a well-quasi-order.

A smaller configuration has fewer obligations. It can answer each step of a larger one by at most one step, after which it lies below the larger one again, and if the larger one is accepting, it is accepting too. (In the opposite direction this fails: an additional obligation can forbid a letter or destroy acceptance, so the usual algorithm for the coverability of an upward-closed set does not apply.) Hence one can search forward from the initial configuration and stop at every configuration that lies above one of its ancestors, since every accepting run from there is matched by an accepting run from the ancestor that is not longer. Each configuration has finitely many successors, and by the well-quasi-order no branch is infinite, so the search is finite. It decides whether an accepting configuration is reachable. The lower bound encodes lossy channel systems, whose reachability is non-primitive recursive.

Key unstated prerequisites needed before this node is ready for formalization:

- One-clock alternating timed automata and their configuration abstraction
- Higman's lemma for words over an alphabet of finite sets ordered by inclusion
- Decidability of reaching a decidable downward-closed set in a finitely branching well-structured system with downward compatibility

## Depends on

None.

## Proof depends on

- [Verification of lossy channel systems is not primitive recursive](../../model-checking-for-linear-temporal-logic/infinite-state-and-parameterized-verification/schnoebelen-lossy-channel-nonprimitive.md)

## Sources

- J. Ouaknine and J. Worrell, "On the decidability and complexity of metric temporal logic over finite words", Logical Methods in Computer Science 3(1) (2007), Paper 8, [doi:10.2168/LMCS-3(1:8)2007](https://doi.org/10.2168/LMCS-3%281:8%292007) (Section 4: Definitions 4.11 and 4.14, Proposition 4.16 and Theorems 4.15 and 4.17 for the abstraction and the decision procedure).
