# STRONG INEQUIVALENCE OF IANOV SCHEMES is NP-complete

The STRONG INEQUIVALENCE OF IANOV SCHEMES decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: finite sets $F$ and $P$ of function and predicate symbols, a single variable $x$, and two Ianov schemes over $F$, $P$ and $x$, each a sequence $I_1, I_2, \ldots, I_m$ of instructions of the form $x \leftarrow f(x)$, "if $p(x)$ then goto $I_j$ else goto $I_k$", and halt, where $f \in F$ and $p \in P$. Each scheme is a nonempty list, every jump target satisfies $1 \le j, k \le m$, and its last instruction is not an assignment; these are the [scheme conventions](is-scheme-2.md) that the decision problem checks. Question: are the two given Ianov schemes not strongly equivalent, i.e., is there a domain set $D$, an interpretation of each $f \in F$ as a function $f : D \to D$, an interpretation of each $p \in P$ as a function $p : D \to \{T, F\}$, and an initial value $x_0 \in D$ for $x$, such that either both schemes halt with different final values for $x$ or one halts and the other doesn't?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [STRONG INEQUIVALENCE OF IANOV SCHEMES belongs to NP](strong-inequivalence-of-ianov-schemes-me.md), and [3SAT reduces to STRONG INEQUIVALENCE OF IANOV SCHEMES](sat3-dec-poly-many-one-red-strong-inequi.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The STRONG INEQUIVALENCE OF IANOV SCHEMES decision problem](strong-inequivalence-of-ianov-schemes-de.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [STRONG INEQUIVALENCE OF IANOV SCHEMES belongs to NP](strong-inequivalence-of-ianov-schemes-me.md)
- [3SAT reduces to STRONG INEQUIVALENCE OF IANOV SCHEMES](sat3-dec-poly-many-one-red-strong-inequi.md)
- [3SAT is NP-complete](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [PO16] STRONG INEQUIVALENCE OF IANOV SCHEMES, p. 276 (references [Constable, Hunt, and Sahni, 1974] and [Rutledge, 1964]; transformation from 3SAT).
- H. B. Hunt III, R. L. Constable and S. Sahni, "On the computational complexity of program scheme equivalence", SIAM Journal on Computing 9 (1980), 396-416, [doi:10.1137/0209031](https://doi.org/10.1137/0209031) (journal version of the 1974 Cornell report GJ cites: strong equivalence of single variable program schemes is NP-complete).
- J. D. Rutledge, "On Ianov's program schemata", Journal of the ACM 11 (1964), 1-9, doi:10.1145/321203.321204 (membership in NP, per GJ).
