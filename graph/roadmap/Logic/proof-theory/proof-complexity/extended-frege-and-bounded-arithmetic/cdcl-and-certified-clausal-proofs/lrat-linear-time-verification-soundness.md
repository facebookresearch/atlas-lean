# Linear-time soundness of hint-guided LRAT verification

An LRAT certificate augments each DRAT addition step with explicit ordered clause-identifier hints, eliminating unit-propagation search; verification is sound, and for RUP-only LRAT proofs it runs in time linear in the formula size plus the total literal length of added and hinted clauses.

Let $F$ be an indexed CNF formula represented as a finite map from positive integer clause identifiers to clauses, and let $\pi$ be an LRAT certificate consisting of clause deletions (listing clause identifiers to remove) and hint-annotated additions $(j, C_j, h^+, \{(-i_k, h_k)\}_{k=1}^r)$ where $h^+$ is a list of active clause identifiers witnessing RUP propagation on $C_j$ and each $(-i_k, h_k)$ witnesses RUP propagation on the resolvent of $C_j$ with clause $C_{i_k}$ on the pivot literal of $C_j$.

**Theorem (Cruz-Filipe–Heule–Hunt–Kaufmann–Schneider-Kamp).**

1. *Soundness:* If the LRAT checker accepts $\pi$ on $F$ and $\pi$ adds the empty clause $\bot$, then $F$ is unsatisfiable.
2. *Hint-guided checking complexity:* With $O(1)$-time indexed lookup by clause identifier (for example, an array indexed up to the maximum clause ID), verifying each RUP hint $i'$ inspects the literals of $C_{i'}$ once without watch-list search. Consequently, every RUP-only LRAT proof is verified in time

$$
O\Bigl(|F| + \sum_{t} \Bigl(|C_t| + \sum_{i \in h^+_t} |C_i|\Bigr)\Bigr),
$$

linear in the total literal size of the formula and the added and hinted clauses. For RAT steps, the checker additionally enumerates active clauses containing $\bar{p}$ to verify completeness of the negative-hint list $\{-i_k\}$ alongside the literal lengths of each resolvent hint list $h_k$.

**Proof sketch.** Soundness follows because each accepted positive-hint sequence constructs an explicit unit-propagation conflict derivation witnessing $F_{t-1} \vdash_1 C_t$ (or $F_{t-1} \vdash_1 (C_t \cup (C_{i_k} \setminus \{\bar{p}\}))$ for every non-tautological resolvent of a RAT step), reducing directly to DRAT step soundness. Because the checker never searches the clause database for unit clauses and scans each hinted clause once against a timestamped literal assignment array, each RUP addition step costs $O(|C_t| + \sum_{i \in h^+_t} |C_i|)$ time.

## Depends on

- [LRAT addition steps certify RUP and RAT clauses](../../../../propositional-logic/proof-certificates/lrat-addition-steps-certify-rup-and-rat-clauses.md)
- [Accepted LRAT proofs refute CNF formulas](../../../../propositional-logic/proof-certificates/accepted-lrat-proofs-refute-cnf-formulas.md)
- [Step soundness of DRAT addition and deletion certificates](drat-deletion-and-step-soundness.md)

## Proof depends on

- [LRAT addition steps certify RUP and RAT clauses](../../../../propositional-logic/proof-certificates/lrat-addition-steps-certify-rup-and-rat-clauses.md)
- [Step soundness of DRAT addition and deletion certificates](drat-deletion-and-step-soundness.md)

## Sources

- L. Cruz-Filipe, M. J. H. Heule, W. A. Hunt Jr., M. Kaufmann, and P. Schneider-Kamp, "Efficient certified RAT verification", in *CADE-26*, LNCS 10395, Springer, 2017, pp. 220–236, [doi:10.1007/978-3-319-63046-5_14](https://doi.org/10.1007/978-3-319-63046-5_14) (Sections 3 and 4: LRAT format, hint-guided checking complexity, and soundness).
- M. J. H. Heule, W. A. Hunt Jr., M. Kaufmann, and N. Wetzler, "Efficient, verified checking of propositional proofs", in *ITP 2017*, LNCS 10499, Springer, 2017, pp. 269–284, [doi:10.1007/978-3-319-66107-0_18](https://doi.org/10.1007/978-3-319-66107-0_18) (Section 3: verified LRAT checking).
