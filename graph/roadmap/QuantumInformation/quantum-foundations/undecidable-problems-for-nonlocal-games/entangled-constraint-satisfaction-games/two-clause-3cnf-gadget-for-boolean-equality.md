# Two-clause 3CNF gadget for Boolean equality

**Lemma (Culf, Mastel, Paddock and Spirig, Remark 25).** For Boolean variables $x$ and $y$, the satisfying assignments of the formula

$$
(\neg x\lor y\lor y)\land(x\lor\neg y\lor\neg y)
$$

are exactly the assignments with $x=y$. The encoding uses two clauses with three literal positions each, allowing repeated literals.

## Depends on

- [CNF formula](../../../../Logic/propositional-logic/normal-forms-and-cnf-transformations/conjunctive-normal-form/cnf.md)

## Sources

- E. Culf, K. Mastel, C. Paddock and T. Spirig, “The quantum smooth label cover problem is undecidable,” *ICALP 2026*, LIPIcs 374, article 71, <https://doi.org/10.4230/LIPIcs.ICALP.2026.71>: Section 4, Remark 25, p. 71:19.
