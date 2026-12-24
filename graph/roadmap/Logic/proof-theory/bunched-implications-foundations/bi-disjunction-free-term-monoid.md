# The BI term resource monoid without bottom or disjunction

Let $F_0$ be the set of BI formulas with no occurrence of $\bot$ or $\vee$. For $A,B\in F_0$, write $A\vdash_0 B$ if LBI derives the sequent with single-formula antecedent $A$ and succedent $B$, allowing cut but requiring every formula in the derivation to belong to $F_0$. Identify $A$ and $B$ when both $A\vdash_0 B$ and $B\vdash_0 A$, and write $[A]$ for the class of $A$. The term resource monoid has these classes as worlds. In the convention that forcing is upward closed, its order is $[A]\preceq[B]$ exactly when $B\vdash_0 A$. Its product is $[A]\circ[B]=[A\ast B]$, and its unit is $[\mathrm{I}]$, where $\mathrm{I}$ is BI's multiplicative truth constant.

## Depends on

- [Formulas and bunches of BI](formulas-and-bunches-of-bi.md)
- [The sequent calculus LBI](sequent-calculus-lbi.md)
- [Elementary Kripke resource models](elementary-kripke-resource-models.md)

## Proof depends on

None.

## Sources

- D. J. Pym, P. W. O’Hearn and H. Yang, "Possible worlds and resources: the semantics of BI", Theoretical Computer Science 315(1) (2004), 257–305, doi:10.1016/j.tcs.2003.11.020; author copy dated 29 November 2002, Section 3.5, term monoid preceding Proposition 7, p. 12; Section 3.1, Lemma 3, for the interderivability quotient.
