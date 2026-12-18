# Forcing on equivalence classes of BI formulas

For BI formulas $A,B$ over a common set of letters, write $A\preceq B$ if every interpretation in every BI-algebra assigns $A$ a value less than or equal to that of $B$. Write $[A]$ for the equivalence class of $A$ under mutual $\preceq$.

There is a Grothendieck resource model on these classes with the following data, in the convention that forcing persists upwards:

- The order is $[A]\sqsubseteq[B]$ exactly when $B\preceq A$. The product is $[A]\bullet[B]=[A\ast B]$ and its unit is $[\mathrm{I}]$.
- The covers of $[A]$ are exactly the finite families $\{[A_1],\ldots,[A_n]\}$ such that $A_i\preceq A$ for each $i$ and $A\preceq\bigvee_{i=1}^n A_i$. The disjunction for $n=0$ is $\bot$.
- A letter $p$ is interpreted by the set of classes $[A]$ with $A\preceq p$.

In this structure, for all BI formulas $A,B$, forcing satisfies

$$
[A]\models B\quad\Longleftrightarrow\quad A\preceq B.
$$

## Depends on

- [Formulas and bunches of BI](formulas-and-bunches-of-bi.md)
- [BI-algebras](bi-algebras.md)
- [Quotient set](../../../SetTheory/sets-functions-relations/quotient-set.md)
- [Grothendieck resource models](grothendieck-resource-models.md)

## Proof depends on

- [Persistence and the sheaf condition for BI forcing](locality-of-bi-forcing.md)

## Sources

- D. J. Pym, P. W. O'Hearn and H. Yang, [*Possible worlds and resources: the semantics of BI*](https://www.cantab.net/users/david.pym/POY-resource-tcs.pdf), Theoretical Computer Science 315 (2004), 257–305, author copy of 29 November 2002, §3.1, Table 2, Theorems 2 and 4 and Lemma 3, pp. 7–8 (algebraic characterization of HBI); §5.3, proof of Proposition 20, pp. 34–36 (construction and forcing equivalence, with the opposite world order).
- D. Galmiche, D. Méry and D. Pym, [*The semantics of BI and resource tableaux*](https://www.cantab.net/users/david.pym/sem-res-tab.pdf), Mathematical Structures in Computer Science 15 (2005), 1033–1088, author copy received 31 March 2005, §2.2, Definitions 2.8–2.10, pp. 9–10 (order convention).
