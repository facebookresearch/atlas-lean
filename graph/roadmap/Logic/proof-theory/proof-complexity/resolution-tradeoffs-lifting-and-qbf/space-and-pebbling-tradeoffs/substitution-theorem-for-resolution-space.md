# Substitution theorem for resolution space

Substituting a non-authoritarian function into an unsatisfiable CNF formula turns variable-space lower bounds for refuting the original formula into clause-space lower bounds, with the same bound on axiom downloads, even for semantic resolution.

Fix an arity $d\geq 1$ and a nonconstant Boolean function $f : \{0,1\}^d \to \{0,1\}$. For a CNF formula $F$ over variables $V$, the **substitution formula** $F[f]$ has variables $x_1, \dots, x_d$ for each $x \in V$ and is obtained by replacing each positive literal $x$ by the canonical CNF of $f(x_1, \dots, x_d)$, each negative literal $\overline{x}$ by the canonical CNF of $\neg f(x_1, \dots, x_d)$, and expanding each clause into a CNF. The function $f$ is **non-authoritarian** if no restriction of a single variable fixes its value; examples include XOR on at least two variables and majority on an odd number $n \geq 3$ of variables. A **semantic** resolution refutation has the same configurations, axiom downloads and erasures, but may in one inference step add any clause implied by the current configuration; a *syntactic* refutation adds only resolvents.

**Theorem.** Let $f$ be a non-authoritarian Boolean function, let $F$ be an unsatisfiable CNF formula and let $\pi_f$ be any semantic resolution refutation of $F[f]$. Then there is a syntactic resolution refutation $\pi$ of $F$ such that

- $\pi$ makes at most as many axiom downloads as $\pi_f$, and
- $\mathit{VarSp}(\pi) \le \mathit{CSp}(\pi_f)$, where $\mathit{CSp}$ is clause space.

In particular, if every syntactic resolution refutation of $F$ in variable space at most $s$ makes more than $L$ axiom downloads, then every semantic resolution refutation of $F[f]$ in clause space at most $s$ makes more than $L$ axiom downloads, and so has length more than $L$.

## Proof idea

For a configuration $\mathbb D$, project to the clauses $C$ whose substituted disjunction is implied by $\mathbb D$ but whose proper subclauses do not have this property. For the **local** projection take the union of these projections over all subsets of $\mathbb D$ (Definitions 5.3 and 5.8). Lemma 5.9 shows that the original map is an $f$-projection; the remark after Definition 5.3 shows that its localization is one as well. Theorem 5.10 bounds the number of variables in this local projection by the number of clauses in $\mathbb D$. Lemma 5.5(3) then gives the displayed inequality without a hidden multiplicative constant; part (4) controls axiom downloads, not the total number of inference steps. Proposition 3.6 of Ben-Sasson and Nordström permits weakening to be removed without increasing variable space or the number of axiom downloads.

## Depends on

- [Refutation](../variable-and-total-space-of-resolution-refutatio/refutation.md)
- [Length](../variable-and-total-space-of-resolution-refutatio/length.md)
- [Clause Space](../variable-and-total-space-of-resolution-refutatio/clause-space-2.md)
- [Variable Space](../variable-and-total-space-of-resolution-refutatio/variable-space-2.md)
- [Resolution refutation](../../../../propositional-logic/resolution-size-and-width/is-resolution-refutation.md)

## Proof depends on

- Nordström, Lemma 5.9 and the remark after Definition 5.3: the resolution projection and its localization are both $f$-projections.
- Nordström, Lemma 5.5(3)–(4) and Theorem 5.10: lift the local projection to a resolution refutation and bound its variable space by clause space.
- Ben-Sasson and Nordström, Proposition 3.6: eliminate weakening with no increase in the two measures.

## Sources

- J. Nordström, "Pebble games, proof complexity, and time-space trade-offs", *Logical Methods in Computer Science* 9(3:15), 2013, doi:10.2168/LMCS-9(3:15)2013, arXiv:1307.3913v3 (Definitions 2.9, 2.12 and 2.13; Section 5.3, Lemma 5.5, whose part 3 gives the bound without constants for local projections, and the generic substitution theorem, Theorem 5.6; Section 5.4, Definition 5.8, Lemma 5.9 and the projection theorem for non-authoritarian functions, Theorem 5.10).
- E. Ben-Sasson, J. Nordström, "Understanding space in proof complexity: separations and trade-offs via substitutions", *Innovations in Computer Science (ICS)*, 2011, 401-416, where the substitution space theorem was proved; numbering of the [full version, ECCC TR10-125](https://eccc.weizmann.ac.il/report/2010/125/download/): Proposition 3.6 (eliminating weakening) and Theorem 2.1, for any nonconstant $f$, with the clause-space bound for non-authoritarian $f$.
