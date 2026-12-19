# Accepted LRAT proofs refute CNF formulas

Let $\varphi$ be a [CNF formula](../normal-forms-and-cnf-transformations/conjunctive-normal-form/cnf.md), a list of clauses each of which is a list of literals $(x, b)$ with a variable $x \in \mathbb{N}$ and a polarity $b$, and let $\pi$ be an array of integer-coded LRAT proof steps. If the LRAT checker of Lean's standard library returns true on $\pi$ and on the [translation of $\varphi$ into the standard CNF format](to-std.md) over natural-number variables, then $\varphi$ is not satisfiable.

## Remarks

The checker here is `Std.Tactic.BVDecide.LRAT.check`, on an array of `IntAction` steps and a formula of type `Std.Sat.CNF Nat`. The translation keeps every variable and the polarity of every literal, and [the translated formula has the same value as $\varphi$ under every assignment](to-std-eval.md). So the soundness theorem of that checker, `Std.Tactic.BVDecide.LRAT.check_sound`, by which an accepted proof shows the translated formula unsatisfiable, carries over to $\varphi$.

## Sources

- Lean's standard library, namespace `Std.Tactic.BVDecide.LRAT`: `Actions.lean`, line 45 (`IntAction`), and `Checker.lean`, lines 26–35 (the checker `check` and its soundness theorem `check_sound`), Lean 4.36.0.
- L. Cruz-Filipe, M. J. H. Heule, W. A. Hunt Jr., M. Kaufmann and P. Schneider-Kamp, "Efficient certified RAT verification", *CADE 2017*, LNCS 10395, Springer, 2017, <http://www.cs.cmu.edu/~mheule/publications/lrat.pdf>: Section 3 (the LRAT proof format). For context: Section 4, Theorem 1, states the soundness of the authors' own checker check_LRAT and defers its proof to the ACL2 verification in Section 6; that is a different checker from the one above.
