# Instantiation patterns

For a signature $\Sigma$ of function symbols with fixed arities and a set $V$ of variables, a *pattern* is a non-ground term: a term in $T(\Sigma,V)$ containing a variable. A ground substitution $\beta$ assigns ground terms to variables; $\beta(p)$ replaces each variable $x$ of $p$ by $\beta(x)$.

In quantifier instantiation, patterns are selected from the non-ground terms of the body $F$ of $\forall x_1,\ldots,x_n.\,F$. For a selected pattern $p$ and a substitution $\beta$ for the quantified variables, the heuristic considers the instance $\beta(F)$ relevant whenever the current E-graph represents $\beta(p)$.

## Depends on

- [Terms of a first-order language](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)
- [Simultaneous substitution on first-order terms](../../../../Logic/first-order-logic/first-order-unification/substitution-2.md)
- [E-graphs](../../../../ComputerScience/programming-language-semantics/intermediate-representations/e-graphs-and-equality-saturation/e-graphs.md)

## Sources

- L. de Moura and N. Bjørner, [“Efficient E-matching for SMT Solvers”](https://leodemoura.github.io/files/ematching.pdf), CADE-21, LNCS 4603, 2007, pp. 183–198, §2 (terms, patterns and substitutions) and §2.1 (selection of patterns and relevant instances).
