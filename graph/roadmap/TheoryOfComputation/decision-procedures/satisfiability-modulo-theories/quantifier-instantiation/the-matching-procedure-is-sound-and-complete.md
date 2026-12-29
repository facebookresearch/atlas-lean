# The abstract matching procedure is sound and complete up to congruence

Let $(E, T)$ be an [E-graph](e-graphs-and-the-abstract-matching-procedure.md), let $p$ be a pattern and $t \in T$ a represented term. The abstract matching procedure terminates, and:

1. **Soundness.** Every $\beta \in \mathrm{match}(p, t, \{\emptyset\})$ is defined exactly on the variables of $p$, has values in $T$, and E-matches $p$ with $t$, that is, $E \models \beta(p) = t$.
2. **Completeness.** For every substitution $\gamma$ that E-matches $p$ with $t$, with any ground terms as values, there is a $\beta \in \mathrm{match}(p, t, \{\emptyset\})$ with $E \models \beta(x) = \gamma(x)$ for all variables $x$ of $p$.

So the procedure finds all E-matches up to $E$-equality of the values. In particular, if $p$ can be E-matched with $t$ at all, then it can be E-matched by a substitution whose values are represented terms.

## Depends on

- [E-graphs, E-matching and the abstract matching procedure](e-graphs-and-the-abstract-matching-procedure.md)

## Proof depends on

- [Ground terms that are equal to a represented term of an E-graph](ground-terms-equal-to-a-represented-term.md), for the step from a pattern $f(p_1, \dots, p_n)$ to its arguments

## Expansion

A good expansion proves both statements by induction on the pattern for a general third argument $S$ of the procedure. It also compares them with the claim in Section 2.1 of the paper of de Moura and Bjørner, which is stated for the start from $\emptyset$.

## Sources

- L. de Moura and N. Bjørner, *Efficient E-matching for SMT solvers*, in Automated Deduction (CADE-21), LNCS 4603, Springer, 2007, 183–198, <https://leodemoura.github.io/files/ematching.pdf>, Section 2.1 with Figure 1 (not read; unverified), for the procedure.

The main result, for the start from $\{\emptyset\}$, is derived here.
