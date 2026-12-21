# One-sided sequent calculus for propositional MELL

Fix a set of propositional atoms. For each atom $a$, take two distinct literals $a$ and $a^\perp$, with distinct atoms giving disjoint pairs of literals. MELL formulas are built from these literals and the constants $1$ and $\bot$ using the binary connectives tensor $\otimes$ and par $\mathbin{⅋}$ and the unary connectives $!$ and $?$ of course and why not. Linear negation $A^\perp$ interchanges the two literals for each atom, interchanges $1$ and $\bot$, and recursively exchanges tensor with par and $!$ with $?$ while negating each immediate subformula.

A sequent $\vdash\Gamma$ has a finite multiset $\Gamma$ of formulas, possibly empty. Commas denote multiset union, with each displayed formula contributing one occurrence. A derivation is a finite proof tree. Its leaves are initial sequents $\vdash A,A^\perp$ or $\vdash 1$. For arbitrary formulas $A,B$ and contexts $\Gamma,\Delta$, the multiplicative and cut rules are

$$
\begin{gathered}
\frac{\vdash\Gamma,A,B}{\vdash\Gamma,A\mathbin{⅋}B}
\qquad
\frac{\vdash\Gamma,A\qquad\vdash\Delta,B}{\vdash\Gamma,\Delta,A\otimes B} \\
\frac{\vdash\Gamma}{\vdash\Gamma,\bot}
\qquad
\frac{\vdash\Gamma,A\qquad\vdash\Delta,A^\perp}{\vdash\Gamma,\Delta}\;\text{(cut)}.
\end{gathered}
$$

The exponential rules are

$$
\begin{gathered}
\frac{\vdash\Gamma,A}{\vdash\Gamma,?A}
\qquad
\frac{\vdash\Gamma}{\vdash\Gamma,?A} \\
\frac{\vdash\Gamma,?A,?A}{\vdash\Gamma,?A}
\qquad
\frac{\vdash ?\Gamma,A}{\vdash ?\Gamma,!A},
\end{gathered}
$$

where $?\Gamma$ is obtained by prefixing every occurrence in $\Gamma$ with $?$; in particular it may be empty. A sequent is derivable if it has such a proof tree, and cut-free derivable if it has one omitting the cut rule.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Lazić and S. Schmitz, "Nonelementary Complexities for Branching VASS, MELL, and Extensions", ACM Transactions on Computational Logic 16(3), article 20 (2015), arXiv:1401.6785v3, §§2.1.1, 2.1.2, and 2.2.
