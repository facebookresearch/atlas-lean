# Fischer–Ladner closure for PDL

The Fischer–Ladner closure $\operatorname{FL}(\varphi)$ of a PDL formula $\varphi$ is computed by mutual recursion on formulas and programs. An auxiliary function $B(\alpha,\psi)$ breaks down the program at the head of $[\alpha]\psi$ without recursing on the continuation $\psi$. Write $S \cup T$ for finite set union. The Lean formulation requires decidable equality on formulas to form the finite sets. The formula clauses are

$$
\begin{aligned}
\operatorname{FL}(p) &= \{p\}, & \operatorname{FL}(\bot) &= \{\bot\},\\
\operatorname{FL}(\varphi \to \psi) &= \{\varphi \to \psi\} \cup \operatorname{FL}(\varphi) \cup \operatorname{FL}(\psi),\\
\operatorname{FL}([\alpha]\psi) &= B(\alpha,\psi) \cup \operatorname{FL}(\psi).
\end{aligned}
$$

In each program clause, $B(\alpha,\psi)$ includes $[\alpha]\psi$ and, according to the outer constructor of $\alpha$, also includes the following sets:

- atomic action: the empty set;
- choice $\beta \cup \gamma$: $B(\beta,\psi) \cup B(\gamma,\psi)$;
- sequence $\beta;\gamma$: $B(\beta,[\gamma]\psi) \cup B(\gamma,\psi)$;
- iteration $\beta^*$: $B(\beta,[\beta^*]\psi)$;
- test $\theta?$: $\operatorname{FL}(\theta)$.

Every recursive call decreases the size of the first argument, counting formula and program constructors together, including the formula inside each test. The continuation can grow without affecting that measure. Boolean and diamond abbreviations are expanded before applying this definition.

## Expansion

Statement prerequisites:

- [PDL formulas](propositional-dynamic-logic-pdl/formula.md)
- [PDL programs](propositional-dynamic-logic-pdl/program.md)

## Sources

- D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic*, MIT Press, 2000, §6.1, pp. 191–192, clauses (a)–(i).
