# Nonstandard interpretations for the PDL completeness proof

A nonstandard PDL interpretation on a set of worlds $W$ assigns a truth set
$\llbracket \varphi \rrbracket \subseteq W$ to every formula and a binary relation $R_\alpha$ on
$W$ to every program. The notion is the predicate on these two assignments that holds if and
only if all the following conditions hold. It obeys the ordinary compositional clauses for
formulas, choice, sequence and tests. In particular $R_{\theta?}$ is the identity restricted to
$\llbracket \theta \rrbracket$. For each program $\alpha$, instead of demanding that
$R_{\alpha^*}$ be the reflexive-transitive closure of $R_\alpha$, require it to be reflexive and
transitive, to contain $R_\alpha$, and to satisfy both equations below for every formula
$\varphi$:

$$ \begin{aligned} \llbracket [\alpha^*]\varphi \rrbracket &= \llbracket \varphi \wedge [\alpha][\alpha^*]\varphi \rrbracket,\\ \llbracket [\alpha^*]\varphi \rrbracket &= \llbracket \varphi \wedge [\alpha^*](\varphi \to [\alpha]\varphi) \rrbracket. \end{aligned} $$

These conditions are on one interpretation of the full PDL syntax, with no converse operator.
The worlds, propositional atoms and atomic program labels are arbitrary, with no finiteness or
nonemptiness assumption. Atomic truth sets and atomic program relations are unrestricted.

## Expansion

Statement prerequisites:

- [PDL formulas](propositional-dynamic-logic-pdl/formula.md)
- [PDL programs](propositional-dynamic-logic-pdl/program.md)
- [Relation denoted by a PDL program](propositional-dynamic-logic-pdl/prog-rel.md)
- [Satisfaction of PDL formulas](propositional-dynamic-logic-pdl/sat.md)

## Sources

- D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic*, MIT Press, 2000, §6.3, pp. 199–200, definition of a nonstandard Kripke frame and equations (6.3.2)–(6.3.3).
