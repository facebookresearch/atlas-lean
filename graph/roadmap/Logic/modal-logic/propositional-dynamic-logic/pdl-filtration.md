# The Fischer–Ladner filtration of a PDL interpretation

Let $N$ be a nonstandard PDL interpretation and let $S=\operatorname{FL}(\varphi)$ for a PDL
formula $\varphi$. Two worlds are equivalent if they agree on the truth of every member of
$S$. The filtration $N/S$ is the standard PDL model whose worlds are their equivalence
classes. Its valuation makes an atom $p$ true at a class if some representative satisfies
$p$ in $N$. The atomic edge $[u] R_a^{N/S} [v]$ holds if some representatives $u'$ of $[u]$
and $v'$ of $[v]$ satisfy $u' R_a^N v'$.

Only the atomic data are taken by direct image. Composite relations in $N/S$ are obtained
using standard PDL semantics, so neither iteration nor a test is an independently
assigned edge relation.

## Depends on

- [Fischer–Ladner closure for PDL](fischer-ladner-closure.md)
- [Nonstandard interpretations for the PDL completeness proof](pdl-nonstandard-interpretation.md)
- [PDL model](propositional-dynamic-logic-pdl/model.md)
- [Relation denoted by a PDL program](propositional-dynamic-logic-pdl/prog-rel.md)

## Sources

- D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic*, MIT Press, 2000, §6.2, pp. 195–196 (quotient construction), and §6.3, p. 200 (same construction from a nonstandard input).
