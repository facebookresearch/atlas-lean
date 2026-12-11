# Failure of Nelson–Oppen combination without stable infiniteness

Dropping stable infiniteness invalidates the Nelson–Oppen arrangement criterion: Tinelli and Zarba (Examples 14 and 15) exhibit non-stably-infinite theories whose disjoint union with equality admits pure-satisfiable components under an arrangement whose conjunction is unsatisfiable.

Consider disjoint single-sorted first-order signatures $\Sigma_1, \Sigma_2$ sharing only equality $=$.

**Theorem (Tinelli–Zarba, Section 5.1, Examples 14–15; Jovanović–Barrett, Example 1).** The Nelson–Oppen arrangement criterion fails when stable infiniteness is dropped:

1. *Finite-cardinality theory combined with equality (Tinelli–Zarba 2005, Example 14):* Let $\Sigma_1 = \{f\}$ and $\Sigma_2 = \{g\}$ with distinct unary function symbols $f, g$, let $T_1$ be a $\Sigma_1$-theory all of whose interpretations have cardinality at most $2$, and let $T_2$ be the pure theory of equality over $\Sigma_2$. Consider $\Gamma = \{f(x) \ne f(y),\ g(x) \ne g(z),\ g(y) \ne g(z)\}$, whose pure components are $\Gamma_1 = \{f(x) \ne f(y)\}$ and $\Gamma_2 = \{g(x) \ne g(z),\ g(y) \ne g(z)\}$ over shared variables $V = \{x, y\}$. Under the arrangement $\delta = \{x \ne y\}$:
   - $\Gamma_1 \cup \delta$ is $T_1$-satisfiable (in a $2$-element model);
   - $\Gamma_2 \cup \delta$ is $T_2$-satisfiable (in a $3$-element model);
   - yet $\Gamma$ entails $x \ne y \wedge x \ne z \wedge y \ne z$ and is $(T_1 \cup T_2)$-unsatisfiable because every $(T_1 \cup T_2)$-interpretation has cardinality at most $2$.
2. *Equational non-stably-infinite theory admitting infinite models (Tinelli–Zarba 2005, Example 15):* Let $\Sigma_1 = \{f, g, h\}$ (with $f$ binary and $g, h$ unary) and $\Sigma_2 = \{k\}$ (with $k$ unary), let $T_1 = \{\forall x, y\,(x = f(g(x), g(y))),\ \forall x, y\,(f(g(x), h(y)) = y)\}$, and let $T_2$ be equality over $\Sigma_2$. Although $T_1$ admits infinite models, $\Gamma_1 = \{g(z) = h(z)\}$ is satisfiable only in $1$-element models while $\Gamma_2 = \{k(z) \ne z\}$ requires cardinality at least $2$, so both are pure-satisfiable over the sole arrangement on $\{z\}$ while $\Gamma_1 \cup \Gamma_2$ is $(T_1 \cup T_2)$-unsatisfiable.

## Depends on

- [Nelson–Oppen combination of decision procedures](../../satisfiability-modulo-theories/nelsonoppen-combination-of-decision-procedures.md)
- [Arrangements of shared variables in theory combination](../../satisfiability-modulo-theories/arrangements-of-shared-variables-in-theory.md)
- [Purification into separate form](../../satisfiability-modulo-theories/purification-into-separate-form.md)

## Proof depends on

- [Nelson–Oppen combination of decision procedures](../../satisfiability-modulo-theories/nelsonoppen-combination-of-decision-procedures.md)
- [Arrangements of shared variables in theory combination](../../satisfiability-modulo-theories/arrangements-of-shared-variables-in-theory.md)

## Sources

- C. Tinelli and C. G. Zarba, "Combining nonstably infinite theories", *Journal of Automated Reasoning* 34(3):209–238, 2005, [doi:10.1007/s10817-005-5204-9](https://doi.org/10.1007/s10817-005-5204-9), author's copy [https://homepage.cs.uiowa.edu/~tinelli/papers/TinZar-JAR-05.pdf](https://homepage.cs.uiowa.edu/~tinelli/papers/TinZar-JAR-05.pdf) (Section 5.1, Examples 14 and 15: failure of Nelson–Oppen without stable infiniteness).
- D. Jovanović and C. Barrett, "Polite theories revisited", in *LPAR-17*, LNCS 6397, Springer, 2010, pp. 402–416, [doi:10.1007/978-3-642-16242-8_29](https://doi.org/10.1007/978-3-642-16242-8_29) (Section 2, Example 1: incompleteness of Nelson–Oppen on non-stably-infinite theories).
