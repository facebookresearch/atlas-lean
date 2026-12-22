# Failure of Nelson–Oppen combination without stable infiniteness

Dropping stable infiniteness invalidates the standard Nelson–Oppen arrangement criterion: Tinelli and Zarba (Examples 14 and 15) illustrate how finite-cardinality bounds force cardinality propagation and exhibit an equational theory whose union with equality admits separately satisfiable pure components with an unsatisfiable conjunction.

Consider disjoint single-sorted first-order signatures $\Sigma_1, \Sigma_2$ sharing only equality $=$.

**Theorem (Tinelli–Zarba, Section 5.1, Examples 14–15; Jovanović–Barrett, Example 1).** The standard Nelson–Oppen arrangement criterion (without cardinality constraints) fails when stable infiniteness is dropped:

1. *Cardinality check on a finite-cardinality theory combined with equality (Tinelli–Zarba 2005, Section 5.1, Example 14, author's copy pp. 13–15):* Let $\Sigma_1 = \{f\}$ and $\Sigma_2 = \{g\}$ with distinct unary function symbols $f, g$, let $T_1$ be a $\Sigma_1$-theory all of whose interpretations have cardinality at most $2$, and let $T_2$ be the theory of equality over $\Sigma_2$. Consider $\Gamma = \{f(x) \ne f(y),\ g(x) \ne g(z),\ g(y) \ne g(z)\}$, whose purified components are $\Gamma_1 = \{f(x) \ne f(y)\}$ and $\Gamma_2 = \{g(x) \ne g(z),\ g(y) \ne g(z)\}$ over shared variables $V = \{x, y\}$. The conjunction $\Gamma$ entails $x \ne y \wedge x \ne z \wedge y \ne z$ and is $(T_1 \cup T_2)$-unsatisfiable because every $(T_1 \cup T_2)$-interpretation has cardinality at most $2$. Over the arrangement $x = y$, $\Gamma_1 \cup \{x = y\}$ is $T_1$-unsatisfiable; over the arrangement $x \ne y$, $\Gamma_2 \cup \{x \ne y\}$ is $T_2$-satisfiable with minimal model cardinality $\mathrm{mincard}_{T_2}(\Gamma_2 \cup \{x \ne y\}) = 3$, and adjoining the cardinality constraint $\delta_3$ rejects $\Gamma_1 \cup \{x \ne y\} \cup \delta_3$ in $T_1$.
2. *Separately satisfiable components in an equational non-stably-infinite theory admitting infinite models (Tinelli–Zarba 2005, Section 5.1, Example 15, author's copy pp. 15–16):* Let $\Sigma_1 = \{f, g, h\}$ (with $f$ binary and $g, h$ unary) and $\Sigma_2 = \{k\}$ (with $k$ unary), let $T_1 = \{\forall x, y\,(x = f(g(x), g(y))),\ \forall x, y\,(f(g(x), h(y)) = y)\}$, and let $T_2$ be the theory of equality over $\Sigma_2$. Although $T_1$ admits infinite models, $\Gamma_1 = \{g(z) = h(z)\}$ is $T_1$-satisfiable (only in $1$-element models) and $\Gamma_2 = \{k(z) \ne z\}$ is $T_2$-satisfiable (requiring cardinality at least $2$) over the sole arrangement on $\{z\}$, yet $\Gamma_1 \cup \Gamma_2$ is $(T_1 \cup T_2)$-unsatisfiable.

## Depends on

- [Nelson–Oppen combination of decision procedures](../../satisfiability-modulo-theories/nelsonoppen-combination-of-decision-procedures.md)
- [Arrangements of shared variables in theory combination](../../satisfiability-modulo-theories/arrangements-of-shared-variables-in-theory.md)
- [Purification into separate form](../../satisfiability-modulo-theories/purification-into-separate-form.md)

## Proof depends on

- [Nelson–Oppen combination of decision procedures](../../satisfiability-modulo-theories/nelsonoppen-combination-of-decision-procedures.md)
- [Arrangements of shared variables in theory combination](../../satisfiability-modulo-theories/arrangements-of-shared-variables-in-theory.md)

## Sources

- C. Tinelli and C. G. Zarba, "Combining nonstably infinite theories", *Journal of Automated Reasoning* 34(3):209–238, 2005, [doi:10.1007/s10817-005-5204-9](https://doi.org/10.1007/s10817-005-5204-9), author's copy [https://homepage.cs.uiowa.edu/~tinelli/papers/TinZar-JAR-05.pdf](https://homepage.cs.uiowa.edu/~tinelli/papers/TinZar-JAR-05.pdf) (Section 5.1, Examples 14 and 15, author's copy pp. 13–16: cardinality-check failure and separately satisfiable non-stably-infinite components).
- D. Jovanović and C. Barrett, "Polite theories revisited", in *LPAR-17*, LNCS 6397, Springer, 2010, pp. 402–416, [doi:10.1007/978-3-642-16242-8_29](https://doi.org/10.1007/978-3-642-16242-8_29), author's copy [https://theory.stanford.edu/~barrett/pubs/JB10-LPAR.pdf](https://theory.stanford.edu/~barrett/pubs/JB10-LPAR.pdf) (Section 2, Example 1: incompleteness of Nelson–Oppen on non-stably-infinite theories).
