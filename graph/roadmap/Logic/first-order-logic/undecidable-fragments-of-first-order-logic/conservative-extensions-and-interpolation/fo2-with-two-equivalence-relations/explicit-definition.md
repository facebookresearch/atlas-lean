# Explicit definitions in two-variable logic with two equivalence relations

Let $\bar x$ be a tuple of distinct variables from $\{x, y\}$, let $\varphi(\bar x)$ and $\psi(\bar x)$ be formulas of [two-variable logic with two equivalence relations](two-variable-logic-with-two-equivalence-relations.md) $\mathrm{FO}^2\mathrm{2E}(\sigma)$ whose free variables are among $\bar x$, and let $\varrho \subseteq \sigma$ be a signature. An *explicit $\varrho$-definition of $\psi(\bar x)$ modulo $\varphi(\bar x)$* in $\mathrm{FO}^2\mathrm{2E}$ is a formula $\chi(\bar x)$ of $\mathrm{FO}^2\mathrm{2E}(\varrho)$, so with all its predicate symbols in $\varrho$, whose free variables are among $\bar x$, such that $\models \varphi(\bar x) \to (\psi(\bar x) \leftrightarrow \chi(\bar x))$.

## Remarks

The source states: "Definition 4. Given formulas $\varphi(\boldsymbol x)$, $\psi(\boldsymbol x)$ and a signature $\varrho$, an explicit $\varrho$-definition of $\psi(\boldsymbol x)$ modulo $\varphi(\boldsymbol x)$ in a logic $L$ is an $L(\varrho)$-formula $\chi(\boldsymbol x)$ such that $\models \varphi(\boldsymbol x) \to (\psi(\boldsymbol x) \leftrightarrow \chi(\boldsymbol x))$." (Section 2, p. 3). The page states the case $L = \mathrm{FO}^2\mathrm{2E}$, and reads $\varphi(\boldsymbol x)$, $\psi(\boldsymbol x)$ and $\chi(\boldsymbol x)$ as formulas whose free variables are among $\boldsymbol x$ and $\varrho$ as a subset of $\sigma$; it adds these readings.

## Depends on

- [Two-variable logic with two equivalence relations](two-variable-logic-with-two-equivalence-relations.md)

## Sources

- Frank Wolter and Michael Zakharyaschev, "Interpolant Existence is Undecidable for Two-Variable First-Order Logic with Two Equivalence Relations", in *Proceedings of the 37th International Workshop on Description Logics (DL 2024)*, CEUR Workshop Proceedings 3739, 2024, paper 11, <https://ceur-ws.org/Vol-3739/paper-11.pdf>; read in that PDF, which prints no page numbers, so locators are its PDF pages: Section 2, p. 3 (Definition 4).
