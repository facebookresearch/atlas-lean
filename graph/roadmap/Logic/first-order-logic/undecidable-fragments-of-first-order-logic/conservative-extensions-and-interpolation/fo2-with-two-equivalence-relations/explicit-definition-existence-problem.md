# The explicit definition existence problem for two-variable logic with two equivalence relations

The *explicit definition existence problem* for $\mathrm{FO}^2\mathrm{2E}$ ($\mathrm{FO}^2\mathrm{2E}$-EDEP) asks, given formulas $\varphi$ and $\psi$ of [two-variable logic with two equivalence relations](two-variable-logic-with-two-equivalence-relations.md) and a signature $\varrho$, whether there is an [explicit $\varrho$-definition of $\psi(\bar x)$ modulo $\varphi(\bar x)$](explicit-definition.md) in $\mathrm{FO}^2\mathrm{2E}$, where $\bar x$ is the tuple of the variables among $x$ and $y$, in this order, that occur free in $\varphi$ or in $\psi$.

The page assumes that the formulas are over a fixed signature $\sigma$ without constants whose predicate symbols are $E_1$, $E_2$, countably infinitely many further unary symbols and countably infinitely many further binary symbols, that $\varrho$ is a finite subset of $\sigma$, that formulas, finite signatures and triples $(\varphi, \psi, \varrho)$ are coded as finite strings over a finite alphabet by codings computable in both directions, and that the problem is the set of the codes of the triples for which such a definition exists.

## Remarks

The source states: "The explicit $\varrho$-definition existence problem (EDEP) for $L$ is formulated as follows: ($L$-EDEP) given $L$-formulas $\varphi(\boldsymbol x)$, $\psi(\boldsymbol x)$ and a signature $\varrho$, decide whether there exists an explicit $\varrho$-definition of $\psi(\boldsymbol x)$ modulo $\varphi(\boldsymbol x)$ in $L$." (Section 2, p. 3), for $L \in \{\mathrm{FO}^2\mathrm{2E}, \mathrm{GF}^2\mathrm{2E_c}\}$. The page states the case $L = \mathrm{FO}^2\mathrm{2E}$ and reads $\boldsymbol x$ as the tuple of the variables free in $\varphi$ or $\psi$. The source fixes neither the supply of predicate symbols nor a coding of the inputs; the page adds the assumption on both and that $\varrho$ is finite.

## Depends on

- [Explicit definitions in two-variable logic with two equivalence relations](explicit-definition.md)
- [Two-variable logic with two equivalence relations](two-variable-logic-with-two-equivalence-relations.md)

## Sources

- Frank Wolter and Michael Zakharyaschev, "Interpolant Existence is Undecidable for Two-Variable First-Order Logic with Two Equivalence Relations", in *Proceedings of the 37th International Workshop on Description Logics (DL 2024)*, CEUR Workshop Proceedings 3739, 2024, paper 11, <https://ceur-ws.org/Vol-3739/paper-11.pdf>; read in that PDF, which prints no page numbers, so locators are its PDF pages: Section 2, p. 3.
