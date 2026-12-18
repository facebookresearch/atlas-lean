# Scott encoding of symbols and words

Fix an enumeration $A=\{a_1,\ldots,a_d\}$ of a finite alphabet. The code for the symbol $a_i$ is the selector $\langle a_i\rangle_A=\lambda x_1\ldots x_d.\,x_i$. The Scott code for a word over $A$ is defined by its first symbol, with a separate branch for the empty word $\varepsilon$:

$$
\begin{aligned}
\ulcorner\varepsilon\urcorner_A &= \lambda x_1\ldots x_d.\,\lambda y.\,y,\\
\ulcorner a_i w\urcorner_A &= \lambda x_1\ldots x_d.\,\lambda y.\,x_i\,\ulcorner w\urcorner_A.
\end{aligned}
$$

The handlers are ordered by the chosen enumeration. A nonempty word supplies the code for its tail to the handler for its first symbol.

## Depends on

- [Named, de Bruijn and locally nameless lambda terms](../../../ComputerScience/type-systems-and-lambda-calculi/syntax-with-binders/named-de-bruijn-and-locally-nameless-lambda-terms.md)

## Proof depends on

Definition only; no proof prerequisites.

## Sources

- Beniamino Accattoli and Ugo Dal Lago, [“On the Invariance of the Unitary Cost Model for Head Reduction”](https://doi.org/10.4230/LIPIcs.RTA.2012.22), RTA 2012, §6, p. 35 (finite sets and the two defining equations for strings).
- Ugo Dal Lago and Beniamino Accattoli, [“Encoding Turing Machines into the Deterministic λ-Calculus”](https://arxiv.org/abs/1711.10078v1), 2017 technical report, §4, p. 5.
