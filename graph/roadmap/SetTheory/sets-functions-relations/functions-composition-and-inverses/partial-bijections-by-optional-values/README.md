# Partial bijections by optional values

For types $A$ and $B$, a partial bijection in this representation consists of a map from $A$ to optional values of $B$ and a map back from $B$ to optional values of $A$. For every $a$ and $b$, the forward map returns $b$ at $a$ exactly when the backward map returns $a$ at $b$.

## Idea

An absent value means the corresponding input is outside the domain of that direction. No arbitrary default element is needed in either type.

## Statements

- [Partial bijections by optional values (`PEquiv`)](partial-bijections-by-optional-values.md).
