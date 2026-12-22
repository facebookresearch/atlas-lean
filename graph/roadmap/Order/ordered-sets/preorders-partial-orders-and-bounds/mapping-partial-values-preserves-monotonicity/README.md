# Mapping partial values preserves monotonicity

Let $P$ be a preorder and $X,Y$ types. Order partial values by information: one lies below another if each value it returns is also returned by the other. Let $g$ be a monotone function from $P$ to partial values in $X$, and let $f:X\to Y$ be any function. Transforming the result of $g$ with $f$ whenever it is defined, and leaving it undefined otherwise, gives a monotone function into the partial values in $Y$.

## Idea

The final map needs no order on its input or output type, since partial-value comparison tests agreement rather than size.

## Statements

- [Mapping partial values preserves monotonicity (`Monotone.partMap`)](mapping-partial-values-preserves-monotonicity.md).
