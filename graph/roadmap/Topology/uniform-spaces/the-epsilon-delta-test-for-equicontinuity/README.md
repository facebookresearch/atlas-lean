# The epsilon–delta test for equicontinuity

Let $(X,d_X)$ and $(Y,d_Y)$ be pseudometric spaces, $x_0\in X$, and $(F_i:X\to Y)_{i\in I}$ a family of maps. The family is equicontinuous at $x_0$ exactly when for each real $\varepsilon>0$ some real $\delta>0$ satisfies the following: whenever $d_X(x,x_0)<\delta$, one has $d_Y(F_i(x_0),F_i(x))<\varepsilon$ for every $i\in I$.

## Idea

Taking a separate radius for each index tests ordinary continuity term by term. The common radius prevents increasingly abrupt changes near the same input.

## Statements

- [One radius for a whole family (`Metric.equicontinuousAt_iff`)](one-radius-for-a-whole-family.md)
