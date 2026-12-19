# The epsilon–delta test for equicontinuity

For a family $(F_i)$ between pseudometric spaces, equicontinuity at $x_0$ is equivalent to this: for each $\varepsilon>0$ some $\delta>0$ works for every $x$ and every $i$, in that $d(x,x_0)<\delta$ implies $d(F_i(x_0),F_i(x))<\varepsilon$.

## Idea

Taking a separate radius for each index tests ordinary continuity term by term. The common radius prevents increasingly abrupt changes near the same input.

## Statements

- [One radius for a whole family (`Metric.equicontinuousAt_iff`)](one-radius-for-a-whole-family.md)
