# Real Brownian motion

A real process $X$ indexed by nonnegative real time is Brownian under $P$ when two conditions hold. At every finite set of times its coordinate tuple is almost everywhere measurable and has the centred Gaussian law with covariance entry $\min(s,t)$ at times $s,t$. For $P$-almost every outcome the entire time path is continuous.

## Idea

The covariance $\min(s,t)$ gives the usual increment picture: the process starts at zero almost surely, and its increments over disjoint time intervals are independent centred Gaussians with variance equal to the interval length. Changing $X_t$ on a null set separately at each time leaves every finite-dimensional law unchanged: a finite tuple sees only a finite union of null sets. Over all times those changes can break path continuity, so continuity of almost every path is a separate requirement. See [Existence of Brownian motion](../construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md).

## Statements

- [Real Brownian motion: Brownian finite-dimensional laws and almost surely continuous paths](real-brownian-motion-brownian-finite-dimensional.md) (`ProbabilityTheory.IsBrownianReal`)
