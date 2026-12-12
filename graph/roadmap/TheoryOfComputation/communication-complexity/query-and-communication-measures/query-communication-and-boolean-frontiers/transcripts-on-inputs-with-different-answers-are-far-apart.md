# Transcripts on inputs with different answers are far apart

For a $\delta$-error protocol, the transcript distributions on two inputs with different answers have squared Hellinger distance at least $1 - 2\sqrt\delta$.

Notation is as on the pages on [conditional information complexity](information-cost-and-conditional-information-complexity.md) and the [Hellinger distance](hellinger-distance.md).

**Theorem (Bar-Yossef, Jayram, Kumar and Sivakumar).** Let $\Pi$ be a $\delta$-error protocol for a function $f$, and let $(x, y)$ and $(x', y')$ be inputs with $f(x, y) \ne f(x', y')$. Then

$$
h^2(\Pi_{xy}, \Pi_{x'y'}) \ge 1 - 2\sqrt\delta .
$$

## Depends on

- [Information cost and conditional information complexity](information-cost-and-conditional-information-complexity.md)
- [Hellinger distance](hellinger-distance.md)

## Proof depends on

- [Total variation distance is bounded by the Hellinger distance](total-variation-distance-is-bounded-by-hellinger-distance.md)

## Sources

- Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, [https://doi.org/10.1016/j.jcss.2003.11.006](https://doi.org/10.1016/j.jcss.2003.11.006): Section 6, Lemma 6.5, proved in Section 6.1.
