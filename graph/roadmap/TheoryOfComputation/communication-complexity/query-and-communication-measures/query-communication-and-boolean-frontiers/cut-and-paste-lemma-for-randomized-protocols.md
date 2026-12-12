# Cut-and-paste lemma for randomized protocols

The Hellinger distance between the transcript distributions on $(x, y)$ and $(x', y')$ equals that on $(x, y')$ and $(x', y)$.

Notation is as on the page on the [Hellinger distance](hellinger-distance.md): $\Pi_{xy}$ is the distribution of the transcript $\Pi(x, y)$ of a two-party randomized protocol with private coins.

**Theorem (Bar-Yossef, Jayram, Kumar and Sivakumar).** For every two-party randomized protocol $\Pi$ and all $x, x' \in \mathcal X$ and $y, y' \in \mathcal Y$,

$$
h(\Pi_{xy}, \Pi_{x'y'}) = h(\Pi_{xy'}, \Pi_{x'y}) .
$$

## Depends on

- [Hellinger distance](hellinger-distance.md)

## Proof depends on

- [Transcript probabilities of randomized protocols factor](transcript-probabilities-of-randomized-protocols-factor.md)

## Sources

- Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, [https://doi.org/10.1016/j.jcss.2003.11.006](https://doi.org/10.1016/j.jcss.2003.11.006): Section 6, Lemma 6.3, proved in Section 6.1.
