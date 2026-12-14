# Cut-and-paste lemma for randomized protocols

The Hellinger distance between the transcript distributions on $(x, y)$ and $(x', y')$ equals that on $(x, y')$ and $(x', y)$.

Protocols and the transcript distributions $\Pi_{xy}$ are as on the page on [private-coin randomized protocols](private-coin-randomized-protocols.md), and for probability distributions $P$ and $Q$ on a finite set $\Omega$, $h(P, Q)$ is their [Hellinger distance](../../../../Probability/convergence-of-measures/hellinger-distance/hellinger-dist.md), which there satisfies $h^2(P, Q) = 1 - \sum_{\omega \in \Omega} \sqrt{P(\omega) Q(\omega)}$ ([computed with densities against counting measure](../../../../Probability/convergence-of-measures/hellinger-distance/hellinger-dist-with-density.md)).

**Theorem (Bar-Yossef, Jayram, Kumar and Sivakumar).** For every two-party randomized protocol $\Pi$ and all $x, x' \in \mathcal X$ and $y, y' \in \mathcal Y$,

$$
h(\Pi_{xy}, \Pi_{x'y'}) = h(\Pi_{xy'}, \Pi_{x'y}) .
$$

## Depends on

- [Private-coin randomized protocols and their communication complexity](private-coin-randomized-protocols.md)
- [Hellinger distance](../../../../Probability/convergence-of-measures/hellinger-distance/hellinger-dist.md)
- [Hellinger distance through densities against any dominating measure](../../../../Probability/convergence-of-measures/hellinger-distance/hellinger-dist-with-density.md)

## Proof depends on

- [Transcript probabilities of randomized protocols factor](transcript-probabilities-of-randomized-protocols-factor.md)

## Sources

- Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, [https://doi.org/10.1016/j.jcss.2003.11.006](https://doi.org/10.1016/j.jcss.2003.11.006): Section 6, Lemma 6.3, proved in Section 6.1.
