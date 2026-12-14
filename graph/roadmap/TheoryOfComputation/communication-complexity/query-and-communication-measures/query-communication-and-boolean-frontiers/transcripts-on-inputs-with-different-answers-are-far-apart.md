# Transcripts on inputs with different answers are far apart

For a $\delta$-error protocol, the transcript distributions on two inputs with different answers have squared Hellinger distance at least $1 - 2\sqrt\delta$.

Protocols, $\delta$-error protocols and the transcript distributions $\Pi_{xy}$ are as on the page on [private-coin randomized protocols](private-coin-randomized-protocols.md), and for probability distributions $P$ and $Q$ on a finite set $\Omega$, $h(P, Q)$ is their [Hellinger distance](../../../../Probability/convergence-of-measures/hellinger-distance/hellinger-dist.md), which there satisfies $h^2(P, Q) = 1 - \sum_{\omega \in \Omega} \sqrt{P(\omega) Q(\omega)}$ ([computed with densities against counting measure](../../../../Probability/convergence-of-measures/hellinger-distance/hellinger-dist-with-density.md)).

**Theorem (Bar-Yossef, Jayram, Kumar and Sivakumar).** Let $\Pi$ be a $\delta$-error protocol for a function $f$, and let $(x, y)$ and $(x', y')$ be inputs with $f(x, y) \ne f(x', y')$. Then

$$
h^2(\Pi_{xy}, \Pi_{x'y'}) \ge 1 - 2\sqrt\delta .
$$

## Depends on

- [Private-coin randomized protocols and their communication complexity](private-coin-randomized-protocols.md)
- [Hellinger distance](../../../../Probability/convergence-of-measures/hellinger-distance/hellinger-dist.md)
- [Hellinger distance through densities against any dominating measure](../../../../Probability/convergence-of-measures/hellinger-distance/hellinger-dist-with-density.md)

## Proof depends on

- [Classical Fuchs-van de Graaf upper bound](../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/classical-fuchs-van-de-graaf-inequalities/tv-dist-le-sqrt-one-sub-bhattacharyya-co.md)

## Proof sketch

The proof uses Le Cam's bound $V \le h \sqrt{2 - h^2}$ on the total variation distance $V$ (Proposition 6.10 of the source). It is the [classical Fuchs–van de Graaf upper bound](../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/classical-fuchs-van-de-graaf-inequalities/tv-dist-le-sqrt-one-sub-bhattacharyya-co.md) $V \le \sqrt{1 - B^2}$ for the Bhattacharyya coefficient $B = 1 - h^2$, since $1 - B^2 = h^2(2 - h^2)$.

## Sources

- Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, [https://doi.org/10.1016/j.jcss.2003.11.006](https://doi.org/10.1016/j.jcss.2003.11.006): Section 6, Lemma 6.5, proved in Section 6.1, and Section 6.1, Definition 6.9 and Proposition 6.10 (after Le Cam and Yang).
