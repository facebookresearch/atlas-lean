# Mutual information with a uniform choice bounds Hellinger distance

If $Z$ is a uniform choice between two indices, the mutual information between $Z$ and a random variable drawn from the distribution indexed by $Z$ is at least the squared Hellinger distance between the two distributions.

Notation is as on the page on the [Hellinger distance](hellinger-distance.md); for a random variable $F(z)$ with finitely many values, $F_z$ is its distribution.

**Theorem (Bar-Yossef, Jayram, Kumar and Sivakumar).** Let $F(z_1)$ and $F(z_2)$ be random variables with values in a finite set, let $Z$ be uniform on $\{z_1, z_2\}$, and suppose that $F(z)$ is independent of $Z$ for each $z \in \{z_1, z_2\}$. Then

$$
I(Z; F(Z)) \ge h^2(F_{z_1}, F_{z_2}) .
$$

## Depends on

- [Hellinger distance](hellinger-distance.md)

## Sources

- Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, [https://doi.org/10.1016/j.jcss.2003.11.006](https://doi.org/10.1016/j.jcss.2003.11.006): Section 6, Lemma 6.2, proved in Appendix A as Lemma A.7 through the Jensen–Shannon divergence and Lin's inequality (Proposition A.5).
