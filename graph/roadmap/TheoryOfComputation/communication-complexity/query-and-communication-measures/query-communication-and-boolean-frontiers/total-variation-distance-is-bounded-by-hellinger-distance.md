# Total variation distance is bounded by the Hellinger distance

The total variation distance between two distributions is at most $h \sqrt{2 - h^2}$, where $h$ is their Hellinger distance.

Notation is as on the page on the [Hellinger distance](hellinger-distance.md). For probability distributions $P$ and $Q$ on a finite set $\Omega$, the *total variation distance* is

$$
V(P, Q) = \max_{\Omega' \subseteq \Omega} \big(P(\Omega') - Q(\Omega')\big) = \frac12 \sum_{\omega \in \Omega} |P(\omega) - Q(\omega)| .
$$

**Theorem (Le Cam and Yang).** For all probability distributions $P$ and $Q$ on the same finite set,

$$
V(P, Q) \le h(P, Q) \sqrt{2 - h^2(P, Q)} .
$$

## Depends on

- [Hellinger distance](hellinger-distance.md)

## Sources

- Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, [https://doi.org/10.1016/j.jcss.2003.11.006](https://doi.org/10.1016/j.jcss.2003.11.006): Section 6.1, Definition 6.9 and Proposition 6.10, restated in Appendix A as Proposition A.2 (after Le Cam and Yang).
