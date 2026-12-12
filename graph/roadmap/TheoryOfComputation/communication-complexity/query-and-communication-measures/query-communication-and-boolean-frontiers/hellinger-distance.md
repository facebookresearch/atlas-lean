# Hellinger distance

The Hellinger distance between two probability distributions on a finite set measures how far apart their square roots are.

For probability distributions $P$ and $Q$ on a finite set $\Omega$, the squared *Hellinger distance* is

$$
h^2(P, Q) = 1 - \sum_{\omega \in \Omega} \sqrt{P(\omega) Q(\omega)} = \sum_{\omega \in \Omega} \Big( \frac{P(\omega) + Q(\omega)}{2} - \sqrt{P(\omega) Q(\omega)} \Big) ,
$$

and the Hellinger distance $h(P, Q)$ is its nonnegative square root. It is a metric on distributions. For a randomized protocol $\Pi$, $\Pi_{xy}$ denotes the distribution of the transcript $\Pi(x, y)$.

## Sources

- Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, [https://doi.org/10.1016/j.jcss.2003.11.006](https://doi.org/10.1016/j.jcss.2003.11.006): Section 6, Definition 6.1, and Appendix A (the metric property).
