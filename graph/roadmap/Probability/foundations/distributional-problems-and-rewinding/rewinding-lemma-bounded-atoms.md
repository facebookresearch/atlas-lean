# Rewinding lemma for challenge laws with bounded atoms

Consider a two-stage experiment. A shared state $s$ is drawn from a probability measure $X$ on a measurable space. Given $s$, a challenge $t$ is drawn from a law $C(s)$ on a finite set, and a second stage, using fresh randomness, answers it; the run succeeds with probability given by the law $G(s, t)$ of its success bit. For each challenge $t$, the mass $C(s)(t)$ and the success probability of $G(s, t)$ are measurable in $s$. Let $\varepsilon$ be the one-run success probability, and let $\delta$ be the probability that two runs sharing the state $s$, with challenges $t, t'$ drawn independently from $C(s)$ and independent second stages, both succeed and have $t \ne t'$. If, for $X$-almost every state $s$, every atom of $C(s)$ has mass at most $\kappa$, then

$$
\varepsilon^2 - \kappa\,\varepsilon \le \delta \qquad\text{and}\qquad \varepsilon \le \kappa + \sqrt{\delta}.
$$

## Related topics

- [The rewinding lemma](../../../ComputerScience/cryptography/signatures-and-protocols/zero-knowledge-and-sigma-protocols/zero-knowledge-and-arguments/the-rewinding-lemma.md), for uniformly distributed challenges.

## Sources

- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", version 0.6, 2023, Section 19.1, Lemma 19.2 (uniform challenges), and Exercise 19.5(a).
