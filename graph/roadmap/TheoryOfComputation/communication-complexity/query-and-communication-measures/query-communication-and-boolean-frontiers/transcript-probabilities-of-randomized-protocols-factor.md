# Transcript probabilities of randomized protocols factor

For a two-party randomized protocol with private coins, the probability of each transcript is a product of a function of Alice's input and a function of Bob's input.

Protocols and transcripts are as on the page on [private-coin randomized protocols](private-coin-randomized-protocols.md).

**Theorem (Bar-Yossef, Jayram, Kumar and Sivakumar).** Let $\Pi$ be a two-party randomized protocol and let $\mathcal T$ be the set of its possible transcripts. There are maps $q_1 : \mathcal T \times \mathcal X \to \mathbb R$ and $q_2 : \mathcal T \times \mathcal Y \to \mathbb R$ such that for every $x \in \mathcal X$, $y \in \mathcal Y$ and $t \in \mathcal T$,

$$
\Pr[\Pi(x, y) = t] = q_1(t, x)\, q_2(t, y) .
$$

## Depends on

- [Private-coin randomized protocols and their communication complexity](private-coin-randomized-protocols.md)

## Sources

- Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, [https://doi.org/10.1016/j.jcss.2003.11.006](https://doi.org/10.1016/j.jcss.2003.11.006): Section 6.1, Lemma 6.7(1) with its proof, from the rectangle property of deterministic protocols applied to the inputs extended by the private coin tosses.
