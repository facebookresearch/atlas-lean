# Transcript probabilities of randomized protocols factor

For a two-party randomized protocol with private coins, the probability of each transcript is a product of a function of Alice's input and a function of Bob's input.

Alice holds $x \in \mathcal X$ and Bob holds $y \in \mathcal Y$, for finite sets $\mathcal X$ and $\mathcal Y$. A two-party randomized protocol $\Pi$ lets them exchange messages, written on a shared blackboard, that depend on their inputs, their own private coin tosses and the messages so far; $\Pi(x, y)$ is the random transcript. The protocol is defined on all of $\mathcal X \times \mathcal Y$, and all its transcripts have the same length.

**Theorem (Bar-Yossef, Jayram, Kumar and Sivakumar).** Let $\Pi$ be a two-party randomized protocol with input set $L \subseteq \mathcal X \times \mathcal Y$ and let $\mathcal T$ be the set of its possible transcripts. There are maps $q_1 : \mathcal T \times \mathcal X \to \mathbb R$ and $q_2 : \mathcal T \times \mathcal Y \to \mathbb R$ such that for every $x \in \mathcal X$, $y \in \mathcal Y$ and $t \in \mathcal T$,

$$
\Pr[\Pi(x, y) = t] = q_1(t, x)\, q_2(t, y) .
$$

## Sources

- Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, [https://doi.org/10.1016/j.jcss.2003.11.006](https://doi.org/10.1016/j.jcss.2003.11.006): Section 6.1, Lemma 6.7(1) with its proof, from the rectangle property of deterministic protocols applied to the inputs extended by the private coin tosses.
