# Private-coin randomized protocols and their communication complexity

A private-coin randomized protocol lets two players exchange messages that depend on their inputs and their own coin tosses. It computes a function with error $\delta$ if its output is correct with probability at least $1 - \delta$ on every input, and the least cost of such a protocol is the private-coin randomized communication complexity.

Alice holds $x \in \mathcal X$ and Bob holds $y \in \mathcal Y$, for finite sets $\mathcal X$ and $\mathcal Y$. A two-party randomized protocol $\Pi$ lets them exchange messages, written on a shared blackboard, that depend on their inputs, their own private coin tosses and the messages so far; $\Pi(x, y)$ is the random transcript. The protocol is defined on all of $\mathcal X \times \mathcal Y$, and all its transcripts have the same length. For $L \subseteq \mathcal X \times \mathcal Y$ and $f : L \to \{0, 1\}$, $\Pi$ is a *$\delta$-error protocol* for $f$ if there is a function $\Pi_{\mathrm{out}}$ on transcripts with $\Pr[\Pi_{\mathrm{out}}(\Pi(x, y)) = f(x, y)] \ge 1 - \delta$ for every $(x, y) \in L$. Its *cost* $|\Pi|$ is the maximum length of a transcript, and the *$\delta$-error private-coin randomized communication complexity* $R^{\mathrm{priv}}_\delta(f)$ is the least cost of a $\delta$-error protocol for $f$. For $(x, y) \in \mathcal X \times \mathcal Y$, $\Pi_{xy}$ is the distribution of the transcript $\Pi(x, y)$.

## Related topics

- [Randomized communication complexity](../../randomized-communication-protocols/rand-complexity.md) and [Newman's theorem](../../randomized-communication-protocols/newman-private-coins.md): $R^{\mathrm{priv}}_\delta(f)$ is at least the public-coin randomized communication complexity $R_\delta(f)$, and Newman's theorem bounds the gap in the other direction.

## Sources

- Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, [https://doi.org/10.1016/j.jcss.2003.11.006](https://doi.org/10.1016/j.jcss.2003.11.006): Section 2 (the communication model).
