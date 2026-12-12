# Information cost and conditional information complexity

The information cost of a randomized protocol is the mutual information between the inputs and the transcript; conditioning on an auxiliary variable that makes the two inputs independent gives conditional information complexity.

Alice holds $x \in \mathcal X$ and Bob holds $y \in \mathcal Y$, for finite sets $\mathcal X$ and $\mathcal Y$. A two-party randomized protocol $\Pi$ lets them exchange messages, written on a shared blackboard, that depend on their inputs, their own private coin tosses and the messages so far; $\Pi(x, y)$ is the random transcript. The protocol is defined on all of $\mathcal X \times \mathcal Y$, and all its transcripts have the same length. For $L \subseteq \mathcal X \times \mathcal Y$ and $f : L \to \{0, 1\}$, $\Pi$ is a *$\delta$-error protocol* for $f$ if there is a function $\Pi_{\mathrm{out}}$ on transcripts with $\Pr[\Pi_{\mathrm{out}}(\Pi(x, y)) = f(x, y)] \ge 1 - \delta$ for every $(x, y) \in L$. Its *cost* $|\Pi|$ is the maximum length of a transcript, and the *$\delta$-error randomized communication complexity* $R_\delta(f)$ is the least cost of a $\delta$-error protocol for $f$. Mutual information $I(\,\cdot\,; \cdot)$ and conditional mutual information $I(\,\cdot\,; \cdot \mid \cdot)$ of random variables with finitely many values are taken with logarithms to base $2$.

Let $\mu$ be a distribution on $L$ and $(X, Y) \sim \mu$.

- The *information cost* of $\Pi$ with respect to $\mu$ is $I(X, Y; \Pi(X, Y))$, where the coins of $\Pi$ are independent of $(X, Y)$.
- The *$\delta$-error information complexity* $\mathrm{IC}_{\mu, \delta}(f)$ is the minimum information cost of a $\delta$-error protocol for $f$ with respect to $\mu$.

Now let $T$ be a random variable with values in a finite set $\mathcal T$, and let $\eta$ be the joint distribution of $((X, Y), T)$ on $L \times \mathcal T$. Then $\eta$ is a *mixture of product distributions* if $X$ and $Y$ are independent conditioned on $T$.

- The *conditional information cost* of $\Pi$ with respect to such an $\eta$ is $I(X, Y; \Pi(X, Y) \mid T)$, where the coins of $\Pi$ are independent of $((X, Y), T)$.
- The *$\delta$-error conditional information complexity* $\mathrm{CIC}_{\eta, \delta}(f)$ is the minimum conditional information cost of a $\delta$-error protocol for $f$ with respect to $\eta$.

## Sources

- Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, [https://doi.org/10.1016/j.jcss.2003.11.006](https://doi.org/10.1016/j.jcss.2003.11.006): Section 2 (the communication model and the information-theoretic notation) and Section 4, Definitions 4.1, 4.2, 4.4 and 4.5.
