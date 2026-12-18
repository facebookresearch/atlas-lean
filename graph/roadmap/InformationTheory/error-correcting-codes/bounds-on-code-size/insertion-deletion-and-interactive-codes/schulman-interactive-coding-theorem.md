# Schulman interactive coding theorem

Any two-party interactive protocol can be simulated over noisy channels with only a constant-factor blowup in communication and exponentially small failure probability, using tree codes.

**Theorem (Schulman, 1996).** Let $\pi$ be a deterministic two-party protocol in which the parties alternately exchange a total of $T$ bits over a noiseless binary channel. For every binary symmetric channel with crossover probability $p < \tfrac12$, there is a protocol $\Pi$ that exchanges $O(T)$ bits over this channel (in both directions, independent uses) such that, for every pair of inputs, at the end of $\Pi$ both parties know the transcript of $\pi$ on those inputs with probability at least $1 - 2^{-\Omega(T)}$. The constants depend only on $p$. Moreover there is a deterministic simulation with $O(T)$ transmissions that tolerates any adversarial corruption of at most a constant fraction ($\tfrac{1}{240}$) of the transmitted symbols.

## Expansion

A tree code of depth $T$ over a constant alphabet labels the edges of a $d$-ary tree so that any two paths diverging at depth $i$ have labels with relative Hamming distance at least a constant on their next $\ell$ edges; such codes exist by a probabilistic argument. Each party sends the tree-code encoding of its current guess of the transcript and its actions; the parties decode the other's path by minimum distance, detect inconsistencies, and backtrack. A potential argument shows progress is made in all but a constant fraction of rounds, and the tree-code distance property bounds the probability of long incorrect decodings by an exponentially decaying sum.

Key unstated prerequisites needed before this node is ready for formalization:

- Communication protocols and transcripts.
- Tree codes: definition and probabilistic existence.
- Potential-function analysis of rewind-if-error simulations.

## Depends on

- [Deterministic two-party protocol](../../../../TheoryOfComputation/communication-complexity/deterministic-communication-protocols/protocol.md)
- [Capacity of BSC, BEC and symmetric channels](../../../channel-coding/capacity-of-bsc-bec-and-symmetric-channels.md)

## Proof depends on

- [Deterministic two-party protocol](../../../../TheoryOfComputation/communication-complexity/deterministic-communication-protocols/protocol.md)
- [Capacity of BSC, BEC and symmetric channels](../../../channel-coding/capacity-of-bsc-bec-and-symmetric-channels.md)
- [Gilbert–Varshamov bound](../exists-code-pow-le-card-mul-sum.md)

## Sources

- L. J. Schulman, "Coding for interactive communication", *IEEE Transactions on Information Theory* 42(6) (1996), 1745–1756, [doi:10.1109/18.556671](https://doi.org/10.1109/18.556671) (main theorems).
