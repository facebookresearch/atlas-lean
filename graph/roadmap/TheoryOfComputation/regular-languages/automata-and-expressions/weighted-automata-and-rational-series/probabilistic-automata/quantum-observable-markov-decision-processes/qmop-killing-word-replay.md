# Time-dependent replay of an impossible measurement word

Let $K_1,\ldots,K_m$ be the Kraus matrices of a measurement on $\mathbb C^d$. Let $i_1,\ldots,i_n$ be a nonempty finite word of outcome indices, put $L=K_{i_n}\cdots K_{i_1}$, and suppose $L^\dagger L=0$.

In the associated goal process $Q(K)$, start at $I_{d+1}/(d+1)$. At step $k$ take action $i_k$, independently of the state, for $1\le k\le n$. At time $n$ the state is the projection onto the last coordinate with probability one. This policy uses the step number; the conclusion does not require a stationary policy that replays the word.

## Depends on

- [The measurement-occurrence construction](qmop-construction.md)
- [Quantum measurement occurrence is undecidable for nine outcomes in dimension 15](../../../../../../QuantumInformation/quantum-foundations/quantum-measurement-occurrence/quantum-measurement-occurrence-is-undecidable.md)

## Proof depends on

- [Goal branches and policy paths in the measurement-occurrence construction](qmop-policy-paths.md)

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, “Quantum partially observable Markov decision processes,” [*Physical Review A* **90**, 032311 (2014)](https://doi.org/10.1103/PhysRevA.90.032311). Numbering of [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2): Section IV.A, Definition 5, Lemma 9 and the time-dependent replay calculation in the proof of Theorem 10.
