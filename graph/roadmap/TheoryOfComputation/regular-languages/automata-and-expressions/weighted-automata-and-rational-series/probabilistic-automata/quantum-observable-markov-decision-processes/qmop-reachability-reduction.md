# A successful stationary quantum policy yields an impossible measurement word

Let $K_1,\ldots,K_m$ be the Kraus matrices of a measurement on $\mathbb C^d$. In the associated goal process $Q(K)$, the initial state is $I_{d+1}/(d+1)$ and the goal $\rho_g$ is the projection onto the last coordinate. Suppose a deterministic stationary policy, assigning one action to each current density matrix, gives $\Pr(\rho_n=\rho_g)=1$ at a finite time $n\ge 1$.

Then the measurement has an impossible outcome word. Specifically, if $i_1,\ldots,i_n$ are the indices of the actions selected along the policy path up to time $n$, their product in chronological order of application satisfies

$$
L^\dagger L=0,\qquad L=K_{i_n}\cdots K_{i_1}.
$$

## Depends on

- [The measurement-occurrence construction](qmop-construction.md)
- [Quantum measurement occurrence is undecidable for nine outcomes in dimension 15](../../../../../../QuantumInformation/quantum-foundations/quantum-measurement-occurrence/quantum-measurement-occurrence-is-undecidable.md)

## Proof depends on

- [Goal branches and policy paths in the measurement-occurrence construction](qmop-policy-paths.md)

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, “Quantum partially observable Markov decision processes,” [*Physical Review A* **90**, 032311 (2014)](https://doi.org/10.1103/PhysRevA.90.032311). Numbering of [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2): Section IV.A, Definition 4, Lemma 9 and the direction from a successful policy to a measurement word in the proof of Theorem 10.
