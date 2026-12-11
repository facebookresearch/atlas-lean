# Goal branches and policy paths in the measurement-occurrence construction

This part of the reduction tracks the only outcomes that can keep a policy away from the goal.

In the process $Q(K)$ constructed from a measurement with Kraus matrices $K_1,\ldots,K_m$, fix a policy $\pi$ that chooses an action from the current density matrix. Its *policy path* starts at $\sigma_0=\rho_0$. At time $k$, take $\sigma_k$ to be the unique non-goal state of positive probability if one exists, and $\rho_g$ otherwise.

## Expansion

The first part of the argument verifies the construction: outcomes labeled “at goal” send the state to $\rho_g$ when observed, $\rho_g$ is absorbing, and each action satisfies the Kraus completeness relation (Lemmas 3–4 and Theorem 5). The second part shows why the policy path is well defined: at each time at most one non-goal state has positive probability (Lemma 6 and Definition 6).

The remaining steps track the upper-left $d\times d$ block along this path (Lemmas 7–8). For $n\ge1$, write $i_k=\pi(\sigma_{k-1})$, $L=K_{i_n}\cdots K_{i_1}$ and $D$ for the upper-left block of $\rho_0$. Lemma 9 gives the probability of being outside the goal at time $n$ as $\operatorname{Tr}(LDL^\dagger)$.

## Depends on

- [The measurement-occurrence construction](qmop-construction.md)
- [Goal quantum observable Markov decision processes](goal-qomdp.md)

## Proof depends on

None.

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, “Quantum partially observable Markov decision processes,” [*Physical Review A* **90**, 032311 (2014)](https://doi.org/10.1103/PhysRevA.90.032311). Numbering of [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2): Section IV.A, Lemmas 3–4, Theorem 5, Lemma 6, Definition 6 and Lemmas 7–9.
