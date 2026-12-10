# Exact depth-1 QAOA MaxCut expectation on regular triangle-free graphs

For depth-$1$ QAOA on MaxCut over any $d$-regular triangle-free graph, every edge has an identical closed-form cut probability in $(\gamma, \beta)$, yielding the exact optimal cut fraction $\frac{1}{2} + \frac{1}{3\sqrt{3}} \approx 0.69245$ on $3$-regular triangle-free graphs.

Let $G = (V, E)$ be a $d$-regular triangle-free graph ($d \ge 2$) and consider depth-$1$ QAOA for the MaxCut cost Hamiltonian $C = \sum_{\{u, v\} \in E} \frac{1}{2}(I - Z_u Z_v)$ with angles $(\gamma, \beta) \in \mathbb{R}^2$. Because $G$ is triangle-free, the radius-$1$ neighborhood of every edge $e = \{u, v\} \in E$ consists of $u, v$ together with $d - 1$ distinct additional neighbors of $u$ and $d - 1$ disjoint additional neighbors of $v$.

Then for every edge $e = \{u, v\} \in E$, the exact cut probability under $|\gamma, \beta\rangle$ is

$$
\left\langle \gamma, \beta \middle| \frac{I - Z_u Z_v}{2} \middle| \gamma, \beta \right\rangle = \frac{1}{2} + \frac{1}{2} \sin(4\beta) \sin(\gamma) \cos^{d-1}(\gamma).
$$

Maximizing over $(\gamma, \beta)$ sets $\sin(4\beta) = 1$ and $\cos^2(\gamma) = (d - 1)/d$, giving the exact optimal depth-$1$ cut fraction

$$
\max_{\gamma, \beta} \frac{\langle \gamma, \beta | C | \gamma, \beta \rangle}{|E|} = \frac{1}{2} + \frac{1}{2\sqrt{d}} \left(1 - \frac{1}{d}\right)^{(d-1)/2},
$$

which equals $\frac{1}{2} + \frac{1}{3\sqrt{3}} \approx 0.69245$ when $d = 3$.

## Proof sketch

Apply the light-cone locality theorem to reduce $\langle \gamma, \beta | Z_u Z_v | \gamma, \beta \rangle$ to the $2d$-vertex double-star neighborhood of $\{u, v\}$. Conjugating $Z_u$ by $e^{i\beta X_u}$ produces $\cos(2\beta) Z_u + \sin(2\beta) Y_u$. Evaluating the $e^{i\gamma C}$ conjugation in the $|+\rangle^{\otimes 2d}$ state cancels the $Y_u Y_v$ cross-term because $u$ and $v$ share no common neighbors, while the $Z_u Y_v + Y_u Z_v$ terms yield $-\sin(4\beta)\sin(\gamma)\cos^{d-1}(\gamma)$. Differentiating $\sin(\gamma)\cos^{d-1}(\gamma)$ locates the exact maximum at $\tan^2(\gamma) = 1/(d-1)$.

## Depends on

- [Light-cone locality theorem for depth-p QAOA](qaoa-light-cone-locality-theorem.md)
- [Weight of a cut](../../../../ComputerScience/approximation-algorithms/goemans-williamson-max-cut-algorithm/cut-weight.md)

## Proof depends on

- [Light-cone locality theorem for depth-p QAOA](qaoa-light-cone-locality-theorem.md)
- [Pauli strings and the Pauli group modulo $i$ as a Heisenberg group](../../../../QuantumInformation/quantum-foundations/pauli-groups-and-clifford-observables/pauli-group-modulo-i.md)
- [Weight of a cut](../../../../ComputerScience/approximation-algorithms/goemans-williamson-max-cut-algorithm/cut-weight.md)

## Sources

- Z. Wang, S. Hadfield, Z. Jiang, and E. G. Rieffel, *Quantum approximate optimization algorithm for MaxCut: A fermionic view*, Physical Review A 97(2) (2018), 022304, §III, Eq. (17)–(19), [DOI:10.1103/PhysRevA.97.022304](https://doi.org/10.1103/PhysRevA.97.022304).
- J. Basso, E. Farhi, K. Marwaha, B. Villalonga, and L. Zhou, *The Quantum Approximate Optimization Algorithm at High Depth for MaxCut on Large-Girth Regular Graphs and the Sherrington-Kirkpatrick Model*, TQC 2022, LIPIcs 232 (2022), 7:1–7:21, §2, [DOI:10.4230/LIPIcs.TQC.2022.7](https://doi.org/10.4230/LIPIcs.TQC.2022.7).
