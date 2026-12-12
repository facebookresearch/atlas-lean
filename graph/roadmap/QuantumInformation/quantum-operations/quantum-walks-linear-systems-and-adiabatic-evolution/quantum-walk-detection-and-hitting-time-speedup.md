# Quantum walk detection of a marked state within the quantum hitting time

Given $T$ at least the quantum $\varepsilon$-error hitting time of a marked state $z$, the Szegedy walk detects whether $z$ is marked with $O(\log(1/\varepsilon)\, T)$ walk steps.

Let $P$ be an ergodic reversible Markov chain on a finite state space $X$ with stationary distribution $\pi$ ($\pi(x) P_{xy} = \pi(y) P_{yx}$), let $z \in X$, and let $0 < \varepsilon < 1$. Let $\mathrm{QHT}_\varepsilon(P, z)$ be the quantum $\varepsilon$-error $z$-hitting time of $P$ (Magniez–Nayak–Richter–Santha, §3.2, in the numbering of arXiv:0808.0084).

(Magniez–Nayak–Richter–Santha, Theorem 3.5 and Corollary 3.6 in arXiv:0808.0084v1) For every $T \ge \max\{1, \mathrm{QHT}_\varepsilon(P, z)\}$, the detection procedure run with precision $1/T$ on the stationary superposition $|\pi\rangle = \sum_{x \in X} \sqrt{\pi(x)}\, |x\rangle |p_x\rangle$ accepts with probability $1 - O(\varepsilon)$ when $z$ is marked and with probability $0$ when no state is marked, and uses $O(\log(1/\varepsilon) \cdot T)$ applications of the controlled walk operator.

## Proof sketch

Phase estimation applied to the walk operator with $z$ marked, whose phases near $0$ are controlled by the spectral data that define $\mathrm{QHT}_\varepsilon$, separates the two cases.

## Depends on

- [Szegedy discriminant spectral mapping theorem](szegedy-spectral-mapping-theorem.md)
- [Amplitude amplification](../../../ComputerScience/quantum-algorithms/amplitude-amplification.md)
- [Phase-estimation circuit](../../../ComputerScience/quantum-algorithms/quantum-phase-estimation/circuit.md)

## Proof depends on

- [Szegedy discriminant spectral mapping theorem](szegedy-spectral-mapping-theorem.md)
- [Exact phase readout, including the zero phase](../../../ComputerScience/quantum-algorithms/quantum-phase-estimation/exact-readout.md)
- [Probability of a phase-estimation outcome](../../../ComputerScience/quantum-algorithms/quantum-phase-estimation/outcome-probability.md)
- [Estimating an eigenphase to prescribed precision](../../../ComputerScience/quantum-algorithms/quantum-phase-estimation/prescribed-precision.md)

## Sources

- M. Szegedy, *Quantum speed-up of Markov chain based algorithms*, Proc. 45th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2004), 32–41, Theorem 1. <https://doi.org/10.1109/FOCS.2004.53>
- F. Magniez, A. Nayak, P. C. Richter and M. Santha, *On the hitting times of quantum versus random walks*, [Algorithmica **63** (2012), 91–116](https://doi.org/10.1007/s00453-011-9521-6); [arXiv:0808.0084v1](https://arxiv.org/abs/0808.0084v1), Theorem 3.3 (phase estimation with prescribed precision and error), Theorem 3.5 and Corollary 3.6 (detection).
