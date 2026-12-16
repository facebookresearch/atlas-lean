# Alternating projections estimate the acceptance probability of a fixed witness

Let $V$ be a verifier circuit acting on a witness register $\mathsf{W}$ and an ancilla register initialized to $|0^m\rangle$, let $\Delta = I_{\mathsf{W}} \otimes |0^m\rangle\langle 0^m|$ and $\Pi = V^\dagger (|1\rangle\langle 1|_{out} \otimes I) V$. Let $Q = (I \otimes \langle 0^m|) \Pi (I \otimes |0^m\rangle)$ on $\mathsf{W}$ with spectral decomposition $Q = \sum_j p_j |\psi_j\rangle\langle\psi_j|$. Let $N \ge 1$. Starting from $|w\rangle|0^m\rangle$ for a unit vector $|w\rangle$ and alternately measuring $\{\Pi, I - \Pi\}$ and $\{\Delta, I - \Delta\}$ for $N$ rounds produces outcomes $y_1, \dots, y_{2N}$ such that the number of indices $i \le 2N - 1$ with $y_i = y_{i+1}$ is distributed as the mixture $\sum_j |\langle w | \psi_j\rangle|^2 \, \mathrm{Bin}(2N - 1, p_j)$. The initial $\Delta$ outcome is known but is not counted.

## Proof sketch

Write $\varphi_j = |\psi_j\rangle|0^m\rangle$. Then $\Delta \varphi_j = \varphi_j$, $\Delta \Pi \varphi_j = p_j \varphi_j$ and $\Pi^2 = \Pi$, so the span of the vectors $\varphi_j$ and $\Pi \varphi_j$ is invariant under both projections; it contains every initial state, and the rest of the space receives no amplitude. Distinct $j$ give orthogonal blocks, since $\langle \Pi \varphi_i, \Pi \varphi_j\rangle = \langle \varphi_i, \Pi \varphi_j\rangle = p_j \delta_{ij}$. For $0 < p_j < 1$ the block spanned by $\varphi_j$ and $\Pi \varphi_j$ is two-dimensional, and in it $\Delta$ and $\Pi$ are rank-one projections at angle $\theta_j$ with $\cos^2 \theta_j = p_j$; alternating measurements form a two-state Markov chain whose transitions repeat the last outcome with probability $p_j$ independently. For $p_j \in \{0, 1\}$ the block is the line of $\varphi_j$, on which $\Delta$ acts as the identity and $\Pi$ is zero ($p_j = 0$) or the identity ($p_j = 1$), so the outcomes always differ or always agree, as $\mathrm{Bin}(2N - 1, p_j)$ says. Expanding $|w\rangle$ in the eigenbasis of $Q$ gives the mixture.

## Remarks

Marriott and Watrous (Section 3, proof of Theorem 3.3) record the known outcome $y_0 = 1$ of the initial state and the agreement string $z = (z_1, \dots, z_L)$ with $z_i = 1$ if $y_i = y_{i-1}$ and $z_i = 0$ otherwise, so their count includes $z_1$. For an eigenvector $|\psi_j\rangle$ of $Q$ the probability of an agreement string $z$ is $p_j^{w(z)} (1 - p_j)^{L - w(z)}$, where $w(z)$ is the number of ones in $z$; for a unit witness it is the mixture of these probabilities with weights $|\langle w | \psi_j\rangle|^2$. With $L = 2N$ their statistic has $2N$ comparisons. The law above is the marginal of theirs with $z_1$ dropped: summing over $z_1$ adds its two probabilities $p_j$ and $1 - p_j$, leaving the binomial law of the $2N - 1$ agreements among the measured outcomes.

## Expansion

Statement prerequisites:

- [QMA for promise problems](../../local-hamiltonian-problem/qmapromise.md)

## Sources

- Chris Marriott, John Watrous, "Quantum Arthur-Merlin games", Computational Complexity 14 (2005); arXiv:cs/0506068.
