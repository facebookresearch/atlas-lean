# Ideal POVM acceptance weight

Let $H_0, \dots, H_{m-1}$ be
$2^n \times 2^n$ complex matrices and $\psi \in \mathbb{C}^{2^n}$. The ideal test chooses
$j \in \{0, \dots, m-1\}$ uniformly at random, measures $\{H_j, 1 - H_j\}$ on $\psi$ and
accepts on the outcome $1 - H_j$, whose Born weight is
$\operatorname{Re} \langle \psi, (1 - H_j) \psi \rangle$. This is the acceptance weight
$\sum_{j < m} \frac{1}{m} \operatorname{Re} \langle \psi, (1 - H_j) \psi \rangle$.

The definition imposes no condition on the $H_j$ or on $\psi$; for $m = 0$ the sum is empty and
the value is $0$. When $m > 0$, $\psi$ is a unit vector and $0 \le H_j \le 1$ in the Loewner
order for every $j$, each $\{H_j, 1 - H_j\}$ is a two-outcome POVM and this weight is the
acceptance probability of the test; it then lies in $[0, 1]$ (`idealAcceptProb_mem_Icc`).
