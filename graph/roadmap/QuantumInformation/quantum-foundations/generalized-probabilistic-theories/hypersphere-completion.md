# Bounded block transformations admit hypersphere completions

Fix an integer $d \ge 0$, $u = (1, 0, \dots, 0)^\top \in \mathbb{R}^{d+1}$, and a finite set $\mathcal{T}_0 = \{T_1, \dots, T_K\}$ of $(d+1) \times (d+1)$ matrices with $u^\top T_i = u^\top$ for each $i$. Let $\mathcal{T}_{\mathrm{gen}} = \{T_w = T_{k_L} \cdots T_{k_1} : L \ge 0,\ w = k_1, \dots, k_L\}$, with $T_w$ the identity for $L = 0$. Suppose every $T_w \in \mathcal{T}_{\mathrm{gen}}$ is $T_w = \begin{pmatrix} 1 & 0_{1 \times d} \\ 0_{d \times 1} & R_w \end{pmatrix}$ with $R_w$ a $d \times d$ matrix satisfying $\|R_w\| \le \Lambda$ for some $\Lambda > 0$, where $\|\cdot\|$ is the spectral norm (largest singular value).

Then there are [hypersphere state and effect spaces](hypersphere-gpt.md) $\mathcal{S}_0 = \Sigma_{1,\epsilon}$ and $\mathcal{E}_0 = \operatorname{conv}(\Sigma_{1/2,\epsilon'} \cup \{0, u\})$ with $\epsilon, \epsilon' > 0$ such that $(\mathcal{S}_0, \mathcal{E}_0, \mathcal{T}_0)$ is [consistent](generalized-probabilistic-theories.md), namely $e^\top T_w \omega \ge 0$ for all $\omega \in \mathcal{S}_0$, $e \in \mathcal{E}_0$ and $T_w \in \mathcal{T}_{\mathrm{gen}}$. Here $\Sigma_{a,\epsilon} = \{(a, v) : v \in \mathbb{R}^d,\ \|v\| \le \epsilon\}$ with $\|\cdot\|$ the Euclidean norm on vectors, $0 = (0, 0, \dots, 0)^\top$, and $\operatorname{conv}$ the convex hull. For $d = 0$, $R_w$ is $0 \times 0$ with norm $0$.

## Depends on

- [Generalized probabilistic theories and consistency of transformations](generalized-probabilistic-theories.md)
- [Hypersphere theories are single-system GPTs](hypersphere-gpt.md)

## Proof depends on

- [Hypersphere theories are single-system GPTs](hypersphere-gpt.md)

## Sources

- Serge Massar, "Undecidability of consistency of generalized probabilistic theories", *Physical Review A* 114(4):042201, 2026, doi:[10.1103/42zl-6wmw](https://doi.org/10.1103/42zl-6wmw). Numbering of the version read, arXiv:2603.07002v4: Lemma 3.
