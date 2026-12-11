# Extracting a word coefficient by matrix evaluation

Let $w=z_{k_1}\cdots z_{k_\ell}$ be a word in the letters $z_1,\ldots,z_d$. For $1\le j\le d$, put

$$
B_j=\sum_{\substack{1\le i\le\ell\\ k_i=j}} E_{i,i+1}
\quad\in\operatorname{Mat}_{\ell+1}(\mathbb Z_{\ge 0}),
$$

where $E_{i,i+1}$ has a single $1$ at row $i$, column $i+1$, and zeros elsewhere. For every noncommutative polynomial $p\in\mathbb C\langle z_1,\ldots,z_d\rangle$, the $(1,\ell+1)$ entry of $p(B_1,\ldots,B_d)$ is the coefficient of $w$ in $p$.

## Depends on

This node has no prerequisites.

## Proof depends on

No additional prerequisites.

## Sources

- G. De les Coves, J. Graf, A. Klingler and T. Netzer, [*Positive moments forever: Undecidable and decidable cases*](https://doi.org/10.1016/j.laa.2025.05.015), Linear Algebra and its Applications 722 (2025), 255–275; [arXiv:2404.15053v2](https://arxiv.org/abs/2404.15053v2), §4.2, construction of the test matrices in the proof of Theorem 22.
