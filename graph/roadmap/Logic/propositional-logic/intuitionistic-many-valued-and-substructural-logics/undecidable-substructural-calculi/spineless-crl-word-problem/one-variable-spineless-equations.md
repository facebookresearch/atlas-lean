# Spineless one-variable basic equations

Let $[n, P] : x^n \leq \bigvee_{p \in P} x^p$ be a one-variable [basic equation](../simple-and-spineless-equations-over.md), where $n \geq 1$ is a positive integer and $P \subseteq \mathbb{N}$ is a finite set with $P \neq \emptyset$ and $P \neq \{0\}$ ($x^0 = 1$). Its linearization over $\mathsf{CRL}$ is the $n$-variable [simple equation](../simple-and-spineless-equations-over.md)

$$
[D] : x_1 \cdots x_n \leq \bigvee \left\{ x_1^{d(1)} \cdots x_n^{d(n)} : d \in \mathbb{N}^n,\; \sum_{i=1}^n d(i) \in P \right\},
$$

which is equivalent to $[n, P]$ over $\mathsf{CRL}$. This linearization $[D]$ is [spineless](../simple-and-spineless-equations-over.md) if and only if either $[n, P]$ is trivial ($n \in P$) or $P$ contains at least two distinct positive integers.

## Depends on

- [Simple and spineless equations over commutative residuated lattices](../simple-and-spineless-equations-over.md)

## Proof depends on

None.

## Sources

- Nikolaos Galatos and Gavin St. John, "Most simple extensions of $\mathsf{FL_e}$ are undecidable", *The Journal of Symbolic Logic* 87(3):1156–1200, 2022, doi:10.1017/jsl.2021.46 (not read; unverified); read as arXiv:2005.00645v1, <https://arxiv.org/abs/2005.00645v1>: Section 5.2, Lemma 5.4 and Equation (4) of arXiv:2005.00645v1.
