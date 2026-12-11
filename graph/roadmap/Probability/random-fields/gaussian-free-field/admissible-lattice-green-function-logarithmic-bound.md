# Logarithmic upper bound for the Green function on admissible lattice approximations

On admissible lattice approximations $D_N$ of an admissible planar domain, the Green function of simple random walk satisfies $G^{D_N}(x, y) \le \frac{2}{\pi}\log\frac{N}{|x - y| \vee 1}$ plus a constant, uniformly in $x, y \in D_N$, for all large $N$.

Let $D$ be an admissible domain and $(D_N)_{N \ge 1}$ a sequence of admissible lattice approximations of $D$. For $V \subsetneq \mathbb{Z}^2$ and $x, y \in \mathbb{Z}^2$ let

$$
G^V(x, y) := E^x\Bigl[\sum_{n=0}^{\tau_{V^c} - 1} 1_{\{X_n = y\}}\Bigr], \qquad \tau_{V^c} := \inf\{n \ge 0 : X_n \notin V\},
$$

where $(X_n)_{n \ge 0}$ is simple symmetric random walk on $\mathbb{Z}^2$ and $E^x$ is the expectation for $X_0 = x$. Let $g := 2/\pi$. Then there is $c \in \mathbb{R}$ such that for all $N$ large enough and all $x, y \in D_N$,

$$
G^{D_N}(x, y) \le g \log \frac{N}{|x - y| \vee 1} + c,
$$

where $|\cdot|$ is the Euclidean norm and $a \vee b := \max\{a, b\}$.

## Depends on

- [Admissible lattice approximations of a planar domain](admissible-lattice-approximations.md)

## Expansion

Record the monotonicity of $V \mapsto G^V(x, y)$ under inclusion (Exercise 1.3, p. 8). The source derives the bound from it and "the reasoning underlying the proof of Theorem 1.17" (pp. 14–16), in the proof of Theorem 1.27 (p. 17). Its Exercise 1.28 (p. 18) asks for the detailed proof.

## Sources

- M. Biskup, *Extrema of the two-dimensional discrete Gaussian free field*, in M. T. Barlow and G. Slade (eds.), *Random Graphs, Phase Transitions, and the Gaussian Free Field*, Springer Proc. Math. Stat. 304 (2020), 163–407, [DOI](https://doi.org/10.1007/978-3-030-32011-9_3); numbering and pages as in [arXiv:1712.09972v4](https://arxiv.org/abs/1712.09972v4): (1.3) and Exercise 1.3, p. 8; (1.47) in the proof of Theorem 1.27, p. 17; Exercise 1.28, p. 18.
