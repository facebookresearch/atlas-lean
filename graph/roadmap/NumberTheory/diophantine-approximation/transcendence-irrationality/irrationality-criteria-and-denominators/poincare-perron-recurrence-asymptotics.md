# Poincaré–Perron theorem for linear recurrences

Let $k \ge 1$, and let $(c_0(n))_{n \ge 0}, \dots, (c_{k-1}(n))_{n \ge 0}$ be complex sequences converging to limits $c_0, \dots, c_{k-1} \in \mathbb{C}$ as $n \to \infty$. Suppose the roots $\lambda_1, \dots, \lambda_k \in \mathbb{C}$ of the limiting characteristic polynomial

$$
P(\lambda) = \lambda^k + c_{k-1} \lambda^{k-1} + \dots + c_1 \lambda + c_0
$$

are nonzero and have pairwise distinct moduli $|\lambda_1| > |\lambda_2| > \dots > |\lambda_k| > 0$. Then:

1. (**Poincaré**) For every solution $(u_n)_{n \ge 0}$ of the recurrence $u_{n+k} + \sum_{j=0}^{k-1} c_j(n) u_{n+j} = 0$ ($n \ge 0$), either $u_n = 0$ for all sufficiently large $n$, or there exists $i \in \{1, \dots, k\}$ such that $u_n \ne 0$ eventually and $\lim_{n \to \infty} u_{n+1} / u_n = \lambda_i$.
2. (**Perron**) If in addition $c_0(n) \ne 0$ for all $n \ge 0$, then the $k$-dimensional complex vector space of solutions admits a basis $(u^{(1)}, \dots, u^{(k)})$ satisfying $\lim_{n \to \infty} u^{(i)}_{n+1} / u^{(i)}_n = \lambda_i$ for each $i \in \{1, \dots, k\}$.

In particular, every solution $(u_n)$ with $\lim_{n\to\infty} u_{n+1}/u_n = \lambda_i$ satisfies $\lim_{n\to\infty} |u_n|^{1/n} = |\lambda_i|$.

## Depends on

None.

## Proof depends on

None.

## Proof route

Rewrite the $k$-th order recurrence as the first-order system $v_{n+1} = (A + E_n) v_n$ in $\mathbb{C}^k$, where $A$ is the companion matrix of $P$ (diagonalizable with eigenvalues $\lambda_1, \dots, \lambda_k$) and $E_n \to 0$. Conjugating $A$ to $\operatorname{diag}(\lambda_1, \dots, \lambda_k)$ splits $\mathbb{C}^k$ into one-dimensional eigenspaces with separated growth rates $|\lambda_1| > \dots > |\lambda_k| > 0$. Cone-invariance arguments establish that any nonzero trajectory eventually aligns with a single eigenspace (Poincaré), while invertibility of $A + E_n$ (guaranteed by $c_0(n) \ne 0$) enables backward-forward shooting / discrete Levinson perturbation to construct a basis matching every eigenvalue (Perron).

## Sources

- H. Poincaré, [*Sur les équations linéaires aux différentielles ordinaires et aux différences finies*](https://doi.org/10.2307/2369270), *American Journal of Mathematics* 7 (1885), no. 3, pp. 203–258, §I.
- O. Perron, [*Über Summengleichungen und Poincarésche Differenzengleichungen*](https://doi.org/10.1007/BF01458689), *Mathematische Annalen* 84 (1921), pp. 1–15, Satz 1.
- S. Elaydi, *An Introduction to Difference Equations*, 3rd ed., Springer, 2005, §8.2.
