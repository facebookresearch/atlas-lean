# Generalized Pólya urn with random additions

Fix $d\ge 1$ colours and a nonzero initial column of counts $U_0\in\mathbb N^d$, where $0\in\mathbb N$. For each colour $i$, let $\xi_i=(\xi_{ij})_{j=1}^d$ have a prescribed law on $\mathbb N^d$, with $\mathbb E[\xi_{ij}^2]<\infty$ for every $j$.

At draw $n\ge 1$, choose one of the balls uniformly. Given the history through draw $n-1$, the probability of colour $i$ is $U_{n-1,i}/|U_{n-1}|$, where $|x|=\sum_{j=1}^d x_j$ for a count vector $x$. Return the ball. Given its colour $i$, add a fresh copy of $\xi_i$, independently of the history. The resulting counts are $U_n$.

In random matrix notation, sample a new copy $R_n$ of a random matrix $R$ independently of the draw and the past. For each $i$, row $i$ of $R$ has the distribution of $\xi_i$. For drawn colour $i$, set $U_{n,j}=U_{n-1,j}+R_{n,ij}$. The mean addition matrix uses the **drawn** colour as row index: $A_{ij}=\mathbb E[\xi_{ij}]$.

Call $A$ irreducible if for every pair $i,j$ there is an integer $k\ge 1$ with $(A^k)_{ij}>0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Janson, [*Functional limit theorems for multitype branching processes and generalized Pólya urns*](https://www2.math.uu.se/~svantejs/papers/sj154_2.pdf), Stochastic Processes and their Applications 110 (2004), 177–245, author's revision of 11 November 2003, §1, pp. 1–2, and §2, (2.1) and (A2), p. 4. Here all activities are one, additions are nonnegative and the initial counts are fixed. Janson's matrix is $A^{\mathsf T}$.
- U. Gangopadhyay and K. Maulik, [*Almost Sure Convergence of Randomized Urn Models with Application to Elephant Random Walk*](https://arxiv.org/abs/1909.10862v3), Statistics & Probability Letters 191 (2022), 109642, arXiv:1909.10862v3, §1, (1), Assumption 1.1 and the definition of irreducibility, p. 1, and Theorem 2.3, p. 3 (i.i.d. replacement matrices).
