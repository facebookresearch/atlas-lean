# Effective uniform convergence to a computable continuous limit

**Theorem (Boche, Schaefer and Poor, Theorem 10).** Let $F:[0,1]\to\mathbb R$ be computable continuous, and let $(F_N)_{N\ge 1}$ be a computable sequence of computable continuous functions on $[0,1]$. Suppose that for every $x\in[0,1]$, the sequence $(F_N(x))_{N\ge 1}$ is nondecreasing and tends to $F(x)$. Then there is a computable function $\varphi$ from positive integers to positive integers such that for every positive integer $M$, every $N\ge\varphi(M)$, and every $x\in[0,1]$,

$$
0\le F(x)-F_N(x)<2^{-M}.
$$

The rate is uniform in $x$. The decreasing version gives the same conclusion with $F_N(x)-F(x)$ as the error.

A sequence of reals is computable if one algorithm, given a term index and a positive integer $k$, returns a rational within $2^{-k}$ of that term. A real-valued function $U$ on $[0,1]$ is *computable continuous* if it maps each computable sequence $(x_j)$ in $[0,1]$ to a computable sequence $(U(x_j))$ and has an effective modulus of uniform continuity: a computable function $d:\mathbb{Z}_{>0}\to\mathbb{Z}_{>0}$ such that for every $k\ge 1$ and all $x,y\in[0,1]$, $|x-y|\le 1/d(k)$ implies $|U(x)-U(y)|\le 2^{-k}$.

For a computable sequence of such functions $(U_N)_{N\ge 1}$, both conditions are uniform in $N$. For each computable input sequence $(x_j)$, a single algorithm given $(N,j,k)$ returns a rational within $2^{-k}$ of $U_N(x_j)$. There is a single computable function $d:\mathbb{Z}_{>0}^2\to\mathbb{Z}_{>0}$ such that for every $N,k\ge 1$ and all $x,y\in[0,1]$, $|x-y|\le 1/d(N,k)$ implies $|U_N(x)-U_N(y)|\le 2^{-k}$.

## Sources

- H. Boche, R. F. Schaefer and H. V. Poor, “Shannon meets Turing: non-computability and non-approximability of the finite state channel capacity,” Communications in Information and Systems 20 (2020), no. 2, 81–116, https://doi.org/10.4310/CIS.2020.v20.n2.a1; arXiv:2008.13270v2, §2.1, Definition 3, pp. 5–6, and §2.2, Theorem 10 and the second remark following its proof, pp. 9–10.
