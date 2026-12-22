# Effective convergence of matching monotone computable bounds

**Corollary (Boche, Schaefer and Poor, Corollary 11).** Let $(F_N)_{N\ge 1}$ and $(G_N)_{N\ge 1}$ be computable sequences of computable continuous real-valued functions on $[0,1]$. Suppose that for every $N\ge 1$ and $x\in[0,1]$,

$$
F_N(x)\le F_{N+1}(x)\le G_{N+1}(x)\le G_N(x),
$$

and that both sequences converge pointwise to the same function $\Phi:[0,1]\to\mathbb R$. Then $\Phi$ is computable continuous. There is a computable function $\varphi:\mathbb{Z}_{>0}\to\mathbb{Z}_{>0}$ such that for every $M\ge 1$, every $N\ge\varphi(M)$, and every $x\in[0,1]$,

$$
0\le \Phi(x)-F_N(x)<2^{-M},\qquad 0\le G_N(x)-\Phi(x)<2^{-M}.
$$

A sequence of reals is computable if one algorithm, given a term index and a positive integer $k$, returns a rational within $2^{-k}$ of that term. A real-valued function $U$ on $[0,1]$ is *computable continuous* if it maps each computable sequence $(x_j)$ in $[0,1]$ to a computable sequence $(U(x_j))$ and has an effective modulus of uniform continuity: a computable function $d:\mathbb{Z}_{>0}\to\mathbb{Z}_{>0}$ such that for every $k\ge 1$ and all $x,y\in[0,1]$, $|x-y|\le 1/d(k)$ implies $|U(x)-U(y)|\le 2^{-k}$.

For a computable sequence of such functions $(U_N)_{N\ge 1}$, both conditions are uniform in $N$. For each computable input sequence $(x_j)$, a single algorithm given $(N,j,k)$ returns a rational within $2^{-k}$ of $U_N(x_j)$. There is a single computable function $d:\mathbb{Z}_{>0}^2\to\mathbb{Z}_{>0}$ such that for every $N,k\ge 1$ and all $x,y\in[0,1]$, $|x-y|\le 1/d(N,k)$ implies $|U_N(x)-U_N(y)|\le 2^{-k}$.

The key is that $G_N-F_N$ decreases pointwise to the computable continuous zero function. Its effective uniform convergence controls both errors because $\Phi$ lies between the two bounds.

## Proof depends on

- [Effective uniform convergence to a computable continuous limit](effective-uniform-convergence-of-monotone-computable-functions.md)

## Sources

- H. Boche, R. F. Schaefer and H. V. Poor, “Shannon meets Turing: non-computability and non-approximability of the finite state channel capacity,” Communications in Information and Systems 20 (2020), no. 2, 81–116, https://doi.org/10.4310/CIS.2020.v20.n2.a1; arXiv:2008.13270v2, §2.1, Definition 3, pp. 5–6, and §2.2, Corollary 11 and its proof, p. 11.
