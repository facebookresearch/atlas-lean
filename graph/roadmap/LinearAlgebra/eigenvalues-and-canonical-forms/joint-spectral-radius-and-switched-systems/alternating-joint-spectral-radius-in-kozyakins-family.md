# Alternating joint spectral radius in Kozyakin's family

There exists an integer $K\ge1$ such that the following holds for every integer $k\ge K$. Set

$$
t_k=\sin\frac{2\pi}{2k+1},
\qquad
u_k=\sin\frac{2\pi}{2k}.
$$

For $t\in\{t_k,u_k\}$, the matrices

$$
A_1(t)=\frac{1-t^4}{1-3\pi t^3/2}
\begin{bmatrix}
\sqrt{1-t^2}&-t\\
0&0
\end{bmatrix},
$$

$$
A_2(t)=(1-t^4)
\begin{bmatrix}
\sqrt{1-t^2}&-t\\
t&\sqrt{1-t^2}
\end{bmatrix}
$$

satisfy

$$
\rho(A_1(t_k),A_2(t_k))<1,
\qquad
\rho(A_1(u_k),A_2(u_k))>1.
$$

Here $\rho$ denotes the joint spectral radius of the indicated pair.

## Depends on

- [Joint spectral radius of a finite matrix family](joint-spectral-radius-of-a-finite-matrix-family.md)

## Proof depends on

Ahmadi and Jungers cite this result to Kozyakin [25] in §2, proof of Theorem 3, pp. 8–9:

> “have JSR less than one for $t=\sin\frac{2\pi}{2k+1}$ (for $k\in \mathbb{N}$ large enough), and JSR more than one for $t=\sin\frac{2\pi}{2k}$ (for $k\in \mathbb{N}$ large enough).”

## Expansion

- Decompose Kozyakin's proof of the stability and instability along the family (V. S. Kozyakin, Automation and Remote Control 51(6) (1990), 754–759) into separately stated, sourced prerequisites.

## Sources

- A. A. Ahmadi and R. M. Jungers, *Lower bounds on complexity of Lyapunov functions for switched linear systems*, Nonlinear Analysis: Hybrid Systems 21 (2016), 118–129, [published article](https://doi.org/10.1016/j.nahs.2016.01.003). Locators refer to the [open version, arXiv:1504.03761v1](https://arxiv.org/pdf/1504.03761v1), §2, Theorem 3 and its proof, pp. 8–9 (the result is attributed there to Kozyakin).
- V. S. Kozyakin, *Algebraic unsolvability of problem of absolute stability of desynchronized systems*, Automation and Remote Control 51(6) (1990), 754–759: the original result, cited by Ahmadi and Jungers as their reference [25].
