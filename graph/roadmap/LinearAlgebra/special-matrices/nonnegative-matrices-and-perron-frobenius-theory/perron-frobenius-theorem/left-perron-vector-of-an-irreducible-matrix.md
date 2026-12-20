# Positive left Perron vector of an irreducible matrix

Let $A$ be a real square matrix with rows and columns indexed by a nonempty finite set $S$, and suppose $A$ is irreducible: its entries are nonnegative, and for all $i, j \in S$ there is a path $i = i_0, i_1, \dots, i_k = j$ of length $k \ge 1$ with $A_{i_{t-1} i_t} > 0$ for every $t$. Let $r$ be the largest absolute value $|\mu|$ of a complex eigenvalue $\mu$ of $A$, that is, of a complex number $\mu$ with $\det(\mu E - A_{\mathbb{C}}) = 0$, where $E$ is the identity matrix and $A_{\mathbb{C}}$ is the [complexification](to-complex-matrix.md) of $A$. Then $r > 0$, and there is a vector $w \in \mathbb{R}^S$ with $w_i > 0$ for every $i \in S$ such that $w^{\mathsf T} A = r\, w^{\mathsf T}$, that is, $\sum_{i \in S} w_i A_{ij} = r\, w_j$ for every $j \in S$.

The page assumes that the paths in the definition of irreducibility have length $k \ge 1$.

## Remarks

Neither source requires paths of positive length in its definition of irreducibility. Brouwer and Haemers call $T \ge 0$ irreducible when for all $i, j$ some power $T^k$ has a positive $(i, j)$ entry, without saying whether $k = 0$ is allowed (Sect. 2.2, p. 22); Meyer calls a square matrix irreducible when no permutation matrix $P$ makes $P^{\mathsf T} A P$ block upper triangular with square diagonal blocks (Sect. 8.3, p. 671). The page adds the assumption that the paths have length at least $1$.

## Depends on

- [Complexification of a real matrix](to-complex-matrix.md)

## Proof depends on

- [Perron–Frobenius theorem for irreducible nonnegative matrices](perron-frobenius.md): applied to $A^{\mathsf T}$.
- [Irreducibility passes to the transpose](is-irreducible-transpose.md)
- [The Perron root is the spectral radius](../norm-le-of-mem-spectrum-of-vec-mul-eq-sm.md): the eigenvalue of the positive left eigenvector is $r$.

## Sources

- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, New York, 2012, Sect. 2.2: Theorem 2.2.1, p. 22, for an irreducible $T \ge 0$ (the positive number $\theta_0$, a positive vector $x_0$ with $T x_0 = \theta_0 x_0$, and $|\theta| \le \theta_0$ for every eigenvalue $\theta$ of $T$), and the opening of the proof of its item (iv), which runs the argument of item (i) on left eigenvectors to obtain a positive vector $y_0$ with $y_0^{\mathsf T} T = \eta_0 y_0^{\mathsf T}$ and shows $\eta_0 = \theta_0$ (read in the authors' preprint of 4 May 2025, p. 31).
- C. D. Meyer, *Matrix Analysis and Applied Linear Algebra*, SIAM, 2000, Sect. 8.3, Example 8.3.1, p. 674: for an irreducible $A \ge 0$ with $r = \rho(A)$, the solution uses the Perron vector $q > 0$ of $A^{\mathsf T}$, with $q^{\mathsf T}(A - rI) = 0$; Sect. 8.2, p. 666, names the Perron vector of $A^{\mathsf T}$ the left-hand Perron vector of a positive matrix $A$.
