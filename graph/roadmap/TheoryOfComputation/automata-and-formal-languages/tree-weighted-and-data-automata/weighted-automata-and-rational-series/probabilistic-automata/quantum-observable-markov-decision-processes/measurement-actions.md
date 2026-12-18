# Turning measurement outcomes into actions of a goal QOMDP

Let $K_1,\ldots,K_m$ be complex $d\times d$ matrices, with $d,m\ge 1$ and
$\sum_i K_i^\dagger K_i=I_d$. Construct $Q(K)$ on $\mathbb C^{d+1}$ with one action $i$ for
each of these $m$ outcomes. Write $e$ for the last standard basis vector. The initial and goal
states are

$$
\rho_0=\frac{I_{d+1}}{d+1},\qquad \rho_g=ee^\dagger.
$$

For action $i$, reserve observation $d+2$ for the matrix $B_i=K_i\oplus 0$, formed by adjoining
a zero row and column. The remaining observations use an orthonormal eigenbasis
$v_{i1},\ldots,v_{i,d+1}$ of the positive semidefinite matrix

$$
Z_i=I_{d+1}-B_i^\dagger B_i
   =\left(\sum_{k\ne i}K_k^\dagger K_k\right)\oplus 1.
$$

If the corresponding eigenvalues are $z_{ij}$, the Kraus matrix for observation $j$ is
$C_{ij}=\sqrt{z_{ij}}\,e v_{ij}^\dagger$ for $1\le j\le d+1$, including the zero matrix when
$z_{ij}=0$.

**Theorem.** These data define a goal QOMDP. For every $i$,

$$
B_i^\dagger B_i+\sum_{j=1}^{d+1}C_{ij}^\dagger C_{ij}=I_{d+1}.
$$

Every $C_{ij}$ outcome that occurs with positive probability sends the state to $\rho_g$;
the $B_i$ outcome has probability zero at $\rho_g$.

## Depends on

- [Goal QOMDPs and finite-time reachability](goal-qomdps.md)

## Proof depends on

- [Spectral theorem for normal matrices](../../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md)

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, *Quantum POMDPs*, Physical Review A **90**, 032311 (2014), [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2), §IV.A, Definition 5, equations (15)–(18), Lemmas 3–4 and Theorem 5, pp. 6–7.
