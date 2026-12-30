# Two-regime eigenvalue bounds for neighborhood graph denoising

Let $X_1,\ldots,X_n$ be independent draws from a common probability distribution on $\mathcal X\subseteq\mathbb R^D$ in either setting:

- $\mathcal X$ is an open connected domain with Lipschitz boundary and $m=D$.
- $\mathcal X$ is a compact connected smooth embedded manifold of dimension $m$ without boundary and with positive reach.

The sampling density with respect to Lebesgue measure or manifold volume, respectively, is Lipschitz and bounded above and below by positive constants. Take a nonnegative nonincreasing kernel $K$ supported on $[0,1]$, Lipschitz on that interval with $K(1)>0$, normalized by $\int_{\mathbb R^D}K(|z|)\,dz=1$ and with finite second moment. Set $W_{ij}=K(|X_i-X_j|/r)$ and $D_W=\operatorname{diag}(\sum_j W_{ij})$. Write $0=\lambda_1\le\cdots\le\lambda_n$ for the eigenvalues of the **unscaled** matrix $D_W-W$, with multiplicity.

For $n$ sufficiently large and $C_0(\log n/n)^{1/m}\le r\le c_0$ with $C_0$ sufficiently large and $c_0$ sufficiently small, with probability at least $1-C_1 n\exp(-c_1 n r^m)$ one has simultaneously for $2\le k\le n$

$$
c_2\min\{nr^{m+2}k^{2/m},nr^m\}\le\lambda_k\le C_2\min\{nr^{m+2}k^{2/m},nr^m\}.
$$

The positive constants are independent of $n,r,k$.

## Depends on

- [Geometric kernel graphs](../geometric-epsilon-and-gaussian-kernel-graphs.md)

## Proof depends on

- [Lower bound for all nonzero eigenvalues of a neighborhood graph](lower-eigenvalue-bound-for-neighborhood-graphs.md)
- [Upper bound for all eigenvalues of a neighborhood graph](upper-eigenvalue-bound-for-neighborhood-graphs.md)

## Expansion

The two bounds under Proof depends on give this result for a **bounded** domain and for dimension $m\ge1$. The statement above does not name these two hypotheses. What is left is a source check of (P1)–(P4): whether the domains there are bounded, and that $m\ge1$ is meant. The statement should then name the hypotheses.

## Sources

- A. Green, S. Balakrishnan and R. J. Tibshirani, [*Minimax Optimal Regression over Sobolev Spaces via Laplacian Regularization on Neighborhood Graphs*](https://proceedings.mlr.press/v130/green21a/green21a.pdf#page=4), AISTATS 2021, PMLR 130, 2602–2610, main PDF pp. 4–5, (7), (P1)–(P2), (K1); p. 8, Lemma 2, (15), for domains; p. 9, (P3)–(P4) and Theorem 4, for the manifold setting and application.
- Green, Balakrishnan and Tibshirani, [supplement to the same paper](https://proceedings.mlr.press/v130/green21a/green21a-supp.pdf#page=23), PDF pp. 8–9, §A4, proof of Lemma 2; pp. 22–23, §A6, (S1), Propositions 7–8 and (A.50), for the manifold spectrum; pp. 23 and 26, §A7.1, (A.51) and proof of Theorem 4, for use in the variance sum.

The two bounds under Proof depends on, which do not go through continuum eigenvalues, are derived here.
