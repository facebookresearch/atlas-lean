# Füredi-Komlós theorem on eigenvalues of random symmetric matrices

For a random symmetric matrix with independent bounded entries of positive mean, the largest eigenvalue is asymptotically Gaussian around (n-1) times the mean, while all other eigenvalues stay within twice the standard deviation times sqrt(n).

**Theorem (Füredi and Komlós).** Let $A_n=(a_{ij})$ be an $n\times n$ real symmetric random matrix whose entries $a_{ij}$, $i\le j$, are independent with $|a_{ij}|\le K$ for a constant $K$, $Ea_{ij}=\mu$ and $\operatorname{Var}a_{ij}=\sigma^2$ for $i<j$, and $Ea_{ii}=\nu$. Let $\lambda_1\ge\dots\ge\lambda_n$ be its eigenvalues.

1. (Centred case.) If $\mu=\nu=0$, then with probability tending to $1$,

$$
\max_{1\le i\le n}|\lambda_i|\le2\sigma\sqrt n+O\big(n^{1/3}\log n\big).
$$

2. (Positive mean.) If $\mu>0$ and $\sigma>0$, then

$$
\lambda_1-\Big((n-1)\mu+\nu+\frac{\sigma^2}{\mu}\Big)\Rightarrow N(0,2\sigma^2),
$$

and with probability tending to $1$, $\max_{2\le i\le n}|\lambda_i|\le2\sigma\sqrt n+O\big(n^{1/3}\log n\big)$.

Combined with Wigner's semicircle law, which gives $\lambda_1\ge(2-o(1))\sigma\sqrt n$ in probability when $\sigma>0$, part 1 yields $\|A_n\|/\sqrt n\to2\sigma$ in probability in the centred case (also trivially when $\sigma=0$).

## Expansion

Part 1 uses the trace method: $E\operatorname{tr}A_n^{k}$ for even $k$ of order $n^{1/6}$ is bounded by counting closed walks on $\{1,\dots,n\}$ weighted by the entries, giving $E\operatorname{tr}A_n^k\le n\,(2\sigma\sqrt n+CkK)^k$ for even $k\le c\,n^{1/6}$ with constants $C,c$ depending only on $K$, and hence the norm bound by Markov's inequality. For part 2 write $A_n=EA_n+(A_n-EA_n)$ with $EA_n=\mu J+(\nu-\mu)I$ of rank one plus a multiple of the identity; Weyl interlacing and part 1 bound $\lambda_2,\dots,\lambda_n$, and a perturbation expansion of the top eigenvalue around $n^{-1/2}\mathbf 1$ gives $\lambda_1=(n-1)\mu+\nu+n^{-1}\mathbf 1^*(A_n-EA_n)\mathbf 1+\sigma^2/\mu+o_P(1)$, where the linear term is asymptotically $N(0,2\sigma^2)$. The lower bound in the centred corollary comes from the semicircle law. Pages needed: the trace-method norm bound and the perturbation of a simple top eigenvalue.

## Depends on

None.

## Proof depends on

- [Wigner's semicircle law](../../high-dimensional-probability/wigner-s-semicircle-law/wigner-semicircle.md)
- [Lindeberg–Feller central limit theorem](../../central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)

## Sources

- Z. Füredi and J. Komlós, The eigenvalues of random symmetric matrices, Combinatorica 1(3) (1981), 233-241, main theorem, <https://doi.org/10.1007/BF02579329>
