# The renewal root of the totient coefficients

For $j\ge1$ put

$$
a_j=(j+1)\log(j+1)-j\log j-1=\int_j^{j+1}\log t\,dt,\qquad F(z)=\sum_{j\ge1}a_jz^j ,
$$

and define $g_0=1$ and $g_{n+1}=\sum_{d=0}^{n}a_{d+1}g_{n-d}$ for $n\ge0$.

1. All $a_j$ are positive, the sequence $(a_j)$ is increasing, and $F(z)$ converges for $|z|<1$.
2. There is exactly one $\rho\in(0,1)$ with $F(\rho)=1$, and $\frac12<\rho<\frac35$.
3. Put $\lambda=\log(1/\rho)$ and $\gamma=\bigl(\sum_{j\ge1}ja_j\rho^j\bigr)^{-1}$. Then all $g_n$ are positive, and there is a $\vartheta<1$ with

    $$
    g_n=\gamma\,\rho^{-n}\bigl(1+O(\vartheta^n)\bigr)\qquad(n\to\infty).
    $$

4. $\gamma<\lambda$.

These are the numbers $a_j$, $\rho$, $\lambda$ and $\gamma$ of the page on the [arithmetic approximants](finite-coefficients.md), where $\rho$ is written as the infimum of all $z\in(0,1)$ with $F(z)=1$.

## Depends on

- [Arithmetic approximants for the totient-counting coefficient](finite-coefficients.md), for the same numbers

## Proof depends on

- [Identity theorem for analytic functions](../../../../../Analysis/complex-analysis/cauchy-theory/identity-theorem-for-analytic-functions.md): zeros of $1-F$ are isolated

## Expansion

Find the place where these coefficients are introduced in Ford's work on the distribution of totients, and compare the root. The proof writes $\sum g_nz^n=1/(1-F(z))$ and removes the simple pole at $\rho$.

## Sources

- OpenAI, TotientAsymptotic comparator (not read; unverified), for the use of this root.
- The four assertions are derived here.
- The only source given for this statement is OpenAI's published material, which we have not read; we have not checked the statement against a source.
