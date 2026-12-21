# Computable switching parameters from halting times

**Lemma (Boche, Schaefer and Poor, proof of Theorem 19).** Let $A\subseteq\mathbb N$ be recursively enumerable but not recursive. There is a computable sequence $(\lambda_n)_{n\in\mathbb N}$ in $[0,1/2]$ such that $\lambda_n>0$ exactly when $n\in A$. Here computability means that a single algorithm, given $n$ and a positive integer $k$, produces a rational within $2^{-k}$ of $\lambda_n$.

Choose a machine that halts precisely on inputs in $A$. Set $\lambda_n=2^{-\ell}$ if the machine halts on input $n$ at step $\ell\ge 1$, and set $\lambda_n=0$ if it never halts. To approximate $\lambda_n$, run the machine for $m$ steps. Return $2^{-\ell}$ if it halts within that time and $2^{-m}$ otherwise. In the latter case, both the returned value and $\lambda_n$ lie in $[0,2^{-m}]$, so taking $m=k+1$ guarantees the required precision.

## Sources

- H. Boche, R. F. Schaefer and H. V. Poor, “Shannon meets Turing: non-computability and non-approximability of the finite state channel capacity,” Communications in Information and Systems 20 (2020), no. 2, 81–116, https://doi.org/10.4310/CIS.2020.v20.n2.a1; arXiv:2008.13270v2, §4.1, proof of Theorem 19, pp. 18–20, especially (14) and the construction of $\lambda_n^*$.
