# An abstaining MKTP solver distinguishes parity-block outputs

Fix a prime $p$ and a constant $\varepsilon\in(0,1)$. For each positive integer $N$, put $s(N)=\lfloor N-\sqrt N\rfloor$. Suppose an $\mathrm{AC}^0[p]$ circuit family $(A'_N)_{N\ge 1}$ has outputs $0$, $1$, and $?$ (encoded by $00$, $01$, and $10$, respectively, with $11$ unused). On every $y\in\{0,1\}^N$, any output other than $?$ equals $1$ if $\mathrm{KT}(y)\le s(N)$ and $0$ otherwise. On at most an $\varepsilon$ fraction of the $N$-bit strings the circuit outputs $?$. Define $A_N(y)=0$ when $A'_N(y)=0$ and $A_N(y)=1$ otherwise. For each sufficiently large integer $n$, set $k=n^3$ and $N=nk+k$. If $X_1,\ldots,X_k$ are independent uniform $n$-bit strings and $U_N$ is a uniform $N$-bit string, then

$$
\Pr\bigl[A_N(G_{n,k}(X_1,\ldots,X_k))=1\bigr]=1,\qquad
\Pr\bigl[A_N(U_N)=1\bigr]\le \varepsilon+2^{-\sqrt N}.
$$

## Depends on

- [The parity-block generator](parity-block-generator.md)
- [KT complexity and the minimum KT problem MKTP](../reductions-to-mcsp-and-mktp/kt-complexity-and-mktp.md)
- [The class $\mathsf{AC}^0[m]$](../../../complexity-classes/time-and-space-complexity-classes/ac0-mod.md)

## Proof depends on

- [KT bound for parity-block generator outputs](parity-block-generator-kt-bound.md)

## Sources

- Shuichi Hirahara and Rahul Santhanam, "On the Average-Case Complexity of MCSP and Its Variants", Computational Complexity Conference (CCC), 2017, doi:10.4230/LIPIcs.CCC.2017.7, Section 5, Claim 34, p. 7:14.
