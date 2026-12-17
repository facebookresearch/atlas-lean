# Formula leaf lower bound for restricted MCSP

Use Boolean circuits over a fixed finite Boolean basis, with size measured by the number of wires. There is a constant $C>0$, depending only on the basis, with the following property. Let $m\ge 1$ and $s\ge\max\{2,m\}$ be integers, and put $n=2^m$. Let $f:\{0,1\}^n\to\{0,1\}$ accept exactly the truth tables of $m$-variable Boolean functions computable with at most $s$ wires. Let $\rho$ be a restriction on $[n]$ computed by a circuit with at most $s$ wires: on the $m$-bit representation of $i-1$, its two outputs indicate, respectively, whether $\rho(i)=1$ and whether $\rho(i)=*$. Put $V=\rho^{-1}(*)$. Then every De Morgan formula for $f|_\rho$ has at least $|V|-Cs\log_2 s$ leaves. Here a De Morgan formula is a tree with binary AND and OR gates and with literals in the free variables or Boolean constants at its leaves.

## Depends on

- [Regular random restrictions](regular-random-restrictions.md)
- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [Circuit complexity of a Boolean function and truth tables](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md)

## Proof depends on

None.

## Sources

- Shuichi Hirahara and Rahul Santhanam, "On the Average-Case Complexity of MCSP and Its Variants", Computational Complexity Conference (CCC), 2017, doi:10.4230/LIPIcs.CCC.2017.7, Section 4.2, Lemma 29, p. 7:13; wire-count convention in Section 2.1, p. 7:5.
