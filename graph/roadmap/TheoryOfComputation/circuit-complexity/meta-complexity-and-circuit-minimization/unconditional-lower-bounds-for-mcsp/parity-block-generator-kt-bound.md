# KT bound for parity-block generator outputs

There are a constant $C>0$ and integers $a\ge 1$ and $n_0\ge 2$ such that, for each integer $n\ge n_0$, with $k=n^3$, every seed $(x_1,\ldots,x_k)\in(\{0,1\}^n)^k$ satisfies

$$
\mathrm{KT}\bigl(G_{n,k}(x_1,\ldots,x_k)\bigr)\le nk+C n(\log_2 n)^a.
$$

## Depends on

- [The parity-block generator](parity-block-generator.md)
- [KT complexity and the minimum KT problem MKTP](../reductions-to-mcsp-and-mktp/kt-complexity-and-mktp.md)

## Proof depends on

None.

## Sources

- Shuichi Hirahara and Rahul Santhanam, "On the Average-Case Complexity of MCSP and Its Variants", Computational Complexity Conference (CCC), 2017, doi:10.4230/LIPIcs.CCC.2017.7, Section 5, Claim 33 and the specialization immediately following it, p. 7:14.
