# Admissible word widths

Let $b\in\mathbb N$ be a slope and $(p_1,\ldots,p_k)$ a finite list of natural size parameters. Put $L(p)=\lfloor\log_2 p\rfloor$ for $p>0$ and $L(0)=0$. A natural word width $W$ is admissible exactly when

$$
W\ \ge\ b\bigl(1+\textstyle\sum_{j=1}^k L(p_j)\bigr).
$$

For one size $n$ the threshold is $b(1+L(n))$; for the thin matrix sizes $N,D$ it is $b(1+L(N)+L(D))$. The empty parameter list gives threshold $b$. Admissibility is a lower bound, not an instruction to run only at the minimum width.

## Depends on

None.

## Proof depends on

None.

## Sources

- anthropics/formal-math, [`Admissible`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L3273-L3281).
- anthropics/formal-math, [`thinProduct, IsDataStructure`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L3475-L3513).
