# Finite-precision affine structure of single-prime Sudoku solutions

Let $p>48$ be prime, let the width $N$ be a multiple of $p^2$, and suppose that $F$ satisfies the single-prime Sudoku rule $\mathcal S_{p,N}$ with every column nonconstant. For each integer $r\ge0$ there exist **integer** coefficients $A_r,B_r,C_r$ with $p\nmid B_r$ such that, writing $L_r(n,m)=A_rn+B_rm+C_r$,

$$
F(n,m)=f_p(L_r(n,m))\quad\text{at every board cell }(n,m)\text{ with }\nu_p(L_r(n,m))\le r.
$$

Here $f_p$ is the last nonzero base-$p$ digit from the single-prime line rule. The coefficients may depend on $r$.

## Depends on

- [The single-prime Sudoku line rule](single-prime-sudoku-line-rule.md)

## Proof depends on

- [Initial affine structure and refinement for single-prime Sudoku](initial-affine-structure-and-refinement-for-sudoku.md)
- [Affine invariance of Sudoku line rules](affine-invariance-of-sudoku-line-rules.md)

## Sources

- Rachel Greenfeld and Terence Tao, [*Undecidability of translational monotilings*](https://doi.org/10.4171/JEMS/1673), *Journal of the European Mathematical Society*, published online 2025. [arXiv:2309.09504v2](https://arxiv.org/abs/2309.09504v2), Definition 4.3(ii) and Theorem 4.9 (intermediate structure theorem), §4.2.
