# Trace generating series for symmetric powers

Let $d\ge 1$ and $D\in\mathrm{GL}_d(\mathbb C)$. For a nonnegative integer $r$, the $r$-th symmetric power $S^r\mathbb C^d$ is the [quotient](../../../Algebra/modules/quotient-module.md) of $(\mathbb C^d)^{\otimes r}$ by the span of the differences $v_1\otimes\cdots\otimes v_r-v_{\sigma(1)}\otimes\cdots\otimes v_{\sigma(r)}$ for $\sigma\in S_r$, and $S^r(D)$ denotes the operator induced on it by $D^{\otimes r}$. Let $I_d$ be the identity operator on $\mathbb C^d$ and let $X$ be a formal variable. In $\mathbb C[[X]]$,

$$
\sum_{r\ge 0}\operatorname{tr}\bigl(S^r(D)\bigr)X^r
=
\det(I_d-XD)^{-1}.
$$

## Depends on

None.

## Proof depends on

None.

## Expansion

- Prove that $\operatorname{tr}(S^r(D))$ is $h_r(x_1,\ldots,x_d)$, the sum of all monomials of degree $r$ in the eigenvalues $x_1,\ldots,x_d$ of $D$ (not covered in Cogdell, 2004, Lecture 7).
- Prove that $\sum_{r\ge0}h_r(x_1,\ldots,x_d)X^r=\prod_{i=1}^d(1-x_iX)^{-1}$ in $\mathbb C[[X]]$ (not covered in Cogdell, 2004, Lecture 7).

## Sources

- J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GL(n)*, in *Lectures on Automorphic L-functions*, Fields Institute Monographs 20, American Mathematical Society, 2004; [author's version](https://people.math.osu.edu/cogdell.1/fields-www.pdf), Lecture 7, §3.
