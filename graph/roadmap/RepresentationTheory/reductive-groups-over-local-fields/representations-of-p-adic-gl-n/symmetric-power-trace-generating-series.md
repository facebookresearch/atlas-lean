# Trace generating series for symmetric powers

Let $d\ge 1$ and $D\in\mathrm{GL}_d(\mathbb C)$. For each nonnegative integer $r$, let $S^r(D)$ denote the operator induced by $D$ on the $r$-th symmetric power of $\mathbb C^d$. Let $I_d$ be the identity operator on $\mathbb C^d$ and let $X$ be a formal variable. In $\mathbb C[[X]]$,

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

- Define the $r$-th symmetric power of a finite-dimensional complex vector space and the operator a linear map induces on it (used without definition in Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GL(n)*, Lecture 7, §3).
- Prove that $\operatorname{tr}(S^r(D))$ is $h_r(x_1,\ldots,x_d)$, the sum of all monomials of degree $r$ in the eigenvalues $x_1,\ldots,x_d$ of $D$ (not covered in Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GL(n)*, Lecture 7).
- Prove that $\sum_{r\ge0}h_r(x_1,\ldots,x_d)X^r=\prod_{i=1}^d(1-x_iX)^{-1}$ in $\mathbb C[[X]]$ (not covered in Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GL(n)*, Lecture 7).

## Sources

- J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GL(n)*, in *Lectures on Automorphic L-functions*, Fields Institute Monographs 20, American Mathematical Society, 2004; [author's version](https://people.math.osu.edu/cogdell.1/fields-www.pdf), Lecture 7, §3.
